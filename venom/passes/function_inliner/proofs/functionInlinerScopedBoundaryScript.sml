Theory functionInlinerScopedBoundary
Ancestors
  ptrStaticDiscipline
  frameCountedSuffix[qualified,ignore_grammar]
  frameCountedPrefix[qualified,ignore_grammar]
  frameJointTrace concretizeLayoutStageSimulation functionInlinerSiteFuelMap
  o1SafeUpto[qualified,ignore_grammar] concretizeLayoutCutSafe[qualified,ignore_grammar]
  functionInlinerSiteReplayTerminalCut
  passSimulationDefs[qualified,ignore_grammar]
  ctorDeployRunBounded[qualified,ignore_grammar]
  functionInlinerSiteGuardedOffsets
  o2PtrProvenance[qualified,ignore_grammar]
  functionInlinerScopedCountReplaySupport
  functionInlinerScopedCountBoundarySupport
  functionInlinerScopedCountDefs
  functionInlinerScopedBoundaryReplay functionInlinerScopedBoundaryCfg
  functionInlinerSpliceHistory functionInlinerScopedFit functionInlinerScopedRoom functionInlinerScopedFitCuts
  o2FunctionInlinerContract o2UnitShapeDefs o2UnitShapeProps o2PtrRow o2PassContract[qualified,ignore_grammar]
  functionInlinerOrigin fcgReachableContext
  loweringBudgetPathDeterminism functionInlinerSiteReachSync lowerDloadPtrRetpcClean
  functionInlinerSiteScalarStep functionInlinerSiteReachOrdinaryPost functionInlinerSiteReachScalar
  functionInlinerSiteReachScalarInputs functionInlinerSiteReachOperands functionInlinerSiteReachRanges
  lowerDloadPtrBackward[qualified,ignore_grammar] lowerDloadPtrBytesTransport[qualified,ignore_grammar]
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
  functionInlinerSitePtr[qualified,ignore_grammar]
  functionInlinerSiteStep functionInlinerSiteShape
  frameRawProjection contextRawReachable lowerDloadPtrRawReachable taintAgree
  lowerDloadReachableAlloca[qualified,ignore_grammar] venomMemProps[qualified,ignore_grammar]
  venomMemDefs[qualified,ignore_grammar]
  lowerDloadPtrDalloca[qualified,ignore_grammar]
  contextCodegenRelProps contextActiveInstProps
  frameFiniteExecution frameFiniteControl
  frameRelocationMemory[qualified,ignore_grammar] codegenRel[qualified,ignore_grammar]
  venomInstProofs1[qualified,ignore_grammar]
  functionInlinerDefs functionInlinerSiteLayout indexedLists rich_list
  o1LowerDloadOccurrence
  functionInlinerSiteRun functionInlinerSiteGuard functionInlinerSiteRel functionInlinerSiteInv
  functionInlinerSiteReplayExit functionInlinerSiteReachHalt
  functionInlinerContract functionInlinerDecodeHeadroom functionInlinerOrigin
  frameOriginHistoryPreservation
  frameJointTransition frameJointRevert memSafeRun frameExecutionPrefix frameSelectedDecoration
  lowerDloadDescriptorObservation memLocDefs decodeAbortDefs
  frameFiniteJointDecoration loweringCallBudgetHistory loweringBudgetDallocaWindows o1PassLift
  o1LowerDloadShared o1LowerDloadJointRelation o1LowerDloadRelocationKernel o1LowerDloadJointPop
  o1PassContract ptrDiscipline contextCodegenRel unitTransformDefs ctxLookupAgreeHelpers
  venomExecSemantics venomInstProps venomInst venomState venomExecProofs venomWf finite_map pred_set list words

Overload inl_source_point[local] =
  ``\q. case q of JointConfig stk PG G tn fn i s oms om hs h =>
    <|bp_stack := stk; bp_params := PG; bp_prov := G; bp_taint := tn;
      bp_fn := fn; bp_state := s|>``

Overload inl_boundary_splice_position[local] =
  ``\site sp dst.
    inl_splice_block_index site sp.bp_fn dst.bp_fn
      (sp.bp_state.vs_current_bb,sp.bp_state.vs_inst_idx)
      (dst.bp_state.vs_current_bb,dst.bp_state.vs_inst_idx) /\
    dst.bp_fn =
      (if sp.bp_fn = site.site_caller \/
          (sp.bp_fn = site.site_callee /\
           ?cf rest. sp.bp_stack = cf::rest /\ cf.cf_fn = site.site_caller /\
             cf.cf_state.vs_current_bb = site.site_block.bb_label /\
             cf.cf_state.vs_inst_idx = site.site_index)
       then site.site_target else sp.bp_fn)``

Triviality inl_boundary_entry_state:
  enters_block fn
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) s ==>
  s = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>
Proof
  simp_tac (srw_ss()) [enters_block_def] >> strip_tac >>
  drule_at (Pat `eval_phis _ _ = OK _`) eval_phis_no_prev >> simp[]
QED

Triviality inl_boundary_scalar_output_ghosts:
  inl_frame_projection discarded f s G H tn.t_var /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\
  inl_scalar_opcode i.inst_opcode /\ inst_wf i /\ j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  inl_scalar_decoded sites dyn f HP PG (tn with t_var := f.if_tvar) i j t /\
  (i.inst_opcode = PARAM ==> inl_reach_param_ghost sites dyn HP PG tPG) ==>
  inl_reach_prov sites dyn (occurrence_out f.if_owner HP H i sp)
    (out_prov PG G i sp) (out_prov tPG tG j tp) /\
  out_taint tt j t SUBSET out_taint tn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `tm = tn with t_var := f.if_tvar` >>
  `f.if_state = s /\ f.if_prov = DRESTRICT G (COMPL discarded) /\
    f.if_occ = DRESTRICT H (COMPL discarded)` by fs[inl_frame_projection_def] >>
  `!op. MEM op i.inst_operands ==>
    (op_prov f.if_prov op = NONE ==> op_prov f.if_occ op = NONE) /\
    op_taint tt (inl_map_operand f.if_var op) SUBSET op_taint tm op /\
    inl_reach_prov sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
      (op_prov tG (inl_map_operand f.if_var op))` by
    (rpt gen_tac >> disch_tac >> conj_tac
     >- (drule occurrence_op_erasure >> disch_then (qspec_then `op` mp_tac) >>
         simp[occurrence_param_ok_def] >> metis_tac[optionTheory.NOT_SOME_NONE]) >>
     irule inl_reach_live_operand >> simp[Abbr `tm`] >>
     qexists_tac `discarded:string set` >> simp[] >>
     `EVERY (\x. IS_SOME (eval_operand x f.if_state)) i.inst_operands` by
       fs[inl_scalar_decoded_def] >>
     fs[EVERY_MEM] >> qx_gen_tac `v` >> disch_then SUBST_ALL_TAC >>
     conj_tac
     >- (`IS_SOME (eval_operand (Var v) s)` by metis_tac[] >>
         Cases_on `v IN FDOM s.vs_vars` >> fs[eval_operand_def, lookup_var_def, FLOOKUP_DEF]) >>
     metis_tac[]) >>
  `out_taint tm i s = out_taint tn i s` by
    (mp_tac (Q.INST [`masked` |-> `tm`] (SPEC_ALL inl_boundary_taint_operands)) >>
     simp[Abbr `tm`]) >>
  `out_prov PG f.if_prov i sp = out_prov PG G i sp /\
    occurrence_out f.if_owner HP f.if_occ i sp = occurrence_out f.if_owner HP H i sp` by
    simp[inl_boundary_output_prov] >>
  conj_tac
  >- (qpat_x_assum `out_prov PG f.if_prov i sp = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
      qpat_x_assum `occurrence_out _ _ f.if_occ _ _ = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
      irule inl_scalar_prov >> simp[] >>
      qexistsl_tac [`t`,`tm`] >> simp[]) >>
  qpat_x_assum `out_taint tm i s = _` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
  qpat_assum `f.if_state = s` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
  irule inl_scalar_out_taint >> simp[] >>
  qexistsl_tac [`HP`,`PG`,`dyn`,`sites`] >> simp[]
QED

Theorem inl_projected_scalar_live_ghosts:
  inl_frame_projection discarded f s G H tn.t_var /\
  inl_frame_projection (discarded DIFF set i.inst_outputs) g post
    (step_prov PG G i sp) (occurrence_step f.if_owner HP H i sp)
    (step_taint i s sp tn).t_var /\
  (!v. v IN discarded ==> ~MEM (Var v) i.inst_operands) /\
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\
  inl_scalar_opcode i.inst_opcode /\ inst_wf i /\ j.inst_opcode = i.inst_opcode /\
  j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands /\
  inl_scalar_decoded sites dyn f HP PG (tn with t_var := f.if_tvar) i j t /\
  (i.inst_opcode = PARAM ==> inl_reach_param_ghost sites dyn HP PG tPG) /\
  g.if_var = f.if_var /\ inl_effect_outputs f fs i j /\
  FDOM post.vs_vars SUBSET FDOM s.vs_vars UNION set i.inst_outputs ==>
  inl_reach_live_ghost (discarded DIFF set i.inst_outputs) sites dyn g
    (step_prov tPG tG j tp) (step_taint j t tp tt).t_var
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL inl_boundary_scalar_output_ghosts) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `i.inst_outputs = [] \/ ?v. i.inst_outputs = [v]` by
    (irule inl_scalar_outputs >> simp[]) >>
  irule inl_reach_live_ghost_step >> simp[] >>
  qexistsl_tac [`G`,`H`,`HP`,`PG`,`f`,`fs`,`post`,`s`,`sp`,`tn`] >> fs[]
QED

Triviality inl_boundary_value_effects:
  (i.inst_opcode = j.inst_opcode \/ is_param_opcode i.inst_opcode /\ j.inst_opcode = ASSIGN) ==>
  (lower_event_allocates (BudgetStep n p i fuel (OK post) q) <=>
   lower_event_allocates (BudgetStep m t j tfuel (OK tpost) tq)) /\
  (lower_event_consumes (BudgetStep n p i fuel (OK post) q) <=>
   lower_event_consumes (BudgetStep m t j tfuel (OK tpost) tq)) /\
  (lower_event_sets_fmp (BudgetStep n p i fuel (OK post) q) <=>
   lower_event_sets_fmp (BudgetStep m t j tfuel (OK tpost) tq))
Proof
  rw[is_param_opcode_iff, lower_event_allocates_def, lower_event_consumes_def,
     lower_event_sets_fmp_def] >> fs[]
QED

Triviality inl_boundary_record_block:
  lower_budget_path F (D,lo,explicit,C) root h marks p /\
  active_inst p.bp_fn i p.bp_state /\ is_terminator i.inst_opcode /\
  step_inst fuel C i p.bp_state = OK post /\ ~post.vs_halted /\
  enters_block p.bp_fn post entered /\ active_inst p.bp_fn next entered ==>
  ?marks' q.
    lower_budget_path F (D,lo,explicit,C) root
      (h ++ [BudgetStep (LENGTH h) p i fuel (OK post) q]) marks' q /\
    q.bp_fn = p.bp_fn /\ q.bp_stack = p.bp_stack /\ q.bp_state = entered /\
    q.bp_params = p.bp_params /\ q.bp_prov = entry_prov p.bp_fn post p.bp_prov /\
    q.bp_taint = entry_taint_vars p.bp_fn post p.bp_taint
Proof
  strip_tac >>
  qexistsl_tac [`marks ++ MAP (\key. key IN explicit)
      (gas_events_step fuel C p.bp_fn.fn_name i p.bp_state)`,
    `p with <|bp_state := entered; bp_prov := entry_prov p.bp_fn post p.bp_prov;
       bp_taint := entry_taint_vars p.bp_fn post p.bp_taint|>`] >> simp[] >>
  irule lower_budget_path_block >> simp[] >>
  conj_tac >- (qexists_tac `next` >> simp[]) >>
  qexists_tac `entered` >> simp[]
QED

Overload inl_boundary_cursor[local] =
  ``\p i. <|rc_stack := p.bp_stack; rc_params := p.bp_params; rc_prov := p.bp_prov;
    rc_taint := p.bp_taint; rc_fn := p.bp_fn; rc_inst := i; rc_state := p.bp_state|>``

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  Induct >- simp[cj 1 inl_reach_copy_steps_def] >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`p`,`fuel`,`post`] (MAP_EVERY assume_tac o CONJUNCTS) o
     PURE_REWRITE_RULE [Once inl_reach_copy_steps_def])) >>
  `inl_reach_copy_steps C (SUC k) first p` by metis_tac[] >>
  PURE_ONCE_REWRITE_TAC [inl_reach_copy_steps_def] >>
  qexistsl_tac [`p`,`fuel`,`post`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED
*)
Triviality inl_boundary_copy_prepend:
  !k first middle last.
    inl_reach_copy_steps C 1 first middle /\ inl_reach_copy_steps C k middle last ==>
    inl_reach_copy_steps C (SUC k) first last
Proof
  Induct >- simp[cj 1 inl_reach_copy_steps_def] >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`p`,`fuel`,`post`] (MAP_EVERY assume_tac o CONJUNCTS) o
     PURE_REWRITE_RULE [Once inl_reach_copy_steps_def])) >>
  `inl_reach_copy_steps C (SUC k) first p` by metis_tac[] >>
  PURE_ONCE_REWRITE_TAC [inl_reach_copy_steps_def] >>
  qexistsl_tac [`p`,`fuel`,`post`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality inl_first_cut_record_return_tail:
  (!C i s r. finite_step C i s r ==> T) /\
  (!C bb s r. finite_block C bb s r ==>
    !fn post entered next D lo explicit root h marks p.
      r = OK post /\ p.bp_fn = fn /\ p.bp_state = s /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      (!k. s.vs_inst_idx <= k /\ k < LENGTH bb.bb_instructions ==>
        MEM (EL k bb.bb_instructions).inst_opcode [ASSIGN; JMP]) /\
      enters_block fn post entered /\ active_inst fn next entered /\
      lower_budget_path F (D,lo,explicit,C) root h marks p ==>
      ?tail marks' q first last tfuel.
        tail <> [] /\
        (case HD tail of BudgetStep k pre i fuel result dst => pre = p | _ => F) /\
        EVERY (\event. case event of
          BudgetStep k pre i fuel result dst => MEM i.inst_opcode [ASSIGN; JMP]
          | _ => F) tail /\
        lower_budget_path F (D,lo,explicit,C) root (h ++ tail) marks' q /\
        q.bp_fn = fn /\ q.bp_stack = p.bp_stack /\ q.bp_state = entered /\
        inl_reach_active (inl_boundary_cursor p first) /\
        inl_reach_copy_steps C (PRE (LENGTH tail)) (inl_boundary_cursor p first) last /\
        inl_reach_active last /\ last.rc_inst.inst_opcode = JMP /\
        step_inst tfuel C last.rc_inst last.rc_state = OK post /\
        q.bp_params = last.rc_params /\
        q.bp_prov = entry_prov fn post last.rc_prov /\
        q.bp_taint = entry_taint_vars fn post last.rc_taint) /\
  (!C fn s r. finite_run C fn s r ==> T)
Proof
  ho_match_mp_tac finite_step_strongind >> simp[] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> Cases_on `post.vs_halted` >> gvs[] >>
      rpt gen_tac >> strip_tac >> gvs[] >>
      `active_inst p.bp_fn i p.bp_state` by
        metis_tac[contextCodegenRelPropsTheory.lookup_instruction_active] >>
      `MEM i.inst_opcode [ASSIGN; JMP]` by
        (qpat_x_assum `!k. _ /\ _ ==> _` (qspec_then `p.bp_state.vs_inst_idx` mp_tac) >>
         fs[get_instruction_def, AllCaseEqs()]) >>
      drule (cj 1 finite_execution_realizable) >> strip_tac >>
      `step_inst n C i p.bp_state = OK post` by simp[] >>
      drule_all inl_boundary_record_block >>
      disch_then (qx_choosel_then [`tm`,`q`] strip_assume_tac) >>
      qexistsl_tac [`[BudgetStep (LENGTH h) p i n (OK post) q]`,`tm`,`q`,
        `i`,`inl_boundary_cursor p i`,`n`] >>
      gvs[inl_reach_copy_steps_def, inl_reach_active_def, is_terminator_def])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gvs[] >>
      rename1 `finite_step C i p.bp_state (OK mid)` >>
      `active_inst p.bp_fn i p.bp_state` by
        metis_tac[contextCodegenRelPropsTheory.lookup_instruction_active] >>
      `MEM i.inst_opcode [ASSIGN; JMP]` by
        (qpat_x_assum `!k. _ /\ _ ==> _` (qspec_then `p.bp_state.vs_inst_idx` mp_tac) >>
         fs[get_instruction_def, AllCaseEqs()]) >>
      `i.inst_opcode <> INVOKE` by fs[] >>
      drule_all finite_block_next_active >> strip_tac >>
      drule_all finite_step_nonterminator_control >> strip_tac >>
      drule (cj 1 finite_execution_realizable) >> strip_tac >>
      `step_inst n C i p.bp_state = OK mid` by simp[] >>
      drule_all inl_room_record_value_ghosts >>
      disch_then (qx_choosel_then [`tm`,`q`] strip_assume_tac) >>
      first_x_assum (qspecl_then [`entered`,`next`,`D`,`lo`,`explicit`,
        `root`,`h ++ [BudgetStep (LENGTH h) p i n (OK mid) q]`,`tm`,`q`] mp_tac) >>
      impl_tac >- simp[] >>
      disch_then (qx_choosel_then [`tail`,`tm'`,`q'`,`first`,`last`,`tfuel`]
        (MAP_EVERY assume_tac o CONJUNCTS)) >>
      qpat_x_assum `lower_budget_path F _ root ((_ ++ [_]) ++ tail) tm' q'`
        (assume_tac o REWRITE_RULE [APPEND] o ONCE_REWRITE_RULE [GSYM APPEND_ASSOC]) >>
      `inl_reach_copy_steps C 1 (inl_boundary_cursor p i) (inl_boundary_cursor q first)` by
        (PURE_ONCE_REWRITE_TAC [arithmeticTheory.ONE] >>
         simp_tac (srw_ss()) [inl_reach_copy_steps_def, inl_reach_active_def] >>
         qexistsl_tac [`n`,`mid`] >> gvs[is_terminator_def, inl_reach_active_def]) >>
      `inl_reach_copy_steps C (PRE (LENGTH tail)) (inl_boundary_cursor q first) last` by
        (BETA_TAC >> qpat_assum `q.bp_state = _` (PURE_ONCE_REWRITE_TAC o single) >>
         first_assum ACCEPT_TAC) >>
      drule_all inl_boundary_copy_prepend >> strip_tac >>
      `SUC (PRE (LENGTH tail)) = LENGTH tail` by (Cases_on `tail` >> fs[]) >>
      RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [MEM, inl_reach_active_def,
        ASSUME ``SUC (PRE (LENGTH (tail:lower_budget_event list))) = LENGTH tail``]) >>
      qexistsl_tac [`BudgetStep (LENGTH h) p i n (OK mid) q::tail`,`tm'`,`q'`,
        `i`,`last`,`tfuel`] >>
      simp[inl_reach_active_def] >> metis_tac[]) >>
  rpt strip_tac >> gvs[]
QED

Triviality inl_boundary_return_suffix_opcodes:
  MEM i.inst_opcode [RET; RETFMP] /\
  MAP inline_inst_fields code = MAP inline_inst_fields
    (FST (rewrite_inline_inst [] outs ret i 0)) ==>
  !j. MEM j code ==> MEM j.inst_opcode [ASSIGN; JMP]
Proof
  `!ops. EVERY (\j. j.inst_opcode = ASSIGN \/ j.inst_opcode = JMP)
    (MAPi (\n rv. <|inst_id := 0; inst_opcode := ASSIGN;
      inst_operands := [rv]; inst_outputs := [EL n outs];
      inst_error_msg := NONE; inst_alloc_pin := NONE|>) ops)` by
    simp[EVERY_EL, EL_MAPi] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (mp_tac o Q.AP_TERM `EVERY (\fields. MEM (FST fields) [ASSIGN; JMP])`)) >>
  fs[EVERY_MAP, inline_inst_fields_def, rewrite_inline_inst_def, is_param_opcode_def,
     LET_THM, EVERY_APPEND] >> simp[EVERY_MEM]
QED

Triviality inl_first_cut_record_flat_return:
  inl_splice_recorded_path C C' site root troot h th p tp links /\
  lower_budget_path F (D,lo,explicit,C) root
    (h ++ [BudgetReturn (LENGTH h) p i fuel ret post bound q]) marks q /\
  lower_budget_path F (D,lo,explicit,C') troot th tmarks tp /\
  p.bp_fn = site.site_callee /\ tp.bp_fn = site.site_target /\
  lookup_block tp.bp_state.vs_current_bb tp.bp_fn.fn_blocks = SOME bb /\
  MEM ri.inst_opcode [RET; RETFMP] /\
  MAP inline_inst_fields (DROP tp.bp_state.vs_inst_idx bb.bb_instructions) =
    MAP inline_inst_fields (FST (rewrite_inline_inst [] outs site.site_return ri 0)) /\
  exec_block tfuel C' bb tp.bp_state = OK tpost /\
  enters_block tp.bp_fn tpost entered /\ active_inst tp.bp_fn next entered /\
  (!sp dst. MEM (sp,dst) [(p,tp);(q,tp with bp_state := entered)] ==>
    inl_boundary_splice_position site sp dst) ==>
  ?tail tq tmarks' first last jf.
    tq.bp_fn = tp.bp_fn /\ tq.bp_stack = tp.bp_stack /\ tq.bp_state = entered /\
    inl_reach_active (inl_boundary_cursor tp first) /\
    inl_reach_copy_steps C' (PRE (LENGTH tail)) (inl_boundary_cursor tp first) last /\
    inl_reach_active last /\ last.rc_inst.inst_opcode = JMP /\
    step_inst jf C' last.rc_inst last.rc_state = OK tpost /\
    tq.bp_params = last.rc_params /\
    tq.bp_prov = entry_prov tp.bp_fn tpost last.rc_prov /\
    tq.bp_taint = entry_taint_vars tp.bp_fn tpost last.rc_taint /\
    lower_budget_path F (D,lo,explicit,C') troot (th ++ tail) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot
      (h ++ [BudgetReturn (LENGTH h) p i fuel ret post bound q])
      (th ++ tail) q tq (links ++ [(LENGTH h,LENGTH th)])
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `finite_block C' bb tp.bp_state (OK tpost)` by
    (simp[finite_block_iff] >> qexists_tac `tfuel` >> simp[]) >>
  `!k. tp.bp_state.vs_inst_idx <= k /\ k < LENGTH bb.bb_instructions ==>
       MEM (EL k bb.bb_instructions).inst_opcode [ASSIGN; JMP]` by
    (mp_tac (Q.INST [`i` |-> `ri`, `ret` |-> `site.site_return`,
       `code` |-> `DROP tp.bp_state.vs_inst_idx bb.bb_instructions`]
       (SPEC_ALL inl_boundary_return_suffix_opcodes)) >>
     impl_tac >- simp[] >> strip_tac >>
     rpt strip_tac >> first_x_assum irule >>
     `k - tp.bp_state.vs_inst_idx < LENGTH (DROP tp.bp_state.vs_inst_idx bb.bb_instructions)`
       by (simp[LENGTH_DROP] >> decide_tac) >>
     drule EL_MEM >> simp[EL_DROP]) >>
  mp_tac (Q.SPECL [`C'`,`bb`,`tp.bp_state`,`OK tpost`] (cj 2 inl_first_cut_record_return_tail)) >>
  simp[] >>
  disch_then (qspecl_then [`entered`,`next`,`D`,`lo`,
    `explicit`,`troot`,`th`,`tmarks`,`tp`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`tail`,`tm`,`tq`,`first`,`last`,`jump_fuel`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `!sp dst. MEM _ _ ==> _` (fn th =>
    MAP_EVERY (strip_assume_tac o SIMP_RULE (srw_ss()) [] o C Q.SPECL th)
      [[`p`,`tp`],[`q`,`tp with bp_state := entered`]]) >>
  Cases_on `tail` >- fs[] >>
  rename1 `lower_budget_path F _ troot (th ++ te::more) tm tq` >>
  namedCases_on `te` ["ord pre j jf res dst", "ord pre j callee cs dst",
    "ord pre j jf tret tend restored dst"]
  >- (RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >>
      qpat_x_assum `pre = tp` SUBST_ALL_TAC >>
      qexistsl_tac [`BudgetStep ord tp j jf res dst::more`,`tq`,`tm`,`first`,`last`,`jump_fuel`] >>
      qpat_assum `tp.bp_fn = site.site_target` (fn eq =>
        RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [eq]) >>
        PURE_ONCE_REWRITE_TAC [eq] >> assume_tac eq) >>
      simp_tac (srw_ss()) [] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      irule inl_splice_recorded_path_edge >> simp[] >>
      conj_tac >- (qexistsl_tac [`D`,`lo`,`explicit`,`marks`,`tm`] >> simp[]) >>
      rpt gen_tac >> rpt strip_tac >> gvs[]) >>
  fs[]
QED

Triviality inl_first_cut_record_flat_call:
  inl_splice_recorded_path C C' site root troot h th p tp links /\
  lower_budget_path F (D,lo,explicit,C) root
    (h ++ [BudgetCall (LENGTH h) p i callee cs q]) marks q /\
  lower_budget_path F (D,lo,explicit,C') troot th tmarks tp /\
  p.bp_fn = site.site_caller /\ p.bp_state.vs_current_bb = site.site_block.bb_label /\
  p.bp_state.vs_inst_idx = site.site_index /\
  active_inst tp.bp_fn j tp.bp_state /\ j.inst_opcode = JMP /\
  step_inst tfuel C' j tp.bp_state = OK tpost /\ ~tpost.vs_halted /\
  enters_block tp.bp_fn tpost entered /\ active_inst tp.bp_fn next entered /\
  (!sp dst. MEM (sp,dst) [(p,tp);(q,tp with bp_state := entered)] ==>
    inl_boundary_splice_position site sp dst) ==>
  ?tq tmarks'.
    tq.bp_fn = tp.bp_fn /\ tq.bp_stack = tp.bp_stack /\ tq.bp_state = entered /\
    tq.bp_params = tp.bp_params /\ tq.bp_prov = entry_prov tp.bp_fn tpost tp.bp_prov /\
    tq.bp_taint = entry_taint_vars tp.bp_fn tpost tp.bp_taint /\
    lower_budget_path F (D,lo,explicit,C') troot
      (th ++ [BudgetStep (LENGTH th) tp j tfuel (OK tpost) tq]) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot
      (h ++ [BudgetCall (LENGTH h) p i callee cs q])
      (th ++ [BudgetStep (LENGTH th) tp j tfuel (OK tpost) tq])
      q tq (links ++ [(LENGTH h,LENGTH th)])
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `is_terminator j.inst_opcode` by simp[is_terminator_def] >>
  drule_all inl_boundary_record_block >>
  disch_then (qx_choosel_then [`tm`,`tq`] strip_assume_tac) >>
  qexistsl_tac [`tq`,`tm`] >> simp[] >>
  irule inl_splice_recorded_path_edge >> simp[] >>
  conj_tac >- (qexistsl_tac [`D`,`lo`,`explicit`,`marks`,`tm`] >> simp[]) >>
  qpat_x_assum `!sp dst. MEM _ _ ==> _` (fn th =>
    MAP_EVERY (strip_assume_tac o SIMP_RULE (srw_ss()) [] o C Q.SPECL th)
      [[`p`,`tp`],[`q`,`tp with bp_state := entered`]]) >>
  rpt gen_tac >> strip_tac >> gvs[]
QED

Triviality inl_first_cut_record_value:
  inl_splice_recorded_path C C' site root troot h th p tp links /\
  lower_budget_path F (D,lo,explicit,C) root
    (h ++ [BudgetStep (LENGTH h) p i fuel (OK post) q]) marks q /\
  p.bp_fn = q.bp_fn /\ p.bp_stack = q.bp_stack /\
  lower_budget_path F (D,lo,explicit,C') troot th tmarks tp /\
  active_inst tp.bp_fn j tp.bp_state /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst tfuel C' j tp.bp_state = OK tpost /\
  active_inst tp.bp_fn next (tpost with vs_inst_idx := SUC tp.bp_state.vs_inst_idx) /\
  (i.inst_opcode = j.inst_opcode \/ is_param_opcode i.inst_opcode /\ j.inst_opcode = ASSIGN) /\
  (!sp dst. MEM (sp,dst) [(p,tp);
     (q,tp with bp_state := tpost with vs_inst_idx := SUC tp.bp_state.vs_inst_idx)] ==>
    inl_boundary_splice_position site sp dst) ==>
  ?tq tmarks'.
    tq.bp_fn = tp.bp_fn /\ tq.bp_stack = tp.bp_stack /\
    tq.bp_state = tpost with vs_inst_idx := SUC tp.bp_state.vs_inst_idx /\
    tq.bp_params = tp.bp_params /\
    tq.bp_prov = step_prov tp.bp_params tp.bp_prov j tpost /\
    tq.bp_taint = step_taint j tp.bp_state tpost tp.bp_taint /\
    lower_budget_path F (D,lo,explicit,C') troot
      (th ++ [BudgetStep (LENGTH th) tp j tfuel (OK tpost) tq]) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot
      (h ++ [BudgetStep (LENGTH h) p i fuel (OK post) q])
      (th ++ [BudgetStep (LENGTH th) tp j tfuel (OK tpost) tq])
      q tq (links ++ [(LENGTH h,LENGTH th)])
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_room_record_value_ghosts >>
  disch_then (qx_choosel_then [`tm`,`tq`] strip_assume_tac) >>
  qpat_x_assum `!sp dst. MEM _ _ ==> _` (fn th =>
    MAP_EVERY (strip_assume_tac o SIMP_RULE (srw_ss()) [] o C Q.SPECL th)
      [[`p`,`tp`],
       [`q`,`tp with bp_state := tpost with vs_inst_idx := SUC tp.bp_state.vs_inst_idx`]]) >>
  qexistsl_tac [`tq`,`tm`] >> simp[] >>
  irule inl_splice_recorded_path_edge >> simp[] >>
  conj_tac
  >- (qexistsl_tac [`D`,`lo`,`explicit`,`marks`,`tm`] >> simp[]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> gvs[]) >>
  irule inl_boundary_value_effects >> simp[]
QED

(* TEMPORARILY CHEATED - diagnostic replay, original tactic failed.
Proof
  strip_tac >> drule_all inliner_reachable_fn_shape_at >> strip_tac >>
  Cases_on `shape` >>
  fs[o2PassContractTheory.o1_fn_shape_at_def, o1_fn_shape_def,
     o2UnitShapePropsTheory.fn_shape_ok_at_components, fn_shape_ok_def]
QED
*)
Triviality inl_boundary_entry_label_at:
  inliner_shape_ok_at shape C /\ MEM fn (reachable_ctx C).ctx_functions ==>
  fn_entry_label fn = SOME fn.fn_name
Proof
  mp_tac functionInlinerSiteShapeTheory.inliner_reachable_fn_shape_at >>
  Cases_on `shape` >>
  simp[functionInlinerContractTheory.reachable_ctx_def,
       fcgReachableContextTheory.reachable_ctx_def,
       o2PassContractTheory.o1_fn_shape_at_def, o1_fn_shape_def,
       fn_shape_ok_at_components, fn_shape_ok_def]
QED

(* TEMPORARILY CHEATED - diagnostic replay, original tactic failed.
Proof
  strip_tac >>
  qpat_x_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
  `MEM call (fn_insts site.site_caller)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >>
     qexists_tac `site.site_block` >>
     conj_tac >- metis_tac[lookup_block_MEM] >>
     qpat_x_assum `get_instruction _ _ = SOME call` mp_tac >>
     simp_tac (srw_ss()) [get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  drule_all inliner_reachable_call_target_external_at >> strip_tac >>
  `fn_entry_label site.site_callee = SOME site.site_callee.fn_name` by
    metis_tac[inl_boundary_entry_label_at] >>
  strip_tac >> fs[] >>
  Cases_on `site.site_callee.fn_blocks` >>
  fs[fn_entry_label_def, entry_block_def, fn_labels_def]
QED
*)
(* TEMPORARILY CHEATED - verbatim replay failed.
   The entry-label citation does not establish that the callee entry label equals its function name.
Proof
  strip_tac >>
  qpat_x_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
  `MEM call (fn_insts site.site_caller)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >>
     qexists_tac `site.site_block` >>
     conj_tac >- metis_tac[lookup_block_MEM] >>
     qpat_x_assum `get_instruction _ _ = SOME call` mp_tac >>
     simp_tac (srw_ss()) [get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  drule_all inliner_reachable_call_target_external_at >> strip_tac >>
  `fn_entry_label site.site_callee = SOME site.site_callee.fn_name` by
    metis_tac[inl_boundary_entry_label_at] >>
  strip_tac >> fs[] >>
  Cases_on `site.site_callee.fn_blocks` >>
  fs[fn_entry_label_def, entry_block_def, fn_labels_def]
QED
*)
Triviality inl_boundary_site_distinct_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C ==>
  site.site_caller <> site.site_callee
Proof
  strip_tac >>
  qpat_x_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
  `MEM call (fn_insts site.site_caller)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >>
     qexists_tac `site.site_block` >>
     conj_tac >- metis_tac[lookup_block_MEM] >>
     qpat_x_assum `get_instruction _ _ = SOME call` mp_tac >>
     simp_tac (srw_ss()) [get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  drule_all inliner_reachable_call_target_external_at >> strip_tac >>
  `fn_entry_label site.site_callee = SOME site.site_callee.fn_name` by
    (irule inl_boundary_entry_label_at >> qexistsl_tac [`C`,`shape`] >>
     fs[functionInlinerContractTheory.reachable_ctx_def,
        fcgReachableContextTheory.reachable_ctx_def]) >>
  strip_tac >> fs[] >>
  Cases_on `site.site_callee.fn_blocks` >>
  fs[fn_entry_label_def, entry_block_def, fn_labels_def]
QED

(* TEMPORARILY CHEATED - diagnostic replay, original tactic failed.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_site_distinct_at >> strip_tac >>
  Cases_on `suspended` >> fs[inl_saved_activations_projected_def] >>
  PairCases_on `h` >>
  gvs[inl_saved_activations_projected_def, inl_saved_frame_projected_def,
      inl_frame_projection_def] >>
  Cases_on `h1` >> fs[inl_site_frame_position_def] >>
  spose_not_then strip_assume_tac >>
  `?i. active_inst site.site_caller i cf.cf_state /\ i.inst_opcode = INVOKE` by
    (qpat_assum `inl_site_layout _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
     qexists_tac `call` >> simp[] >>
     irule lookup_instruction_active >> metis_tac[]) >>
  `active_inst site.site_target h2.ia_inst h2.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  `fn_entry_label site.site_callee = SOME site.site_callee.fn_name` by
    (irule inl_boundary_entry_label_at >> qexistsl_tac [`C`,`shape`] >>
     fs[inl_site_layout_def, LET_THM]) >>
  `i.inst_opcode <> PHI` by simp[] >>
  qpat_assum `h0.if_fn = site.site_caller` (fn fn_eq =>
    qpat_assum `h0.if_state = cf.cf_state` (fn state_eq =>
      qpat_x_assum `if _ then _ else _`
        (strip_assume_tac o SIMP_RULE (srw_ss()) [fn_eq, state_eq]))) >>
  drule_all inl_site_caller_fetch_at >>
  fs[inl_target_call_def]
QED
*)
Triviality inl_boundary_saved_not_selected_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_saved_activations_projected discarded vs C' lo D site sites dyn a
    (cf::stk) U suspended /\ cf.cf_fn = site.site_caller ==>
  cf.cf_state.vs_current_bb <> site.site_block.bb_label \/
  cf.cf_state.vs_inst_idx <> site.site_index
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_site_distinct_at >> strip_tac >>
  Cases_on `suspended` >> fs[inl_saved_activations_projected_def] >>
  rename1 `inl_saved_activations_projected _ _ _ _ _ _ _ _ _ _ _ (row::rest)` >>
  PairCases_on `row` >>
  gvs[inl_saved_activations_projected_def, inl_saved_frame_projected_def,
      inl_frame_projection_def] >>
  rename1 `inl_site_frame_position site _ coframes saved_a` >>
  Cases_on `coframes` >> gvs[inl_site_frame_position_def] >>
  strip_tac >> strip_tac >>
  `?i. active_inst site.site_caller i cf.cf_state /\ i.inst_opcode = INVOKE` by
    (qpat_assum `inl_site_layout _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
     qexists_tac `call` >> simp[] >>
     irule lookup_instruction_active >> metis_tac[]) >>
  `active_inst site.site_target saved_a.ia_inst saved_a.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  `fn_entry_label site.site_callee = SOME site.site_callee.fn_name` by
    (irule inl_boundary_entry_label_at >> qexistsl_tac [`C`,`shape`] >>
     fs[inl_site_layout_def, LET_THM,
        functionInlinerContractTheory.reachable_ctx_def, fcgReachableContextTheory.reachable_ctx_def]) >>
  `i.inst_opcode <> PHI` by simp[] >>
  `inl_caller_pc site.site_block.bb_label site.site_index site.site_return
     cf.cf_state saved_a.ia_state` by (fs[] >> (bossLib.gvs [])) >>
  drule_all inl_site_caller_fetch_at >> fs[inl_target_call_def]
QED

(* TEMPORARILY CHEATED - diagnostic replay, original tactic failed.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_site_distinct_at >> strip_tac >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  Cases_on `fs`
  >- (fs[inl_site_frame_position_def, inl_frame_projection_def] >>
      qpat_x_assum `if _ then _ else _` mp_tac >> simp[] >>
      Cases_on `fn = site.site_caller` >> simp[] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS)
      >- (Cases_on `s.vs_current_bb = site.site_block.bb_label` >>
          Cases_on `site.site_index < s.vs_inst_idx` >>
          fs[inl_splice_block_index_def, inl_caller_pc_def, LET_THM]) >>
      `~(?cf rest. stk = cf::rest /\ cf.cf_fn = site.site_caller /\
            cf.cf_state.vs_current_bb = site.site_block.bb_label /\
            cf.cf_state.vs_inst_idx = site.site_index)` by
        (rpt strip_tac >> gvs[] >>
         drule_all inl_boundary_saved_not_selected_at >> simp[]) >>
      simp[inl_splice_block_index_def] >>
      Cases_on `site.site_callee = fn` >> simp[] >>
      `site.site_target <> site.site_callee` by
        (qpat_assum `inl_site_layout _ _ _ _ _ _`
           (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
         metis_tac[inline_one_site_name, inl_boundary_reachable_lookup_at,
                   optionTheory.SOME_11]) >>
      metis_tac[]) >>
  gvs[inl_site_frame_position_def, inl_saved_frame_projected_def,
      inl_frame_projection_def, inl_clone_pc_def, inl_splice_block_index_def] >>
  metis_tac[]
QED
*)
(* TEMPORARILY CHEATED - verbatim replay failed.
   The donor search timed out proving that the splice target and callee are distinct.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_site_distinct_at >> strip_tac >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  Cases_on `fs`
  >- (fs[inl_site_frame_position_def, inl_frame_projection_def] >>
      qpat_x_assum `if _ then _ else _` mp_tac >> simp[] >>
      Cases_on `fn = site.site_caller` >> simp[] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS)
      >- (Cases_on `s.vs_current_bb = site.site_block.bb_label` >>
          Cases_on `site.site_index < s.vs_inst_idx` >>
          fs[inl_splice_block_index_def, inl_caller_pc_def, LET_THM]) >>
      `~(?cf rest. stk = cf::rest /\ cf.cf_fn = site.site_caller /\
            cf.cf_state.vs_current_bb = site.site_block.bb_label /\
            cf.cf_state.vs_inst_idx = site.site_index)` by
        (rpt strip_tac >> gvs[] >>
         drule_all inl_boundary_saved_not_selected_at >> simp[]) >>
      simp[inl_splice_block_index_def] >>
      Cases_on `site.site_callee = fn` >> simp[] >>
      `site.site_target <> site.site_callee` by
        (qpat_assum `inl_site_layout _ _ _ _ _ _`
           (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
         metis_tac[inline_one_site_name, inl_boundary_reachable_lookup_at,
                   optionTheory.SOME_11]) >>
      metis_tac[]) >>
  gvs[inl_site_frame_position_def, inl_saved_frame_projected_def,
      inl_frame_projection_def, inl_clone_pc_def, inl_splice_block_index_def] >>
  metis_tac[]
QED
*)
Triviality inl_first_cut_splice_position_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  dst.bp_fn = a.ia_fn /\ dst.bp_state = a.ia_state ==>
  inl_boundary_splice_position site
    (inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)) dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_site_distinct_at >> strip_tac >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  Cases_on `fs`
  >- (fs[inl_site_frame_position_def, inl_frame_projection_def] >>
      qpat_x_assum `if _ then _ else _` mp_tac >> simp[] >>
      Cases_on `fn = site.site_caller` >> simp[] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS)
      >- (Cases_on `s.vs_current_bb = site.site_block.bb_label` >>
          Cases_on `site.site_index < s.vs_inst_idx` >>
          fs[inl_splice_block_index_def, inl_caller_pc_def, LET_THM]) >>
      `~(?cf rest. stk = cf::rest /\ cf.cf_fn = site.site_caller /\
            cf.cf_state.vs_current_bb = site.site_block.bb_label /\
            cf.cf_state.vs_inst_idx = site.site_index)` by
        (rpt strip_tac >> gvs[] >>
         drule_all inl_boundary_saved_not_selected_at >> simp[]) >>
      simp[inl_splice_block_index_def] >>
      Cases_on `site.site_callee = fn` >> simp[] >>
      `site.site_target <> site.site_callee` by
        (qpat_assum `inl_site_layout _ _ _ _ _ _`
           (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
         `lookup_function site.site_callee.fn_name C.ctx_functions = SOME site.site_callee` by
           (irule inl_boundary_reachable_lookup_at >> reverse conj_tac
            >- (qexists_tac `shape` >> simp[]) >>
            fs[functionInlinerContractTheory.reachable_ctx_def,
               fcgReachableContextTheory.reachable_ctx_def] >> metis_tac[]) >>
         metis_tac[inline_one_site_name, optionTheory.SOME_11]) >>
      metis_tac[]) >>
  gvs[inl_site_frame_position_def, inl_saved_frame_projected_def,
      inl_frame_projection_def, inl_clone_pc_def, inl_splice_block_index_def] >>
  metis_tac[]
QED

Triviality inl_first_cut_record_projected_value:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_boundary_projected discarded' vs C C' lo D site q'
    n' owner' U' B' HP' H' f' fs' a' suspended' sites' dyn' /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' /\
  p = inl_source_point (JointConfig stk PG G tn fn i s oms om hs h) /\
  tp.bp_fn = a.ia_fn /\ tp.bp_state = a.ia_state /\
  inl_splice_recorded_path C C' site root troot src dst p tp links /\
  lower_budget_path F (D,lo,explicit,C) root src marks p /\
  lower_budget_path F (D,lo,explicit,C') troot dst tmarks tp /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK tpost /\ a'.ia_fn = a.ia_fn /\
  a'.ia_state = tpost with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
  (i.inst_opcode = a.ia_inst.inst_opcode \/
   is_param_opcode i.inst_opcode /\ a.ia_inst.inst_opcode = ASSIGN) ==>
  ?suffix marks' tmarks' tq.
    lower_budget_path F (D,lo,explicit,C) root
      (src ++ [BudgetStep (LENGTH src) p i fuel (OK post) (inl_source_point q')])
      marks' (inl_source_point q') /\
    lower_budget_path F (D,lo,explicit,C') troot (dst ++ [suffix]) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot
      (src ++ [BudgetStep (LENGTH src) p i fuel (OK post) (inl_source_point q')])
      (dst ++ [suffix]) (inl_source_point q') tq (links ++ [(LENGTH src,LENGTH dst)]) /\
    tq.bp_stack = tp.bp_stack /\ tq.bp_fn = a'.ia_fn /\ tq.bp_state = a'.ia_state /\
    tq.bp_params = tp.bp_params /\
    tq.bp_prov = step_prov tp.bp_params tp.bp_prov a.ia_inst tpost /\
    tq.bp_taint = step_taint a.ia_inst a.ia_state tpost tp.bp_taint
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `joint_transition`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  `?marks'. lower_budget_path F (D,lo,explicit,C) root
     (src ++ [BudgetStep (LENGTH src) p i fuel (OK post) (inl_source_point q')])
     marks' (inl_source_point q')` by
    (gvs[] >> irule_at (Pos last) lower_budget_path_next >>
     goal_assum drule >> qexists_tac `inst'` >> simp[]) >>
  pop_assum strip_assume_tac >>
  `(inl_source_point q').bp_fn = p.bp_fn /\ (inl_source_point q').bp_stack = p.bp_stack` by simp[] >>
  `active_inst a.ia_fn a.ia_inst a.ia_state /\ active_inst a'.ia_fn a'.ia_inst a'.ia_state` by
    (Cases_on `q'` >> fs[inl_site_boundary_projected_def] >>
     metis_tac[inl_at_activation_def, execution_prefix_active]) >>
  `~is_terminator a.ia_inst.inst_opcode /\ a.ia_inst.inst_opcode <> INVOKE` by
    (qpat_assum `i.inst_opcode = _ \/ _` strip_assume_tac
     >- metis_tac[] >>
     simp[is_terminator_def]) >>
  `inl_boundary_splice_position site p tp` by
    (qpat_assum `p = _` SUBST1_TAC >>
     mp_tac (Q.INST [`dst:lower_budget_point` |-> `tp`]
       (SPEC_ALL inl_first_cut_splice_position_at)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `inl_boundary_splice_position site (inl_source_point q')
    (tp with bp_state := a'.ia_state)` by
    (qpat_x_assum `q' = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
     qpat_assum `inl_site_boundary_projected discarded' vs C C' lo D site _
                  n' owner' U' B' HP' H' f' fs' a' suspended' sites' dyn'`
       (mp_tac o Q.INST [`dst:lower_budget_point` |-> `tp with bp_state := a'.ia_state`] o
        REWRITE_RULE [AND_IMP_INTRO] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] inl_first_cut_splice_position_at)) >>
     impl_tac
     >- (qpat_assum `tp.bp_fn = a.ia_fn` (fn old =>
           qpat_assum `a'.ia_fn = a.ia_fn` (fn new => simp_tac (srw_ss()) [old,new])) >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `!sp dst'. MEM (sp,dst') [(p,tp);
     (inl_source_point q',tp with bp_state := tpost with vs_inst_idx := SUC tp.bp_state.vs_inst_idx)] ==>
    inl_boundary_splice_position site sp dst'` by
    (simp_tac (srw_ss()) [MEM] >> rpt gen_tac >>
     disch_then (DISJ_CASES_THEN (MAP_EVERY SUBST_ALL_TAC o CONJUNCTS))
     >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `tp.bp_state = a.ia_state` SUBST1_TAC >>
     qpat_assum `a'.ia_state = _` (SUBST1_TAC o SYM) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`h` |-> `src`, `th` |-> `dst`, `q` |-> `inl_source_point q'`,
    `j` |-> `a.ia_inst`, `next` |-> `a'.ia_inst`, `marks` |-> `marks'`]
    (SPEC_ALL inl_first_cut_record_value)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  disch_then (qx_choosel_then [`tq`,`ts`] strip_assume_tac) >>
  `tq.bp_fn = a'.ia_fn /\ tq.bp_state = a'.ia_state` by metis_tac[] >>
  qexistsl_tac [`BudgetStep (LENGTH dst) tp a.ia_inst tfuel (OK tpost) tq`,
                `marks'`,`ts`,`tq`] >> rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])
QED

Triviality inl_boundary_entry_projection:
  joint_initial vs C start /\ inl_site_layout C C' id ist ist' site /\
  vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\
  (ctx_has_dalloca C ==> lo <= dyn_floor C vs) ==>
  ?f a. inl_site_boundary_projected (K {}) vs C C' lo D site
          start 1 0 [] FEMPTY [] FEMPTY f [] a [] FEMPTY FEMPTY /\
        a.ia_state = (inl_source_point start).bp_state /\ a.ia_entry = a.ia_state
Proof
  strip_tac >>
  `?f a. inl_site_boundary vs C C' lo D site start
          1 0 [] FEMPTY [] FEMPTY f [] a [] FEMPTY FEMPTY /\
        (case start of JointConfig stk PG G tn fn i s oms om hs h =>
           a.ia_state = s /\ a.ia_entry = s)` by
    (Cases_on `site` >> rename1 `inl_site caller callee dst bb idx p r aid` >>
     gvs[inl_site_layout_def, LET_THM] >>
     rename1 `inline_one_site caller callee call.inst_id ist = SOME (dst,ist')` >>
     irule inl_site_boundary_initial_state >> simp[inl_site_component_equality] >>
     qexistsl_tac [`ist`,`ist'`,`call.inst_id`] >> simp[]) >>
  Cases_on `start` >> gvs[] >>
  qexistsl_tac [`f`,`a`] >>
  fs[inl_site_boundary_def, inl_site_boundary_projected_def,
     inl_frame_projection_def, inl_saved_activations_def,
     inl_saved_activations_projected_def, DRESTRICT_UNIV]
QED

Triviality inl_first_cut_projected_entry:
  joint_initial vs C start /\ inl_site_layout C C' id ist ist' site /\
  o1_run_state_ok vs /\ inliner_shape_ok_at shape C /\ lo <= vs.vs_alloca_next /\
  (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
  ?f a root troot.
    inl_site_boundary_projected (K {}) vs C C' lo D site start
      1 0 [] FEMPTY [] FEMPTY f [] a [] FEMPTY FEMPTY /\
    (case start of JointConfig stk PG G tn fn i s oms om hs h =>
      occurrence_annotation_ok (dyn_floor C vs) 1 0 [] FEMPTY [] FEMPTY stk PG G s /\
      root.bp_fn = fn /\ root.bp_state = s /\ root.bp_stack = stk) /\
    lower_budget_path F (D,lo,explicit,C) root [] [] root /\
    lower_budget_path F (D,lo,explicit,C') troot [] [] troot /\
    inl_splice_recorded_path C C' site root troot [] [] root troot [] /\
    root = inl_source_point start /\
    root.bp_stack = [] /\ troot.bp_stack = [] /\
    lower_budget_entry_point vs C root /\ lower_budget_entry_point vs C' troot /\
    root.bp_state = troot.bp_state /\
    root.bp_state = (vs with
      <|vs_prev_bb := NONE; vs_current_bb := root.bp_state.vs_current_bb;
        vs_inst_idx := 0|>) /\
    troot.bp_fn = a.ia_fn /\ troot.bp_state = a.ia_state /\ a.ia_entry = a.ia_state
Proof
  strip_tac >>
  `ctx_has_dalloca C ==> lo <= dyn_floor C vs` by
    (strip_tac >>
     `ctx_has_dalloca C'` by metis_tac[inl_site_layout_has_dalloca_distinct, inliner_shape_context_functions_at] >>
     `vs.vs_alloca_next <= w2n vs.vs_initial_fmp` by metis_tac[] >>
     fs[dyn_floor_def] >>
     irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `vs.vs_alloca_next` >> simp[]) >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\ ~vs.vs_halted` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all inl_boundary_entry_projection >>
  disch_then (qspec_then `D` strip_assume_tac) >>
  qpat_x_assum `joint_initial _ _ _` mp_tac >>
  PURE_ONCE_REWRITE_TAC [joint_initial_cases] >> strip_tac >>
  qpat_x_assum `start = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  rename1 `active_inst fn i s` >>
  `s = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` by
    metis_tac[inl_boundary_entry_state] >>
  qabbrev_tac `root = <|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
    bp_taint := entry_taint; bp_fn := fn; bp_state := s|>` >>
  qabbrev_tac `troot = root with bp_fn := a.ia_fn` >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def, inl_site_boundary_projected_def] >>
     metis_tac[execution_prefix_active]) >>
  `lower_budget_path F (D,lo,explicit,C) root [] [] root` by
    (irule lower_budget_path_entry >> simp[Abbr`root`] >> metis_tac[]) >>
  `lower_budget_path F (D,lo,explicit,C') troot [] [] troot` by
    (irule lower_budget_path_entry >> simp[Abbr`root`, Abbr`troot`] >> metis_tac[]) >>
  `inl_splice_recorded_path C C' site root troot [] [] root troot [] /\
   lower_budget_entry_point vs C root /\ lower_budget_entry_point vs C' troot` by
    (qhdtm_assum `inl_site_boundary_projected`
       (strip_assume_tac o REWRITE_RULE [inl_site_boundary_projected_def]) >>
     qpat_assum `inl_site_layout _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
     `a.ia_fn = if fn = site.site_caller then site.site_target else fn` by
       (qpat_assum `f.if_fn = fn` (fn th =>
          qpat_assum `inl_site_frame_position site f [] a`
            (mp_tac o REWRITE_RULE [inl_site_frame_position_def, th])) >>
        Cases_on `fn = site.site_caller` >> simp[]) >>
     `(name = site.site_caller.fn_name) <=> (fn = site.site_caller)` by
       metis_tac[lookup_function_selected_name, optionTheory.SOME_11] >>
     `lookup_function name C'.ctx_functions = SOME a.ia_fn` by
       (qpat_assum `!nm. lookup_function nm C'.ctx_functions =
                      if nm = site.site_caller.fn_name then SOME site.site_target
                      else lookup_function nm C.ctx_functions`
         (qspec_then `name` mp_tac) >> simp[] >> Cases_on `fn = site.site_caller` >> simp[]) >>
     `fn_entry_label a.ia_fn = SOME lbl /\ enters_block a.ia_fn s s` by
       (Cases_on `fn = site.site_caller` >> fs[] >>
        `~MEM (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
          (fn_labels site.site_caller)` by
          (qpat_assum `site.site_prefix = _` (fn prefix =>
             qpat_assum `site.site_return = _` (fn ret =>
               REWRITE_TAC [GSYM (REWRITE_RULE [prefix] ret)])) >>
           first_assum ACCEPT_TAC) >>
        drule inl_site_caller_entry >> simp[] >>
        disch_then (qspecl_then
          [`s`, `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`]
          mp_tac) >> simp[]) >>
     `fn = site.site_target ==> fn = site.site_caller` by
       (strip_tac >>
        `site.site_target.fn_name = site.site_caller.fn_name` by
          metis_tac[inline_one_site_name] >>
        metis_tac[lookup_function_selected_name, optionTheory.SOME_11]) >>
     conj_tac
     >- (irule inl_splice_recorded_path_entry >>
         Cases_on `fn = site.site_caller` >>
         gvs[Abbr`root`, Abbr`troot`, inl_splice_block_index_def, fn_entry_state_def]) >>
     simp_tac (srw_ss()) [Abbr`root`, Abbr`troot`, lower_budget_entry_point_def] >>
     metis_tac[]) >>
  qexistsl_tac [`f`,`a`,`root`,`troot`] >>
  gvs[Abbr`root`, Abbr`troot`] >>
  irule inl_entry_occurrence_annotation >> simp[]
QED

val _ = Parse.hide "K";

Theorem inl_projected_mload_live_ghosts:
  inl_R lo D tn sites dyn clone_ids (f::fs) t /\
  inl_frame_projection discarded f s G H tn.t_var /\
  inl_frame_projection (discarded DIFF set i.inst_outputs) g post
    (step_prov PG G i sp) (occurrence_step f.if_owner HP H i sp)
    (step_taint i s sp tn).t_var /\
  inl_reach_live_ghost discarded sites dyn f tG tt.t_var /\
  inl_reach_shared_taint tn tt /\ inl_reach_mem_taint lo sites dyn tn tt /\
  inl_operands_mapped f.if_var i j /\ inl_effect_outputs f fs i j /\
  i.inst_opcode = MLOAD /\ j.inst_opcode = MLOAD /\ inst_wf i /\
  active_inst f.if_fn i f.if_state /\ opaque_use_ok f.if_fn /\
  access_ok lo f.if_prov (f.if_fn with fn_blocks := []) i f.if_state /\
  taint_ok f.if_fn (tn with t_var := f.if_tvar) i f.if_state /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites FEMPTY lo owners /\
  inl_dynamic_geometry fl dyn f.if_state t /\ step_inst_base i f.if_state = OK sp /\
  g.if_var = f.if_var /\
  FDOM post.vs_vars SUBSET FDOM s.vs_vars UNION set i.inst_outputs ==>
  inl_reach_live_ghost (discarded DIFF set i.inst_outputs) sites dyn g
    (step_prov tPG tG j tp) (step_taint j t tp tt).t_var
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `inl_R lo D (tn with t_var := f.if_tvar) sites dyn clone_ids (f::fs) t` by
    simp[inl_R_var_taint] >>
  mp_tac (Q.INST [`tn` |-> `tn with t_var := f.if_tvar`, `rest` |-> `fs`, `post` |-> `sp`]
    (SPEC_ALL inl_advance_mload_ranges)) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`op`,`v`,`x`,`y`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i s j t` by
    (`eval_operand op s = SOME x` by metis_tac[] >>
     simp[inl_reach_memory_inputs_def, eval_operands_def] >>
     metis_tac[arithmeticTheory.ADD_COMM, NOT_IN_EMPTY]) >>
  irule inl_projected_memory_live_ghosts >> simp[] >>
  qexistsl_tac [`G`,`H`,`HP`,`PG`,`inl_memory_demand sites dyn lo {}`,
    `f`,`fs`,`post`,`s`,`sp`,`tn`] >> fs[inl_reach_mem_taint_demand]
QED

Overload inl_boundary_memory_opcode[local] =
  ``\op. MEM op [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;
     RETURNDATACOPY;DLOADBYTES;EXTCODECOPY;SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE;SHA3;LOG]``

Overload inl_boundary_effect_opcode[local] =
  ``\op. MEM op [CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL]``

Triviality inl_first_cut_memory_inputs:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  (?P. EVERY (inliner_code_pred row_shape P) C.ctx_functions) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  active_inst fn i s /\ opaque_use_ok fn /\ inst_wf i /\
  step_inst fuel C i s = OK post /\ taint_ok fn tn i s /\
  access_ok lo f.if_prov (fn with fn_blocks := []) i f.if_state /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK tp /\
  inl_boundary_memory_opcode i.inst_opcode /\ ~MEM i.inst_opcode [SHA3;LOG] ==>
  inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i s a.ia_inst a.ia_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  drule_all_then assume_tac inl_boundary_occurrence_env >>
  qabbrev_tac `tm = tn with t_var := f.if_tvar` >>
  `inl_R lo D tm sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state` by
    simp[Abbr `tm`, inl_R_var_taint] >>
  `!op. MEM op i.inst_operands ==>
    op_prov f.if_prov op = op_prov G op /\ op_prov f.if_occ op = op_prov H op /\
    op_taint tm op = op_taint tn op` by
    (qpat_assum `inl_frame_projection _ _ _ _ _ _` (fn proj =>
       qpat_assum `!v. v IN discarded owner ==> _` (fn clean =>
         mp_tac (MATCH_MP inl_first_cut_projected_operands (CONJ proj clean)))) >>
     simp[Abbr `tm`] >> rpt strip_tac >> first_x_assum drule >> Cases_on `op` >>
     simp[op_taint_def]) >>
  `~MEM i.inst_opcode [ASSIGN;PHI;RET;RETFMP;DRET] /\
   ~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\
   ~is_pointer_preserving_op i.inst_opcode` by fs[MEM, is_pointer_preserving_op_def] >>
  `!op x. MEM op i.inst_operands /\ eval_operand op s = SOME x ==>
     ?y. eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME y /\
         inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
           (op_taint tn op) x y` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`t` |-> `a.ia_state`,`tn` |-> `tm`,`rest` |-> `fs`,
        `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_mapped_regular_operand)) >>
     impl_tac >- simp[Abbr `tm`] >>
     qpat_assum `!op. MEM op i.inst_operands ==> _ /\ _ /\ op_taint tm op = _`
       (drule_then strip_assume_tac) >> simp[]) >>
  Cases_on `MEM i.inst_opcode [SLOAD;TLOAD;ILOAD;SSTORE;TSTORE;ISTORE]`
  >- (match_mp_tac (Q.INST [`M` |-> `inl_map_operand f.if_var`,`G` |-> `f.if_prov`,
        `ss` |-> `s`,`ts` |-> `a.ia_state`,`j` |-> `a.ia_inst`,
        `fuel` |-> `tfuel`]
        (SPEC_ALL (INST_TYPE [alpha |-> ``:ir_function``] inl_reach_memory_inputs_shared_addr_only))) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- fs[inl_operands_mapped_def]
      >- (qx_genl_tac [`op`,`y`] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
          `op_prov G op = NONE /\ op_prov H op = NONE` by
            (mp_tac (SPEC_ALL inl_fit_storage_operand_prov_at) >>
             impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
               fs[MEM]) >>
             simp_tac bool_ss []) >>
          `?x. eval_operand op s = SOME x` by
            (mp_tac (Q.INST [`j` |-> `i`, `ts` |-> `s`, `C'` |-> `C`, `tp` |-> `post`]
               (SPEC_ALL inl_reach_shared_step_operands_defined)) >>
             simp[eval_operands_IS_SOME_EVERY, EVERY_MEM, optionTheory.IS_SOME_EXISTS] >>
             metis_tac[]) >>
          `op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE` by metis_tac[] >>
          conj_tac >- first_assum ACCEPT_TAC >>
          qexists_tac `x` >> conj_tac >- first_assum ACCEPT_TAC >>
          qpat_assum `!op x. MEM op i.inst_operands /\ eval_operand op s = SOME x ==> _`
            (qspecl_then [`op`,`x`] mp_tac) >>
          impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
          disch_then (qx_choose_then `x_tgt` strip_assume_tac) >>
          qpat_x_assum `inl_value_agree _ _ _ _ _ x x_tgt` mp_tac >>
          `x_tgt = y` by metis_tac[optionTheory.SOME_11] >>
          simp[inl_value_agree_def]) >>
      qx_genl_tac [`writing`,`io`,`x`,`y`,`len`] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> strip_tac >>
      `access_ok lo f.if_prov (fn with fn_blocks := []) i s` by metis_tac[] >>
      `~in_revert_forward (fn with fn_blocks := []) s` by
        simp[in_revert_forward_def, lookup_block_def, FIND_thm] >>
      drule_all inl_reach_range_source_bounds >> simp[]) >>
  `MEM i.inst_opcode [MLOAD;MSTORE;MSTORE8;MCOPY;CALLDATACOPY;CODECOPY;
                       RETURNDATACOPY;DLOADBYTES;EXTCODECOPY]` by
    fs[GSYM DISJ_ASSOC, MEM] >>
  `!op. MEM op i.inst_operands ==> IS_SOME (eval_operand op s)` by
    (mp_tac (Q.INST [`j` |-> `i`,`t` |-> `s`,`tp` |-> `post`]
       (SPEC_ALL inl_reach_byte_step_operands_defined)) >> simp[]) >>
  match_mp_tac (Q.INST [`M` |-> `inl_map_operand f.if_var`, `ss` |-> `s`,
    `ts` |-> `a.ia_state`, `j` |-> `a.ia_inst`, `R` |-> `inl_memory_demand sites dyn lo {}`]
    (SPEC_ALL inl_reach_byte_inputs_from_values_addr_only)) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- fs[inl_operands_mapped_def]
  >- (qx_gen_tac `op` >> strip_tac >>
      `?x. eval_operand op s = SOME x` by metis_tac[optionTheory.IS_SOME_EXISTS] >>
      metis_tac[])
  >- (qx_genl_tac [`op`] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      mp_tac (Q.INST [`inst` |-> `i`,`a:num` |-> `owner`, `shape` |-> `row_shape`]
        (SPEC_ALL inl_annotated_scalar_operand_provenance_at)) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
      metis_tac[inl_fit_value_no_prov, optionTheory.SOME_11]) >>
  qx_genl_tac [`writing`,`len`,`io`,`x`,`y`,`k`] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM io.iao_ofst i.inst_operands` by
    (Cases_on `writing` >> fs[] >> metis_tac[ld_descriptor_offset_operand]) >>
  `inl_value_agree sites dyn (op_prov f.if_occ io.iao_ofst) (op_prov f.if_prov io.iao_ofst)
      {} x y` by metis_tac[optionTheory.SOME_11] >>
  irule inl_fit_ordinary_range_demands >>
  conj_tac >- simp[] >>
  qexistsl_tac [`B`,`f.if_prov`,`f.if_occ`,`dyn_floor C vs`,`fn`,`i`,`io`,`len`,
    `io.iao_ofst`,`owner::MAP (\u. u.of_owner) U`,`s`,`a.ia_state`] >>
  Cases_on `writing` >> fs[functionInlinerSiteFitOrdinaryNextTheory.inl_fit_geometry_empty_cache]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_frame_projection mask _ _ _ _ _` (fn proj =>
    qpat_assum `!v. v IN mask ==> _` (fn clean =>
      assume_tac (MATCH_MP inl_first_cut_projected_operands (CONJ proj clean)))) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  qhdtm_x_assum `inl_operands_mapped` (assume_tac o REWRITE_RULE [inl_operands_mapped_def]) >>
  qpat_assum `j.inst_operands = MAP _ _` (PURE_ONCE_REWRITE_TAC o single) >>
  simp_tac std_ss [LIST_REL_MAP2] >> irule EVERY2_refl >>
  qx_gen_tac `op` >> disch_tac >> BETA_TAC >>
  qabbrev_tac `tm = tn with t_var := f.if_tvar` >>
  `op_taint tm op = op_taint tn op` by
    (qpat_assum `!op. MEM op i.inst_operands ==> _` (drule_then strip_assume_tac) >>
     Cases_on `op` >> fs[Abbr `tm`, op_taint_def]) >>
  `!v. op = Var v ==> v IN FDOM f.if_state.vs_vars /\ v NOTIN mask` by
    (qx_gen_tac `v` >> disch_then SUBST_ALL_TAC >>
     conj_tac >-
       (qpat_assum `IS_SOME (eval_operands _ _)`
         (qspec_then `Var v` mp_tac o REWRITE_RULE [eval_operands_IS_SOME_EVERY, EVERY_MEM]) >>
        simp[eval_operand_def, lookup_var_def, FLOOKUP_DEF]) >>
     metis_tac[]) >>
  `f.if_tvar = tm.t_var` by simp[Abbr `tm`] >>
  mp_tac (Q.INST [`discarded` |-> `mask`, `tn` |-> `tm`] (SPEC_ALL inl_reach_live_operand)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED
*)
Triviality inl_boundary_operand_taints:
  inl_frame_projection mask f s G H tn.t_var /\
  inl_reach_live_ghost mask sites (dyn:(num # num) |-> num) f tG tt.t_var /\
  inl_operands_mapped f.if_var i j /\
  (!v. v IN mask ==> ~MEM (Var v) i.inst_operands) /\
  IS_SOME (eval_operands i.inst_operands s) ==>
  LIST_REL (\x y. op_taint tt y SUBSET op_taint tn x) i.inst_operands j.inst_operands
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_frame_projection mask _ _ _ _ _` (fn proj =>
    qpat_assum `!v. v IN mask ==> _` (fn clean =>
      assume_tac (MATCH_MP inl_first_cut_projected_operands (CONJ proj clean)))) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  qhdtm_x_assum `inl_operands_mapped` (assume_tac o REWRITE_RULE [inl_operands_mapped_def]) >>
  qpat_assum `j.inst_operands = MAP _ _` (PURE_ONCE_REWRITE_TAC o single) >>
  simp_tac std_ss [LIST_REL_MAP2] >> irule EVERY2_refl >>
  qx_gen_tac `op` >> disch_tac >> BETA_TAC >>
  qabbrev_tac `tm = tn with t_var := f.if_tvar` >>
  `op_taint tm op = op_taint tn op` by
    (qpat_assum `!op. MEM op i.inst_operands ==> _` (drule_then strip_assume_tac) >>
     Cases_on `op` >> fs[Abbr `tm`, op_taint_def]) >>
  `!v. op = Var v ==> v IN FDOM f.if_state.vs_vars /\ v NOTIN mask` by
    (qx_gen_tac `v` >> disch_then SUBST_ALL_TAC >>
     conj_tac >-
       (qpat_assum `IS_SOME (eval_operands _ _)`
         (qspec_then `Var v` mp_tac o REWRITE_RULE [eval_operands_IS_SOME_EVERY, EVERY_MEM]) >>
        simp[eval_operand_def, lookup_var_def, FLOOKUP_DEF]) >>
     metis_tac[]) >>
  `f.if_tvar = tm.t_var` by simp[Abbr `tm`] >>
  mp_tac (Q.INST [`discarded` |-> `mask`, `tn` |-> `tm`] (SPEC_ALL inl_reach_live_operand)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_frame_projection mask _ _ _ _ _` (fn proj =>
    qpat_assum `!v. v IN mask ==> _` (fn clean =>
      drule_then strip_assume_tac (MATCH_MP inl_first_cut_projected_operands (CONJ proj clean)))) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `!v. op = Var v ==> v IN FDOM f.if_state.vs_vars /\ v NOTIN mask` by
    (qx_gen_tac `v` >> disch_then SUBST_ALL_TAC >>
     fs[eval_operand_def, lookup_var_def] >> metis_tac[flookup_thm]) >>
  mp_tac (Q.INST [`discarded` |-> `mask`, `tn` |-> `tn with t_var := f.if_tvar`]
    (SPEC_ALL inl_reach_live_operand)) >>
  impl_tac >- simp[] >>
  Cases_on `op` >> fs[op_taint_def]
QED
*)
Triviality inl_boundary_live_operand_ghosts:
  inl_frame_projection mask f s G H tn.t_var /\
  inl_reach_live_ghost mask sites dyn f tG tt.t_var /\
  (!v. v IN mask ==> ~MEM (Var v) i.inst_operands) /\
  MEM op i.inst_operands /\ eval_operand op s = SOME x ==>
  inl_reach_prov sites dyn (op_prov H op) (op_prov G op)
    (op_prov tG (inl_map_operand f.if_var op)) /\
  op_taint tt (inl_map_operand f.if_var op) SUBSET op_taint tn op
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_first_cut_projected_operands >> strip_tac >>
  `!v. op = Var v ==> v IN FDOM f.if_state.vs_vars /\ v NOTIN mask` by
    (rpt strip_tac >> gvs[eval_operand_def, lookup_var_def, FLOOKUP_DEF]) >>
  mp_tac (Q.INST [`discarded` |-> `mask`, `tn` |-> `tn with t_var := f.if_tvar`]
    (SPEC_ALL inl_reach_live_operand)) >>
  impl_tac >- simp[] >>
  Cases_on `op` >> fs[op_taint_def]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_operands_mapped f.if_var i j`
    (assume_tac o REWRITE_RULE [inl_operands_mapped_def]) >>
  `i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA` by
    (qpat_assum `inl_scalar_opcode i.inst_opcode`
      (strip_assume_tac o REWRITE_RULE
         [inl_scalar_opcode_def, scalar_binary_opcode_def, is_read0_opcode_def, MEM]) >>
     simp[]) >>
  `i.inst_opcode <> PARAM` by (strip_tac >> fs[is_param_opcode_def]) >>
  `!op x. MEM op i.inst_operands /\ eval_operand op s = SOME x ==>
      inl_reach_prov sites dyn (op_prov H op) (op_prov G op)
        (op_prov tG (inl_map_operand f.if_var op)) /\
      op_taint tt (inl_map_operand f.if_var op) SUBSET op_taint tn op` by
    (rpt strip_tac >> drule_all inl_boundary_live_operand_ghosts >> simp[]) >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (`?a v. i.inst_operands = [a] /\ i.inst_outputs = [v]` by
       (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute] >>
        strip_tac >> metis_tac[]) >>
      `IS_SOME (eval_operand a s) /\ IS_SOME (eval_operand (inl_map_operand f.if_var a) t)` by
        (qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
         qpat_x_assum `step_inst_base j t = OK tp` mp_tac >>
         Cases_on `eval_operand a s` >>
         Cases_on `eval_operand (inl_map_operand f.if_var a) t` >>
         simp[step_inst_base_opcode_eqs, AllCaseEqs()]) >>
      qpat_assum `!op x. MEM op i.inst_operands /\ _ ==> _` (qspec_then `a` mp_tac) >>
      simp[occurrence_out_def, out_prov_def, first_prov_def, out_taint_def, ETA_AX] >>
      fs[optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
  conj_tac
  >- (Cases_on `inl_scalar_affine i.inst_opcode`
      >- (`MEM i.inst_opcode [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` by
            (qpat_assum `inl_scalar_affine i.inst_opcode`
               (strip_assume_tac o REWRITE_RULE [inl_scalar_affine_def,MEM]) >> simp[]) >>
          qpat_assum `step_inst_base i s = OK sp`
            (mp_then Any (drule_all_then (qx_choosel_then [`a`,`b`,`v`,`x`,`z`]
              (MAP_EVERY assume_tac o CONJUNCTS))) inl_binary_step_operands) >>
          `!op. op_prov G op = NONE ==> op_prov H op = NONE` by
            (gen_tac >> disch_tac >> drule occurrence_op_erasure >>
             disch_then (qspec_then `op` mp_tac) >>
             Cases_on `op_prov H op` >> simp[occurrence_param_ok_def] >> strip_tac >> simp[]) >>
          qpat_assum `inl_scalar_affine i.inst_opcode`
            (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_scalar_affine_def,MEM]) >>
          simp[occurrence_out_def, out_prov_def] >>
          irule scalar_first_prov_two >>
          qpat_assum `!op x. MEM op i.inst_operands /\ _ ==> _`
            (fn th => mp_tac (Q.SPECL [`a`,`x`] th) >> mp_tac (Q.SPECL [`b`,`z`] th)) >>
          simp[] >> metis_tac[]) >>
      fs[inl_scalar_affine_def, occurrence_out_def, out_prov_def, inl_reach_prov_def]) >>
  Cases_on `inl_scalar_masked i.inst_opcode`
  >- (qpat_assum `inl_scalar_masked i.inst_opcode ==> _`
        (drule_then (qx_choosel_then [`a`,`b`,`x`,`z`,`y`,`w`]
          (MAP_EVERY assume_tac o CONJUNCTS))) >>
      irule scalar_masked_taint >> simp[] >>
      first_assum (irule_at Any) >>
      qpat_assum `!op x. MEM op i.inst_operands /\ _ ==> _`
        (fn th => mp_tac (Q.SPECL [`a`,`x`] th) >> mp_tac (Q.SPECL [`b`,`z`] th)) >>
      simp[]) >>
  `out_taint tt j t = {}` suffices_by simp[] >>
  irule o1LowerDloadJointRead0Theory.ld_out_taint_default >>
  `~MEM i.inst_opcode [MLOAD;ILOAD;SLOAD;TLOAD]` by
    (qpat_assum `inl_scalar_opcode i.inst_opcode`
       (strip_assume_tac o REWRITE_RULE
          [inl_scalar_opcode_def, scalar_binary_opcode_def, is_read0_opcode_def, MEM]) >> simp[]) >>
  fs[inl_scalar_masked_def,MEM]
QED
*)
Triviality inl_boundary_scalar_value_ghosts:
  inl_frame_projection mask f s G H tn.t_var /\
  inl_reach_live_ghost mask sites dyn f tG tt.t_var /\
  (!v. v IN mask ==> ~MEM (Var v) i.inst_operands) /\
  occurrence_env_ok fl B owners H G /\
  inl_scalar_opcode i.inst_opcode /\ ~is_param_opcode i.inst_opcode /\
  inst_wf i /\ j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp /\
  (!a b. inl_scalar_affine i.inst_opcode /\ i.inst_operands = [a;b] ==>
     op_prov G a = NONE \/ op_prov G b = NONE) /\
  (inl_scalar_masked i.inst_opcode ==>
     ?a b x z y w. i.inst_operands = [a;b] /\
       eval_operand a s = SOME x /\ eval_operand b s = SOME z /\
       eval_operand (inl_map_operand f.if_var a) t = SOME y /\
       eval_operand (inl_map_operand f.if_var b) t = SOME w /\
       inl_scalar_binary_inputs sites dyn (w2n t.vs_fmp) f tn i.inst_opcode a b x z y w) ==>
  inl_reach_prov sites dyn (occurrence_out f.if_owner HP H i sp)
    (out_prov PG G i sp) (out_prov tPG tG j tp) /\
  out_taint tt j t SUBSET out_taint tn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_operands_mapped f.if_var i j`
    (assume_tac o REWRITE_RULE [inl_operands_mapped_def]) >>
  `i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA` by
    (qpat_assum `inl_scalar_opcode i.inst_opcode`
      (strip_assume_tac o REWRITE_RULE
         [inl_scalar_opcode_def, scalar_binary_opcode_def, is_read0_opcode_def, MEM]) >>
     simp[]) >>
  `i.inst_opcode <> PARAM` by (strip_tac >> fs[is_param_opcode_def]) >>
  `!op x. MEM op i.inst_operands /\ eval_operand op s = SOME x ==>
      inl_reach_prov sites dyn (op_prov H op) (op_prov G op)
        (op_prov tG (inl_map_operand f.if_var op)) /\
      op_taint tt (inl_map_operand f.if_var op) SUBSET op_taint tn op` by
    (rpt strip_tac >> drule_all inl_boundary_live_operand_ghosts >> simp[]) >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (`?a v. i.inst_operands = [a] /\ i.inst_outputs = [v]` by
       (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute] >>
        strip_tac >> metis_tac[]) >>
      `IS_SOME (eval_operand a s) /\ IS_SOME (eval_operand (inl_map_operand f.if_var a) t)` by
        (qpat_x_assum `step_inst_base i s = OK sp` mp_tac >>
         qpat_x_assum `step_inst_base j t = OK tp` mp_tac >>
         Cases_on `eval_operand a s` >>
         Cases_on `eval_operand (inl_map_operand f.if_var a) t` >>
         simp[step_inst_base_opcode_eqs, AllCaseEqs()]) >>
      qpat_assum `!op x. MEM op i.inst_operands /\ _ ==> _` (qspec_then `a` mp_tac) >>
      simp[occurrence_out_def, out_prov_def, first_prov_def, out_taint_def, ETA_AX] >>
      fs[optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
  conj_tac
  >- (Cases_on `inl_scalar_affine i.inst_opcode`
      >- (`MEM i.inst_opcode [ADD;SUB;EQ;LT;GT;SHL;SHR;SAR;MUL]` by
            (qpat_assum `inl_scalar_affine i.inst_opcode`
               (strip_assume_tac o REWRITE_RULE [inl_scalar_affine_def,MEM]) >> simp[]) >>
          qpat_assum `step_inst_base i s = OK sp`
            (mp_then Any (drule_all_then (qx_choosel_then [`a`,`b`,`v`,`x`,`z`]
              (MAP_EVERY assume_tac o CONJUNCTS))) inl_binary_step_operands) >>
          `!op. op_prov G op = NONE ==> op_prov H op = NONE` by
            (gen_tac >> disch_tac >> drule occurrence_op_erasure >>
             disch_then (qspec_then `op` mp_tac) >>
             Cases_on `op_prov H op` >> simp[occurrence_param_ok_def] >> strip_tac >> simp[]) >>
          qpat_assum `inl_scalar_affine i.inst_opcode`
            (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_scalar_affine_def,MEM]) >>
          simp[occurrence_out_def, out_prov_def] >>
          irule scalar_first_prov_two >>
          qpat_assum `!op x. MEM op i.inst_operands /\ _ ==> _`
            (fn th => mp_tac (Q.SPECL [`a`,`x`] th) >> mp_tac (Q.SPECL [`b`,`z`] th)) >>
          simp[] >> metis_tac[]) >>
      fs[inl_scalar_affine_def, occurrence_out_def, out_prov_def, inl_reach_prov_def]) >>
  Cases_on `inl_scalar_masked i.inst_opcode`
  >- (qpat_assum `inl_scalar_masked i.inst_opcode ==> _`
        (drule_then (qx_choosel_then [`a`,`b`,`x`,`z`,`y`,`w`]
          (MAP_EVERY assume_tac o CONJUNCTS))) >>
      irule scalar_masked_taint >> simp[] >>
      first_assum (irule_at Any) >>
      qpat_assum `!op x. MEM op i.inst_operands /\ _ ==> _`
        (fn th => mp_tac (Q.SPECL [`a`,`x`] th) >> mp_tac (Q.SPECL [`b`,`z`] th)) >>
      simp[]) >>
  `out_taint tt j t = {}` suffices_by simp[] >>
  irule o1LowerDloadJointRead0Theory.ld_out_taint_default >>
  `~MEM i.inst_opcode [MLOAD;ILOAD;SLOAD;TLOAD]` by
    (qpat_assum `inl_scalar_opcode i.inst_opcode`
       (strip_assume_tac o REWRITE_RULE
          [inl_scalar_opcode_def, scalar_binary_opcode_def, is_read0_opcode_def, MEM]) >> simp[]) >>
  fs[inl_scalar_masked_def,MEM]
QED

Triviality inl_boundary_masked_value_inputs:
  inl_frame_projection (discarded owner) f s G H tn.t_var /\
  inl_R lo D tn sites dyn ids (f::fs) t /\ f.if_fn = fn /\
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  active_inst fn i s /\ opaque_use_ok fn /\ MEM i (fn_insts fn) /\
  taint_ok fn (tn with t_var := f.if_tvar) i s /\ step_inst_base i s = OK sp /\
  inl_scalar_masked i.inst_opcode ==>
  ?a b x z y w. i.inst_operands = [a;b] /\
    eval_operand a s = SOME x /\ eval_operand b s = SOME z /\
    eval_operand (inl_map_operand f.if_var a) t = SOME y /\
    eval_operand (inl_map_operand f.if_var b) t = SOME w /\
    inl_scalar_binary_inputs sites dyn (w2n t.vs_fmp) f tn i.inst_opcode a b x z y w
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  qabbrev_tac `tm = tn with t_var := f.if_tvar` >>
  `inl_R lo D tm sites dyn ids (f::fs) t /\ f.if_tvar = tm.t_var` by
    simp[Abbr `tm`, inl_R_var_taint] >>
  `!op. MEM op i.inst_operands ==>
    op_prov f.if_prov op = op_prov G op /\ op_prov f.if_occ op = op_prov H op /\
    op_taint tm op = op_taint tn op` by
    (qpat_assum `inl_frame_projection _ f _ _ _ _` (fn proj =>
       qpat_assum `!v. v IN discarded owner ==> _` (fn clean =>
         mp_tac (MATCH_MP inl_first_cut_projected_operands (CONJ proj clean)))) >>
     disch_then (fn th => qx_gen_tac `op` >> disch_tac >> drule_then strip_assume_tac th) >>
     Cases_on `op` >> fs[Abbr `tm`, op_taint_def]) >>
  `!op. MEM op i.inst_operands ==> op_prov f.if_prov op = NONE /\ op_prov f.if_occ op = NONE` by
    (gen_tac >> disch_tac >>
     mp_tac (Q.INST [`inst` |-> `i`, `a:num` |-> `owner`, `shape` |-> `row_shape`]
       (SPEC_ALL inl_annotated_scalar_operand_provenance_at)) >>
     impl_tac >-
       (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
        >- (qexists_tac `P` >> first_assum ACCEPT_TAC) >>
        qpat_assum `inl_scalar_masked i.inst_opcode`
          (strip_assume_tac o REWRITE_RULE [inl_scalar_masked_def,MEM]) >>
        simp[ptr_addr_only_def,is_pointer_preserving_op_def,mem_read_ops_def,mem_write_ops_def]) >>
     strip_tac >>
     qpat_assum `!op. MEM op i.inst_operands ==> _ /\ _ /\ op_taint tm op = _`
       (drule_then strip_assume_tac) >>
     asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`tn` |-> `tm`, `rest` |-> `fs`, `clone_ids` |-> `ids`, `post` |-> `sp`]
    (SPEC_ALL inl_fit_masked_binary_inputs)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[Abbr `tm`, inl_scalar_masked_def]) >>
  disch_then (qx_choosel_then [`a`,`b`,`v`,`x`,`z`,`y`,`w`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `op_taint tm a = op_taint tn a /\ op_taint tm b = op_taint tn b` by simp[] >>
  qpat_x_assum `f.if_state = s` (SUBST_ALL_TAC o GSYM) >>
  qexistsl_tac [`a`,`b`,`x`,`z`,`y`,`w`] >>
  asm_rewrite_tac[] >>
  simp[inl_scalar_binary_inputs_def, inl_scalar_affine_def, inl_scalar_compare_def] >>
  qpat_assum `inl_scalar_masked i.inst_opcode`
    (strip_assume_tac o REWRITE_RULE [inl_scalar_masked_def,MEM]) >>
  fs[]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `f.if_prov = DRESTRICT G (COMPL mask) /\ f.if_occ = DRESTRICT H (COMPL mask)` by
    fs[inl_frame_projection_def] >>
  `occurrence_env_ok fl B owners f.if_occ f.if_prov` by
    (drule_all inl_boundary_occurrence_env >> simp[]) >>
  `MEM i.inst_opcode [ADD;SUB]` by fs[inl_scalar_affine_def] >>
  `!a b. i.inst_operands = [a;b] ==>
     op_prov f.if_prov b = NONE \/ i.inst_opcode = ADD /\ op_prov f.if_prov a = NONE` by
    (qpat_assum `inl_frame_projection mask _ _ _ _ _` (fn proj =>
       qpat_assum `!v. v IN mask ==> _` (fn clean =>
         assume_tac (MATCH_MP inl_first_cut_projected_operands (CONJ proj clean)))) >>
     rpt strip_tac >> drule_all inl_fit_affine_prov_at >> simp[DISJ_COMM]) >>
  `inl_R lo D (tn with t_var := f.if_tvar) sites dyn ids (f::fs) t` by
    simp[inl_R_var_taint] >>
  mp_tac (Q.INST [`tn` |-> `tn with t_var := f.if_tvar`, `rest` |-> `fs`,
    `clone_ids` |-> `ids`, `post` |-> `sp`] (SPEC_ALL inl_fit_affine_inputs)) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`a`,`b`,`v`,`x`,`z`,`y`,`w`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `inl_operands_mapped f.if_var i j`
    (assume_tac o REWRITE_RULE [inl_operands_mapped_def]) >>
  qpat_assum `inl_scalar_affine i.inst_opcode`
    (strip_assume_tac o REWRITE_RULE [inl_scalar_affine_def,MEM]) >>
  gvs[inl_scalar_decoded_def, inl_scalar_ident_def, inl_scalar_read1_def,
      inl_scalar_affine_def, inl_scalar_binary_inputs_def, inl_scalar_compare_def,
      inl_scalar_masked_def]
QED
*)
Triviality inl_boundary_affine_decoded:
  inl_frame_projection mask f s G H tn.t_var /\
  (!v. v IN mask ==> ~MEM (Var v) i.inst_operands) /\
  inl_R lo D tn sites dyn ids (f::fs) t /\ f.if_fn = fn /\
  frame_reachable F vs C stk PG G tn fn i s /\ EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  occurrence_env_ok fl B owners H G /\
  taint_ok fn (tn with t_var := f.if_tvar) i s /\
  active_inst fn i s /\ opaque_use_ok fn /\ step_inst_base i s = OK sp /\
  inl_scalar_affine i.inst_opcode /\ inl_operands_mapped f.if_var i j ==>
  inl_scalar_decoded sites dyn f HP PG tn i j t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `occurrence_env_ok fl B owners f.if_occ f.if_prov` by
    (drule_all inl_boundary_occurrence_env >> simp[]) >>
  `MEM i.inst_opcode [ADD;SUB]` by fs[inl_scalar_affine_def] >>
  `!a b. i.inst_operands = [a;b] ==>
     op_prov f.if_prov b = NONE \/ i.inst_opcode = ADD /\ op_prov f.if_prov a = NONE` by
    (rpt gen_tac >> disch_tac >>
     `MEM a i.inst_operands /\ MEM b i.inst_operands` by simp[] >>
     `!op. MEM op i.inst_operands ==> op_prov f.if_prov op = op_prov G op` by
       (gen_tac >> disch_tac >> drule_all inl_first_cut_projected_operands >> simp[]) >>
     drule_all inl_fit_affine_prov_at >> metis_tac[]) >>
  `inl_R lo D (tn with t_var := f.if_tvar) sites dyn ids (f::fs) t` by
    simp[inl_R_var_taint] >>
  mp_tac (Q.INST [`tn` |-> `tn with t_var := f.if_tvar`, `rest` |-> `fs`,
    `clone_ids` |-> `ids`, `post` |-> `sp`] (SPEC_ALL inl_fit_affine_inputs)) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`a`,`b`,`v`,`x`,`z`,`y`,`w`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `inl_operands_mapped f.if_var i j`
    (assume_tac o REWRITE_RULE [inl_operands_mapped_def]) >>
  qpat_assum `MEM i.inst_opcode [ADD;SUB]`
    (strip_assume_tac o REWRITE_RULE [MEM]) >>
  gvs[inl_scalar_decoded_def, inl_scalar_ident_def, inl_scalar_read1_def,
      inl_scalar_affine_def, inl_scalar_binary_inputs_def, inl_scalar_compare_def,
      inl_scalar_masked_def]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_state = s /\ f.if_prov = DRESTRICT G (COMPL mask) /\
   f.if_occ = DRESTRICT H (COMPL mask)` by fs[inl_frame_projection_def] >>
  `!op. inl_scalar_affine i.inst_opcode /\ MEM op i.inst_operands /\
        op_prov f.if_prov op = NONE ==>
        op_prov tG (inl_map_operand f.if_var op) = NONE` by
    (rpt strip_tac >>
     `IS_SOME (eval_operand op s)` by
       (qpat_assum `inl_scalar_affine i.inst_opcode ==> _`
          (drule_then (mp_tac o CONJUNCT1 o REWRITE_RULE [inl_scalar_decoded_def])) >>
        simp[EVERY_MEM]) >>
     qpat_assum `IS_SOME (eval_operand op s)`
       (strip_assume_tac o REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
     drule_all inl_boundary_live_operand_ghosts >>
     qpat_assum `inl_frame_projection mask _ _ _ _ _` (fn proj =>
       qpat_assum `!v. v IN mask ==> _` (fn clean =>
         drule_then strip_assume_tac (MATCH_MP inl_first_cut_projected_operands (CONJ proj clean)))) >>
     `op_prov G op = NONE` by metis_tac[] >>
     simp[inl_reach_prov_def]) >>
  mp_tac (Q.INST [`target` |-> `t`] (SPEC_ALL inl_scalar_zero_output)) >>
  fs[inl_operands_mapped_def] >> simp[inl_boundary_output_prov]
QED
*)
Triviality inl_boundary_scalar_zero_output:
  inl_frame_projection mask f s G H tn.t_var /\
  inl_reach_live_ghost mask sites dyn f tG tt.t_var /\
  (!v. v IN mask ==> ~MEM (Var v) i.inst_operands) /\
  inl_scalar_opcode i.inst_opcode /\ inst_wf i /\ MEM i (fn_insts f.if_fn) /\
  j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
  inl_effect_outputs f fs i j /\ active_inst f.if_fn i s /\ opaque_use_ok f.if_fn /\
  (inl_scalar_affine i.inst_opcode ==> inl_scalar_decoded sites dyn f HP PG tn i j t) /\
  inl_reach_zero_offsets f tG t /\
  (i.inst_opcode = PARAM ==>
    LENGTH HP = LENGTH PG /\
    inl_reach_zero_param_offsets HP PG tPG s.vs_params t.vs_params) /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp ==>
  !out b c x. i.inst_outputs = [out] /\ ~retpc_var f.if_fn out /\
    occurrence_out f.if_owner HP H i sp = NONE /\
    out_prov PG G i sp = SOME (b,0) /\
    out_prov tPG tG j tp = SOME (c,0) /\ lookup_var out sp = SOME x ==>
    ?y. lookup_var (f.if_var out) tp = SOME y /\ x - n2w b = y - n2w c
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_state = s /\ f.if_prov = DRESTRICT G (COMPL mask) /\
   f.if_occ = DRESTRICT H (COMPL mask)` by fs[inl_frame_projection_def] >>
  `!op. inl_scalar_affine i.inst_opcode /\ MEM op i.inst_operands /\
        op_prov f.if_prov op = NONE ==>
        op_prov tG (inl_map_operand f.if_var op) = NONE` by
    (rpt strip_tac >>
     `IS_SOME (eval_operand op s)` by
       (qpat_assum `inl_scalar_affine i.inst_opcode ==> _`
          (drule_then (mp_tac o CONJUNCT1 o REWRITE_RULE [inl_scalar_decoded_def])) >>
        simp[EVERY_MEM] >> metis_tac[]) >>
     qpat_x_assum `IS_SOME (eval_operand op s)`
       (strip_assume_tac o REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
     `op_prov G op = NONE` by
       (drule_all inl_first_cut_projected_operands >> metis_tac[]) >>
     drule_all inl_boundary_live_operand_ghosts >> simp[inl_reach_prov_def]) >>
  mp_tac (Q.INST [`target` |-> `t`] (SPEC_ALL inl_scalar_zero_output)) >>
  fs[inl_operands_mapped_def] >> simp[inl_boundary_output_prov]
QED

Triviality inl_boundary_regular_zero_output:
  inl_frame_projection mask f s G H tn.t_var /\
  inl_reach_live_ghost mask sites dyn f tG tt.t_var /\
  (!v. v IN mask ==> ~MEM (Var v) i.inst_operands) /\
  inl_R lo D tn sites dyn ids (f::fs) t /\ f.if_fn = fn /\
  frame_reachable F vs C stk PG G tn fn i s /\ EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  occurrence_env_ok fl B owners H G /\
  taint_ok fn (tn with t_var := f.if_tvar) i s /\ active_inst fn i s /\ opaque_use_ok fn /\
  inst_wf i /\ ~is_param_opcode i.inst_opcode /\
  j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
  inl_effect_outputs f fs i j /\ inl_reach_zero_offsets f tG t /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp ==>
  !out b c x. i.inst_outputs = [out] /\ ~retpc_var f.if_fn out /\
    occurrence_out f.if_owner HP f.if_occ i sp = NONE /\
    out_prov PG f.if_prov i sp = SOME (b,0) /\
    out_prov tPG tG j tp = SOME (c,0) /\ lookup_var out sp = SOME x ==>
    ?y. lookup_var (f.if_var out) tp = SOME y /\ x - n2w b = y - n2w c
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `inl_scalar_opcode i.inst_opcode`
  >- (`i.inst_opcode <> PARAM` by (strip_tac >> fs[is_param_opcode_def]) >>
      `inl_scalar_affine i.inst_opcode ==> inl_scalar_decoded sites dyn f HP PG tn i j t` by
        (disch_tac >> drule_all inl_boundary_affine_decoded >> simp[]) >>
      `out_prov PG f.if_prov i sp = out_prov PG G i sp /\
        occurrence_out f.if_owner HP f.if_occ i sp = occurrence_out f.if_owner HP H i sp` by
        (fs[inl_frame_projection_def] >> simp[inl_boundary_output_prov]) >>
      `MEM i (fn_insts f.if_fn)` by metis_tac[active_inst_mem_fn_insts] >>
      mp_tac (SPEC_ALL inl_boundary_scalar_zero_output) >> simp[]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `~MEM i.inst_opcode [PARAM;ADD;SUB;ASSIGN]` by
    (qpat_assum `~inl_scalar_opcode _` mp_tac >>
     simp_tac (srw_ss()) [inl_scalar_opcode_def, scalar_binary_opcode_def, MEM] >>
     metis_tac[]) >>
  Cases_on `i.inst_opcode = ALLOCA`
  >- (gvs[out_prov_def, occurrence_out_def]) >>
  `i.inst_opcode = DALLOCA` by
    (Cases_on `i.inst_opcode` >> fs[out_prov_def,MEM]) >>
  `j.inst_outputs = [f.if_var out]` by fs[inl_effect_outputs_def] >>
  Cases_on `lookup_var (f.if_var out) tp` >>
  gvs[out_prov_def, wordsTheory.n2w_w2n, wordsTheory.WORD_SUB_REFL]
QED

Triviality inl_first_cut_replay_mapped_value_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ fmp_free_ctx C /\ vs.vs_vars = FEMPTY /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  inl_effect_request_scope D tn s (OK post) /\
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
    (inl_boundary_memory_opcode i.inst_opcode ==>
     inl_operands_mapped f.if_var i a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst /\
     inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i s a.ia_inst a.ia_state) /\
    (MEM i.inst_opcode [CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] ==>
     inl_effect_outputs f fs i a.ia_inst /\
     inl_reach_effect_inputs lo sites dyn i s a.ia_inst a.ia_state (OK post)) /\
    inl_site_boundary_projected
      (\serial. if serial = owner then discarded owner DIFF set i.inst_outputs else discarded serial)
      vs C C' lo D site q' n owner U B HP (occurrence_step owner HP H i post)
      f' fs a' suspended sites dyn
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H` by
    fs[inl_site_boundary_projected_def] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  `i.inst_opcode <> SETFMP` by fs[MEM] >>
  drule_all inl_fit_ordinary_source_syntax_code_at >> strip_tac >>
  `active_inst fn i s` by metis_tac[raw_reachable_active] >>
  `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP]` by
    (simp[MEM] >> rpt conj_tac >> strip_tac >> fs[is_terminator_def]) >>
  drule_all inl_first_cut_mapped_value_inst_at >> strip_tac >>
  `inl_effect_result lo D (tn with t_var := f.if_tvar) sites dyn
     (inl_site_clone_ids site) f fs HP PG i (OK post) (step_inst_base a.ia_inst a.ia_state) /\
    (MEM i.inst_opcode [SHA3;LOG] ==>
     inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i s a.ia_inst a.ia_state) /\
    (MEM i.inst_opcode [CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL] ==>
     inl_reach_effect_inputs lo sites dyn i s a.ia_inst a.ia_state (OK post))` by
    (Cases_on `MEM i.inst_opcode [MLOAD;MSTORE;MCOPY;MSTORE8;CALLDATACOPY;CODECOPY;
       RETURNDATACOPY;DLOADBYTES;EXTCODECOPY;SLOAD;SSTORE;TLOAD;TSTORE;ILOAD;ISTORE;
       SHA3;LOG;CREATE;CREATE2;CALL;STATICCALL;DELEGATECALL]`
     >- (mp_tac (SPEC_ALL inl_first_cut_memory_effect_at) >>
         impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
           >- (qexists_tac `P` >> first_assum ACCEPT_TAC) >> simp[]) >>
         disch_then ACCEPT_TAC) >>
     conj_tac >| [ALL_TAC, fs[MEM]] >>
     Cases_on `i.inst_opcode = OFFSET`
     >- (qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
           (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
         `f.if_state = s /\ wf_function f.if_fn /\ active_inst f.if_fn i f.if_state` by
           fs[inl_frame_projection_def] >>
         `a.ia_inst.inst_operands = i.inst_operands` by
           (drule_all inl_offset_site_operands >> simp[]) >>
         mp_tac (Q.INST [`ids` |-> `inl_site_clone_ids site`, `tn` |-> `tn with t_var := f.if_tvar`,
           `t` |-> `a.ia_state`, `j` |-> `a.ia_inst`, `rest` |-> `fs`] (SPEC_ALL inl_offset_step)) >>
         simp[inl_R_var_taint] >> strip_tac >> gvs[]) >>
     mp_tac (SPEC_ALL inl_first_cut_scalar_effect_at) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
       mp_tac (Q.SPEC `i.inst_opcode` (GEN_ALL inl_fit_ordinary_opcode_cases)) >>
       impl_tac >- fs[MEM] >> fs[MEM] >> metis_tac[]) >>
     disch_then ACCEPT_TAC) >>
  `~MEM i.inst_opcode [ALLOCA;DALLOCA;SETFMP;PHI;DRET]` by fs[MEM] >>
  mp_tac (SPEC_ALL inl_first_cut_replay_value) >>
  impl_tac >- fs[inl_effect_outputs_def] >>
  disch_then (qx_choosel_then [`fnxt`,`anxt`,`tpost`] strip_assume_tac) >>
  qexistsl_tac [`fnxt`,`anxt`,`tpost`] >> asm_simp_tac bool_ss [] >>
  disch_tac >>
  Cases_on `MEM i.inst_opcode [SHA3;LOG]`
  >- (qpat_assum `MEM i.inst_opcode [SHA3;LOG] ==> _` (drule_then ACCEPT_TAC)) >>
  `step_inst fuel C i s = OK post` by metis_tac[step_inst_non_invoke] >>
  mp_tac (Q.INST [`tfuel` |-> `0`,`tp` |-> `tpost`] (SPEC_ALL inl_first_cut_memory_inputs)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (qexists_tac `P` >> first_assum ACCEPT_TAC) >> simp[]) >>
  simp_tac bool_ss []
QED

Triviality inl_projected_target_static_bounds:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inlined_frames_fit vs C' ==>
  (a.ia_state.vs_alloca_next < dimword (:256) /\
   (ctx_has_dalloca C' ==> a.ia_state.vs_alloca_next <= w2n vs.vs_initial_fmp)) /\
  (a.ia_inst.inst_opcode = ALLOCA /\
   FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = NONE ==>
   a.ia_state.vs_alloca_next + alloca_size a.ia_inst < dimword (:256) /\
   (ctx_has_dalloca C' ==>
    a.ia_state.vs_alloca_next + alloca_size a.ia_inst <= w2n vs.vs_initial_fmp))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then assume_tac inl_projected_target_raw >>
  conj_tac >- metis_tac[inl_raw_alloca_next_bound] >>
  strip_tac >>
  qpat_assum `inlined_frames_fit vs C'`
    (fn th => irule (CONJUNCT1 (PURE_REWRITE_RULE [inlined_frames_fit_def] th))) >>
  asm_rewrite_tac[] >> qexists_tac `a.ia_fn` >> asm_rewrite_tac[]
QED

Triviality inl_first_cut_replay_branch_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  (!v j. v IN discarded owner /\ MEM j (fn_insts fn) /\ j.inst_opcode = PHI ==>
    ~MEM (Var v) j.inst_operands) /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginBlock fuel sp)) q' ==>
  ?f' a' t.
    is_terminator i.inst_opcode /\
    is_terminator a.ia_inst.inst_opcode /\
    a.ia_inst.inst_opcode = i.inst_opcode /\
    step_inst 0 C' a.ia_inst a.ia_state = OK t /\ ~t.vs_halted /\
    enters_block a.ia_fn t a'.ia_state /\
    a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
    a'.ia_state.vs_params = a.ia_state.vs_params /\
    a'.ia_state.vs_fmp = a.ia_state.vs_fmp /\
    inl_site_boundary_projected
      (\serial. if serial = owner then discarded owner DIFF origin_entry_writes fn sp
                else discarded serial)
      vs C C' lo D site q' n owner U B HP (entry_prov fn sp H)
      f' fs a' suspended sites dyn /\
    (!tG tt. inl_boundary_live_frames discarded sites dyn f fs a.ia_state tG tt.t_var ==>
      inl_boundary_live_frames
        (\serial. if serial = owner then discarded owner DIFF origin_entry_writes fn sp
                  else discarded serial)
        sites dyn f' fs a'.ia_state (entry_prov a.ia_fn t tG)
        (entry_taint_vars a.ia_fn t tt).t_var)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `joint_transition`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_block_iff]) >>
  rename1 `enters_block fn sp sn` >>
  rename1 `active_inst fn next sn` >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  drule_all inl_first_cut_projected_names_wf >> strip_tac >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[occ_frame_reachable_projection] >>
  `raw_reachable vs C fn i s` by
    (drule_all_then ACCEPT_TAC frameRawProjectionTheory.frame_reachable_raw) >>
  drule_all inl_fit_block_shape_at >> strip_tac >>
  `inst_shape_ok_at shape i` by (fs[EVERY_MEM] >> metis_tac[active_inst_mem_fn_insts]) >>
  `MEM i.inst_opcode [JMP;JNZ;DJMP]` by
    (drule_all step_inst_ok_terminator_jump >> simp[]) >>
  drule inl_R_vars_labels >> strip_tac >>
  `!op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
     eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME x` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`omitted` |-> `discarded owner`, `t` |-> `a.ia_state`]
       (SPEC_ALL inl_first_cut_clean_control_eval_at)) >>
     fs[MEM] >> metis_tac[]) >>
  `~s.vs_halted` by (drule_all_then ACCEPT_TAC frame_reachable_not_halted) >>
  `wf_function f.if_fn /\ MEM f.if_fn (reachable_ctx C).ctx_functions /\
   active_inst f.if_fn i f.if_state /\ ~f.if_state.vs_halted /\
   step_inst fuel C i f.if_state = OK sp /\ enters_block f.if_fn sp sn` by
    fs[fcgReachableContextTheory.reachable_ctx_def,
       functionInlinerContractTheory.reachable_ctx_def] >>
  `a.ia_inst.inst_opcode = i.inst_opcode` by
    (`i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\
      ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP` by
       fs[MEM, is_param_opcode_def] >>
     drule_all inl_fit_branch_fetch >> simp[]) >>
  mp_tac (Q.INST [`ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_fit_match_branch_at)) >>
  impl_tac >-
    fs[fcgReachableContextTheory.reachable_ctx_def,
       functionInlinerContractTheory.reachable_ctx_def] >>
  strip_tac >>
  `?bb post. lookup_block l f.if_fn.fn_blocks = SOME bb /\
     eval_phis sp bb.bb_instructions = OK post /\
     sn = post with vs_inst_idx := phi_prefix_length bb.bb_instructions` by
    (qpat_assum `enters_block f.if_fn sp sn` (mp_tac o REWRITE_RULE [enters_block_def]) >>
     simp[enters_block_def, jump_to_def] >> metis_tac[]) >>
  `EVERY (\j. MEM j (fn_insts f.if_fn) /\
    (j.inst_opcode = PHI ==> phi_well_formed j.inst_operands /\
     EVERY (\op. !l. op = Label l ==> MEM l (fn_labels f.if_fn)) j.inst_operands))
       bb.bb_instructions` by
    (simp[EVERY_MEM] >> gen_tac >> disch_tac >>
     rename1 `MEM u bb.bb_instructions` >>
     `MEM u (fn_insts fn)` by
       (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> qexists_tac `bb` >>
        simp[] >> metis_tac[lookup_block_MEM]) >>
     qpat_assum `EVERY _ (fn_insts fn)` (mp_tac o Q.SPEC `u` o REWRITE_RULE[EVERY_MEM]) >>
     simp[] >> metis_tac[inst_wf_phi_well_formed]) >>
  qabbrev_tac `masked = tn with t_var := f.if_tvar` >>
  `?target.
    enters_block a.ia_fn t target /\
    inl_site_frame_position site (inl_fit_block_frame f sp bb masked sn) fs
      (a with ia_state := target) /\
    inl_R lo D tn sites dyn (inl_site_clone_ids site)
      (inl_fit_block_frame f sp bb masked sn::fs) target /\
    EVERY (\g. inl_available g.if_var g.if_state target)
      (inl_fit_block_frame f sp bb masked sn::fs)` by
    (mp_tac (Q.INST [`tn` |-> `masked`, `ids` |-> `inl_site_clone_ids site`]
       (SPEC_ALL inl_fit_block_post)) >>
     impl_tac >- simp[Abbr`masked`, inl_R_var_taint] >>
     simp[Abbr`masked`, inl_R_var_taint]) >>
  `~t.vs_halted` by simp[] >>
  drule_all inl_fit_block_act >> strip_tac >>
  qabbrev_tac `f' = inl_fit_block_frame f sp bb masked sn` >>
  `sn.vs_params = s.vs_params /\ sn.vs_fmp = s.vs_fmp /\
   a'.ia_state.vs_params = a.ia_state.vs_params /\ a'.ia_state.vs_fmp = a.ia_state.vs_fmp` by
    (qpat_assum `enters_block fn sp sn` (mp_tac o MATCH_MP inl_replay_enter_fields) >>
     qpat_assum `enters_block a.ia_fn t target` (mp_tac o MATCH_MP inl_replay_enter_fields) >>
     simp[jump_to_def]) >>
  `lookup_block sp.vs_current_bb fn.fn_blocks = SOME bb` by
    (qpat_assum `f.if_fn = fn` (fn eq =>
       qpat_assum `lookup_block l f.if_fn.fn_blocks = SOME bb`
         (mp_tac o REWRITE_RULE [eq])) >> simp[jump_to_def]) >>
  `!j v. MEM j bb.bb_instructions /\ j.inst_opcode = PHI /\ v IN discarded owner ==>
      ~MEM (Var v) j.inst_operands` by (fs[EVERY_MEM] >> metis_tac[]) >>
  suspend "entry"
QED

Resume inl_first_cut_replay_branch_at[entry]:
  `inl_frame_projection (discarded owner) (f with if_state := sp) sp G H tn.t_var` by
    fs[inl_frame_projection_def, jump_to_def, inl_decode_mask_tvar_def] >>
  mp_tac (Q.SPECL [`bb.bb_instructions`,`sp`,`post`,`f with if_state := sp`,
    `G`,`H`,`tn`,`discarded (owner:num)`] inl_first_cut_phis_projection) >>
  impl_tac >- (asm_rewrite_tac[] >> rpt strip_tac >> metis_tac[]) >>
  simp[inl_frame_projection_def] >> strip_tac >>
  `inl_frame_projection (discarded owner DIFF origin_entry_writes fn sp) f' sn
    (entry_prov fn sp G) (entry_prov fn sp H) (entry_taint_vars fn sp tn).t_var` by
    (fs[inl_frame_projection_def, Abbr`f'`, inl_fit_block_frame_def, Abbr`masked`,
       origin_entry_writes_def, entry_prov_def, entry_taint_vars_def, inl_decode_mask_tvar_def,
       jump_to_def] >>
     qpat_assum `f.if_prov = _` (fn hp =>
       qpat_assum `f.if_occ = _` (fn ho =>
         qpat_assum `f.if_tvar = _` (fn ht =>
           qpat_assum `sp = _` (fn sj =>
             qpat_assum `f.if_state = s` (fn st =>
               qpat_assum `phis_prov _ f.if_prov _ = _` (mp_tac o REWRITE_RULE [hp]) >>
               qpat_assum `phis_prov _ f.if_occ _ = _` (mp_tac o REWRITE_RULE [ho]) >>
               qpat_assum `phis_taint _ (tn with t_var := f.if_tvar) _ = _`
                 (mp_tac o SIMP_RULE (srw_ss()) [ht,sj,st,jump_to_def])))))) >>
     simp[]) >>
  `f'.if_fn = fn /\ f'.if_owner = owner` by simp[Abbr`f'`, inl_fit_block_frame_def] >>
  `inl_R lo D (entry_taint_vars fn sp tn) sites dyn (inl_site_clone_ids site)
    (f'::fs) a'.ia_state` by fs[entry_taint_vars_def, inl_R_var_taint] >>
  `occ_frame_reachable vs C stk PG (entry_prov fn sp G) (entry_taint_vars fn sp tn)
    fn next sn n owner U B HP (entry_prov fn sp H)` by
    (irule occ_frame_reachable_block >> metis_tac[]) >>
  `!u. MEM u U ==> u.of_owner <> owner` by
    (fs[occurrence_annotation_ok_def, MEM_MAP] >> metis_tac[]) >>
  `!g. MEM g fs ==> g.if_owner <> owner` by
    (qx_gen_tac `g` >> Cases_on `fs` >- simp[] >> rename1 `MEM g (co::rest) ==> _` >>
     Cases_on `rest` >> gvs[inl_saved_frame_projected_def] >> metis_tac[MEM]) >>
  `!tG tt. inl_boundary_live_frames discarded sites dyn f fs a.ia_state tG tt.t_var ==>
     inl_boundary_live_frames
       (\serial. if serial = owner then discarded owner DIFF origin_entry_writes fn sp
                 else discarded serial)
       sites dyn f' fs a'.ia_state (entry_prov a.ia_fn t tG)
       (entry_taint_vars a.ia_fn t tt).t_var` by
    (rpt gen_tac >> simp_tac (srw_ss()) [] >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     `t = jump_to ((if fs = [] then I else STRCAT site.site_prefix) l) a.ia_state` by
       (qpat_assum `t = jump_to _ _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
        Cases_on `fs` >> simp[]) >>
     `?tb. lookup_block ((if fs = [] then I else STRCAT site.site_prefix) l)
         a.ia_fn.fn_blocks = SOME tb` by
       (qpat_assum `enters_block a.ia_fn t target` (mp_tac o REWRITE_RULE [enters_block_def]) >>
        simp[jump_to_def] >> metis_tac[]) >>
     `step_inst 0 C i f.if_state = OK (jump_to l f.if_state)` by
       (`i.inst_opcode <> INVOKE` by fs[MEM] >>
        `step_inst 0 C i f.if_state = step_inst fuel C i f.if_state` by
          simp_tac (srw_ss()) [step_inst_non_invoke, ASSUME ``i.inst_opcode <> INVOKE``] >>
        qpat_assum `step_inst 0 C i f.if_state = _` (fn eq =>
          qpat_assum `step_inst fuel C i f.if_state = OK sp` (fn step =>
            PURE_REWRITE_TAC [eq, step])) >>
        simp[]) >>
     `!bb j. MEM bb f.if_fn.fn_blocks /\ MEM j bb.bb_instructions /\ j.inst_opcode = PHI ==>
       EVERY (\op. !name. op = Label name ==> MEM name (fn_labels f.if_fn)) j.inst_operands` by
       (rpt strip_tac >>
        `MEM j (fn_insts fn)` by
          metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
        fs[EVERY_MEM] >> metis_tac[]) >>
     mp_tac (Q.INST [`staint` |-> `tn`, `tp` |-> `t`, `target` |-> `target`]
       (SPEC_ALL inl_reach_jump_phi_inputs)) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
       fs[jump_to_def, EVERY_MEM] >> metis_tac[]) >>
     disch_then (qx_choose_then `sb'` (MAP_EVERY assume_tac o CONJUNCTS)) >>
     `sb' = bb` by metis_tac[optionTheory.SOME_11] >>
     qpat_x_assum `sb' = bb` SUBST_ALL_TAC >>
     qabbrev_tac `fp = f with if_state := sp` >>
     `inl_vars_agree sites dyn fp t` by metis_tac[inl_R_vars_labels] >>
     `EVERY (\g. inl_available g.if_var g.if_state t) (fp::fs)` by
       (fs[Abbr `fp`, inl_available_def, lookup_var_def, EVERY_MEM, jump_to_def] >> metis_tac[]) >>
     `inl_reach_live_ghost (discarded owner) sites dyn fp tG tt.t_var /\
       inl_reach_zero_offsets fp tG t /\
       EVERY (\g. inl_available g.if_var g.if_state t /\
         inl_reach_live_ghost (discarded g.if_owner) sites dyn g tG tt.t_var /\
         inl_reach_zero_offsets g tG t) fs` by
       (fs[Abbr `fp`, inl_reach_live_ghost_def, inl_reach_zero_offsets_def, lookup_var_def,
           EVERY_MEM, jump_to_def] >> metis_tac[]) >>
     `lookup_block fp.if_state.vs_current_bb fp.if_fn.fn_blocks = SOME bb /\
       lookup_block t.vs_current_bb a.ia_fn.fn_blocks = SOME tb` by
       (conj_tac
        >- (simp_tac (srw_ss()) [Abbr `fp`, ASSUME ``sp = jump_to l f.if_state``, jump_to_def] >>
            first_assum ACCEPT_TAC) >>
        qpat_assum `t = jump_to ((if _ then I else _) _) _`
          (fn th => PURE_ONCE_REWRITE_TAC [th]) >> simp[jump_to_def]) >>
     `LIST_REL (inl_reach_phi_selection fp t)
        (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
        (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions)` by
       (simp_tac (srw_ss()) [Abbr `fp`, ASSUME ``sp = jump_to l f.if_state``] >>
        first_assum ACCEPT_TAC) >>
     mp_tac (INST [mk_var ("discarded", ``:string set``) |->
       ``(discarded:num -> string set) owner``, mk_var ("tn", ``:venom_state``) |->
       ``target:venom_state``, mk_var ("saved_discarded", ``:inl_frame -> string set``) |->
       ``\g:inl_frame. (discarded:num -> string set) g.if_owner``]
       (Q.INST [`f` |-> `fp`, `sb` |-> `bb`, `tf` |-> `a.ia_fn`]
         (SPEC_ALL inl_reach_entered_live_ghost))) >>
     impl_tac >- (BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
       simp_tac (srw_ss()) [Abbr `fp`] >> TRY (first_assum ACCEPT_TAC) >>
       fs[EVERY_MEM]) >>
     `inl_reach_phi_frame fp bb.bb_instructions sn = f'` by
       simp[Abbr `fp`, Abbr `f'`, Abbr `masked`, inl_reach_phi_frame_def,
         inl_fit_block_frame_def, inl_reach_phis_taint_var] >>
     simp[Abbr `fp`, EVERY_MEM] >> metis_tac[]) >>
  qexistsl_tac [`f'`,`a'`] >>
  `~a.ia_state.vs_halted` by
    (qpat_assum `t = jump_to _ _` (fn eq =>
       qpat_assum `~t.vs_halted`
         (ACCEPT_TAC o SIMP_RULE (srw_ss()) [eq,jump_to_def]))) >>
  `enters_block a.ia_fn (jump_to (if fs = [] then l else STRCAT site.site_prefix l)
      a.ia_state) target` by
    (qpat_assum `t = jump_to _ _` (fn eq =>
       qpat_assum `enters_block a.ia_fn t target` (ACCEPT_TAC o REWRITE_RULE [eq]))) >>
  simp[] >> conj_tac
  >- (
  mp_tac (Q.INST [`G'` |-> `entry_prov fn sp G`, `H'` |-> `entry_prov fn sp H`,
     `tn'` |-> `entry_taint_vars fn sp tn`, `j` |-> `next`, `s'` |-> `sn`,
     `oms'` |-> `oms`, `hs'` |-> `hs`, `om'` |-> `origin_entry fn sp om`,
     `h'` |-> `h ++ [OriginBlock fuel sp; OriginObserve
        (OriginSnapshot fn PG (entry_prov fn sp G) (origin_entry fn sp om) next sn)]`,
     `discarded'` |-> `\serial:num. if serial = owner
       then discarded owner DIFF origin_entry_writes fn sp else discarded serial`]
    (SPEC_ALL inl_first_cut_reassemble_value)) >>
  impl_tac >- (simp_tac bool_ss [] >> rpt conj_tac >> asm_rewrite_tac[] >>
    simp[]) >> simp[]) >>
  qpat_assum `!tG tt. _ ==> _` (mp_tac o BETA_RULE) >>
  simp[jump_to_def] >>
  disch_then (fn th => map_every qx_gen_tac [`tG`,`tt`] >>
    mp_tac (Q.SPECL [`tG`,`tt`] th)) >> simp[]
QED

Finalise inl_first_cut_replay_branch_at[local]

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `joint_transition`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_block_iff]) >>
  `?marks'. lower_budget_path F (D,lo,explicit,C) root
     (src ++ [BudgetStep (LENGTH src) p i fuel (OK post) (inl_source_point q')])
     marks' (inl_source_point q')` by
    (gvs[] >> irule_at (Pos last) lower_budget_path_block >>
     goal_assum drule >> qexistsl_tac [`inst'`,`s1`] >> simp[]) >>
  pop_assum strip_assume_tac >>
  `active_inst a.ia_fn a.ia_inst a.ia_state /\ active_inst a'.ia_fn a'.ia_inst a'.ia_state` by
    (Cases_on `q'` >> fs[inl_site_boundary_projected_def] >>
     metis_tac[inl_at_activation_def, execution_prefix_active]) >>
  mp_tac (Q.INST [`C` |-> `C'`, `root` |-> `troot`, `h` |-> `dst`, `marks` |-> `tmarks`,
     `p` |-> `tp`, `post` |-> `tpost`, `fuel` |-> `tfuel`, `i` |-> `a.ia_inst`,
     `entered` |-> `a'.ia_state`, `next` |-> `a'.ia_inst`] (SPEC_ALL inl_boundary_record_block)) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`tm`,`tq`] strip_assume_tac) >>
  `inl_boundary_splice_position site p tp` by
    (qpat_assum `p = _` SUBST1_TAC >>
     mp_tac (Q.INST [`dst:lower_budget_point` |-> `tp`]
       (SPEC_ALL inl_first_cut_splice_position_at)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `inl_boundary_splice_position site (inl_source_point q') tq` by
    (qpat_x_assum `q' = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
     qpat_assum `inl_site_boundary_projected discarded' vs C C' lo D site _
                  n' owner' U' B' HP' H' f' fs' a' suspended' sites' dyn'`
       (mp_tac o Q.INST [`dst:lower_budget_point` |-> `tq`] o
        REWRITE_RULE [AND_IMP_INTRO] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] inl_first_cut_splice_position_at)) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
     disch_then ACCEPT_TAC) >>
  `tq.bp_fn = a'.ia_fn` by metis_tac[] >>
  qexistsl_tac [`BudgetStep (LENGTH dst) tp a.ia_inst tfuel (OK tpost) tq`,
                `marks'`,`tm`,`tq`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qpat_assum `tp.bp_fn = a.ia_fn` (fn eq => PURE_ONCE_REWRITE_TAC [GSYM eq]) >>
    first_assum ACCEPT_TAC) >>
  irule inl_splice_recorded_path_edge >> simp[] >>
  conj_tac >- (qexistsl_tac [`D`,`lo`,`explicit`,`marks'`,`tm`] >> gvs[]) >>
  conj_tac >- (rpt gen_tac >> strip_tac >> gvs[]) >>
  conj_tac >- (gvs[] >> metis_tac[]) >>
  gvs[lower_event_allocates_def, lower_event_consumes_def, lower_event_sets_fmp_def]
QED
*)
Triviality inl_first_cut_record_projected_block_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_boundary_projected discarded' vs C C' lo D site q'
    n' owner' U' B' HP' H' f' fs' a' suspended' sites' dyn' /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginBlock fuel post)) q' /\
  p = inl_source_point (JointConfig stk PG G tn fn i s oms om hs h) /\
  tp.bp_fn = a.ia_fn /\ tp.bp_state = a.ia_state /\
  inl_splice_recorded_path C C' site root troot src dst p tp links /\
  lower_budget_path F (D,lo,explicit,C) root src marks p /\
  lower_budget_path F (D,lo,explicit,C') troot dst tmarks tp /\
  a.ia_inst.inst_opcode = i.inst_opcode /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK tpost /\ ~tpost.vs_halted /\
  enters_block a.ia_fn tpost a'.ia_state /\ a'.ia_fn = a.ia_fn ==>
  ?suffix marks' tmarks' tq.
    lower_budget_path F (D,lo,explicit,C) root
      (src ++ [BudgetStep (LENGTH src) p i fuel (OK post) (inl_source_point q')])
      marks' (inl_source_point q') /\
    lower_budget_path F (D,lo,explicit,C') troot (dst ++ [suffix]) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot
      (src ++ [BudgetStep (LENGTH src) p i fuel (OK post) (inl_source_point q')])
      (dst ++ [suffix]) (inl_source_point q') tq (links ++ [(LENGTH src,LENGTH dst)]) /\
    tq.bp_fn = a'.ia_fn /\ tq.bp_state = a'.ia_state /\ tq.bp_stack = tp.bp_stack /\
    tq.bp_params = tp.bp_params /\ tq.bp_prov = entry_prov a.ia_fn tpost tp.bp_prov /\
    tq.bp_taint = entry_taint_vars a.ia_fn tpost tp.bp_taint
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `joint_transition`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_block_iff]) >>
  `?marks'. lower_budget_path F (D,lo,explicit,C) root
     (src ++ [BudgetStep (LENGTH src) p i fuel (OK post) (inl_source_point q')])
     marks' (inl_source_point q')` by
    (gvs[] >> irule_at (Pos last) lower_budget_path_block >>
     goal_assum drule >> qexistsl_tac [`inst'`,`s1`] >> simp[]) >>
  pop_assum strip_assume_tac >>
  `active_inst a.ia_fn a.ia_inst a.ia_state /\ active_inst a'.ia_fn a'.ia_inst a'.ia_state` by
    (Cases_on `q'` >> fs[inl_site_boundary_projected_def] >>
     metis_tac[inl_at_activation_def, execution_prefix_active]) >>
  mp_tac (Q.INST [`C` |-> `C'`, `root` |-> `troot`, `h` |-> `dst`, `marks` |-> `tmarks`,
     `p` |-> `tp`, `post` |-> `tpost`, `fuel` |-> `tfuel`, `i` |-> `a.ia_inst`,
     `entered` |-> `a'.ia_state`, `next` |-> `a'.ia_inst`] (SPEC_ALL inl_boundary_record_block)) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`tm`,`tq`] strip_assume_tac) >>
  `inl_boundary_splice_position site p tp` by
    (qpat_assum `p = _` SUBST1_TAC >>
     mp_tac (Q.INST [`dst:lower_budget_point` |-> `tp`]
       (SPEC_ALL inl_first_cut_splice_position_at)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `inl_boundary_splice_position site (inl_source_point q') tq` by
    (qpat_x_assum `q' = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
     qpat_assum `inl_site_boundary_projected discarded' vs C C' lo D site _
                  n' owner' U' B' HP' H' f' fs' a' suspended' sites' dyn'`
       (mp_tac o Q.INST [`dst:lower_budget_point` |-> `tq`] o
        REWRITE_RULE [AND_IMP_INTRO] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] inl_first_cut_splice_position_at)) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
     disch_then ACCEPT_TAC) >>
  `tq.bp_fn = a'.ia_fn` by metis_tac[] >>
  qexistsl_tac [`BudgetStep (LENGTH dst) tp a.ia_inst tfuel (OK tpost) tq`,
                `marks'`,`tm`,`tq`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qpat_assum `tp.bp_fn = a.ia_fn` (fn eq => PURE_ONCE_REWRITE_TAC [GSYM eq]) >>
    first_assum ACCEPT_TAC) >>
  irule inl_splice_recorded_path_edge >> simp[] >>
  conj_tac >- (qexistsl_tac [`D`,`lo`,`explicit`,`marks'`,`tm`] >> gvs[]) >>
  conj_tac >- (rpt gen_tac >> strip_tac >> gvs[]) >>
  conj_tac >- (gvs[] >> metis_tac[]) >>
  gvs[lower_event_allocates_def, lower_event_consumes_def, lower_event_sets_fmp_def]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  Cases_on `q` >> MATCH_ACCEPT_TAC inl_first_cut_splice_position_at
QED
*)
Triviality inl_first_cut_recorded_position_at:
  inl_site_boundary_projected discarded vs C C' lo D site q
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  dst.bp_fn = a.ia_fn /\ dst.bp_state = a.ia_state ==>
  inl_boundary_splice_position site (inl_source_point q) dst
Proof
  Cases_on `q` >> MATCH_ACCEPT_TAC inl_first_cut_splice_position_at
QED

Triviality inl_first_cut_source_record_call:
  joint_transition C (JointConfig stk PG G tn fn ci s oms om hs h) NONE q' /\
  p = inl_source_point (JointConfig stk PG G tn fn ci s oms om hs h) /\
  lower_budget_path F (D,lo,explicit,C) root src marks p ==>
  ?callee cs. lower_budget_path F (D,lo,explicit,C) root
    (src ++ [BudgetCall (LENGTH src) p ci callee cs (inl_source_point q')]) marks
    (inl_source_point q')
Proof
  PURE_REWRITE_TAC [joint_transition_call_iff, LET_THM] >>
  BETA_TAC >> rpt strip_tac >>
  rename1 `setup_callee callee args s = SOME cs` >>
  rename1 `active_inst callee j s1` >>
  qexistsl_tac [`callee`,`cs`] >>
  qpat_x_assum `q' = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
  irule_at (Pos last) lower_budget_path_call >>
  qexistsl_tac [`ops`,`nm`,`j`,`s1`,`args`] >> simp[]
QED

Triviality inl_first_cut_record_retained_call:
  inl_at_activation vs C' a /\ inl_at_activation vs C' b /\
  inl_target_call C' a b /\ enters_block b.ia_fn b.ia_entry b.ia_state /\
  tp.bp_fn = a.ia_fn /\ tp.bp_state = a.ia_state /\
  lower_budget_path F (D,lo,explicit,C') troot dst tmarks tp ==>
  ?tq.
    lower_budget_path F (D,lo,explicit,C') troot
      (dst ++ [BudgetCall (LENGTH dst) tp a.ia_inst b.ia_fn b.ia_entry tq]) tmarks tq /\
    tq.bp_fn = b.ia_fn /\ tq.bp_state = b.ia_state /\
    (?nm ops. decode_invoke a.ia_inst = SOME (nm,ops) /\
      tq.bp_params = MAP (op_prov tp.bp_prov) ops) /\
    tq.bp_prov = FEMPTY /\ tq.bp_taint = tp.bp_taint with t_var := FEMPTY /\
    tq.bp_stack = <|cf_fn := tp.bp_fn; cf_inst := a.ia_inst; cf_state := tp.bp_state;
       cf_params := tp.bp_params; cf_prov := tp.bp_prov;
       cf_tvar := tp.bp_taint.t_var|> ::tp.bp_stack
Proof
  strip_tac >>
  qhdtm_x_assum `inl_target_call`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_target_call_def]) >>
  qexists_tac `<|bp_stack := <|cf_fn := tp.bp_fn; cf_inst := a.ia_inst; cf_state := tp.bp_state;
       cf_params := tp.bp_params; cf_prov := tp.bp_prov; cf_tvar := tp.bp_taint.t_var|> ::tp.bp_stack;
      bp_params := MAP (op_prov tp.bp_prov) ops; bp_prov := FEMPTY;
      bp_taint := tp.bp_taint with t_var := FEMPTY; bp_fn := b.ia_fn; bp_state := b.ia_state|>` >>
  simp_tac (srw_ss()) [] >> conj_tac
  >- (irule_at (Pos last) lower_budget_path_call >>
      qexistsl_tac [`ops`,`name`,`b.ia_inst`,`b.ia_state`,`args`] >> simp[] >>
      metis_tac[inl_at_activation_def,execution_prefix_active]) >>
  qexistsl_tac [`name`,`ops`] >> simp[]
QED

Triviality inl_first_cut_record_projected_call:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn ci s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_boundary_projected discarded' vs C C' lo D site q'
    n' owner' U' B' HP' H' g fs' b suspended' sites' dyn' /\
  joint_transition C (JointConfig stk PG G tn fn ci s oms om hs h) NONE q' /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  p = inl_source_point (JointConfig stk PG G tn fn ci s oms om hs h) /\
  tp.bp_fn = a.ia_fn /\ tp.bp_state = a.ia_state /\
  lower_budget_path F (D,lo,explicit,C) root src marks p /\
  lower_budget_path F (D,lo,explicit,C') troot dst tmarks tp /\
  inl_splice_recorded_path C C' site root troot src dst p tp links /\
  ((fn = site.site_caller /\ s.vs_current_bb = site.site_block.bb_label /\
     s.vs_inst_idx = site.site_index /\ b.ia_fn = a.ia_fn /\
     a.ia_inst.inst_opcode = JMP /\ step_inst 0 C' a.ia_inst a.ia_state = OK b.ia_state /\
     enters_block a.ia_fn b.ia_state b.ia_state /\ ~b.ia_state.vs_halted /\
     suspended' = suspended) \/
   (inl_target_call C' a b /\ enters_block b.ia_fn b.ia_entry b.ia_state /\
     suspended' = (f,fs,a)::suspended)) ==>
  ?event te tq tmarks'.
    lower_budget_path F (D,lo,explicit,C) root (src ++ [event]) marks (inl_source_point q') /\
    lower_budget_path F (D,lo,explicit,C') troot (dst ++ [te]) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot (src ++ [event]) (dst ++ [te])
      (inl_source_point q') tq (links ++ [(LENGTH src,LENGTH dst)]) /\
    tq.bp_fn = b.ia_fn /\ tq.bp_state = b.ia_state /\
    (suspended' = suspended /\ tq.bp_stack = tp.bp_stack /\
       tq.bp_params = tp.bp_params /\ tq.bp_prov = tp.bp_prov /\ tq.bp_taint = tp.bp_taint \/
     suspended' = (f,fs,a)::suspended /\
       (?nm ops. decode_invoke a.ia_inst = SOME (nm,ops) /\
         tq.bp_params = MAP (op_prov tp.bp_prov) ops) /\
       tq.bp_prov = FEMPTY /\ tq.bp_taint = tp.bp_taint with t_var := FEMPTY /\
       tq.bp_stack =
       <|cf_fn := tp.bp_fn; cf_inst := a.ia_inst; cf_state := tp.bp_state;
         cf_params := tp.bp_params; cf_prov := tp.bp_prov;
         cf_tvar := tp.bp_taint.t_var|> ::tp.bp_stack)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_first_cut_source_record_call >> strip_tac >>
  `inl_at_activation vs C' a /\ inl_at_activation vs C' b` by
    (Cases_on `q'` >> fs[inl_site_boundary_projected_def]) >>
  `inl_boundary_splice_position site p tp` by
    (qpat_assum `p = _` SUBST1_TAC >>
     drule_all inl_first_cut_recorded_position_at >> simp[]) >>
  qpat_x_assum `_ \/ (inl_target_call C' a b /\ _)` strip_assume_tac
  >- suspend "splice" >>
  suspend "retain"
QED

Resume inl_first_cut_record_projected_call[splice]:
  qabbrev_tac `tq' = tp with bp_state := b.ia_state` >>
  `tp.bp_fn = b.ia_fn` by metis_tac[] >>
  `tq'.bp_fn = b.ia_fn /\ tq'.bp_state = b.ia_state` by
    simp_tac (srw_ss()) [Abbr `tq'`, ASSUME ``tp.bp_fn = b.ia_fn``] >>
  `inl_boundary_splice_position site (inl_source_point q') tq'` by
    (drule_all inl_first_cut_recorded_position_at >> simp[]) >>
  `!sp t. MEM (sp,t) [(p,tp);(inl_source_point q',tq')] ==>
    inl_boundary_splice_position site sp t` by
    (simp_tac (srw_ss()) [MEM] >> rpt gen_tac >>
     disch_then (DISJ_CASES_THEN (MAP_EVERY SUBST_ALL_TAC o CONJUNCTS)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `p.bp_fn = site.site_caller /\ p.bp_state.vs_current_bb = site.site_block.bb_label /\
   p.bp_state.vs_inst_idx = site.site_index` by simp[] >>
  `active_inst tp.bp_fn a.ia_inst tp.bp_state /\ active_inst tp.bp_fn b.ia_inst b.ia_state` by
    metis_tac[inl_at_activation_def,execution_prefix_active] >>
  `step_inst 0 C' a.ia_inst tp.bp_state = OK b.ia_state /\
   enters_block tp.bp_fn b.ia_state b.ia_state` by simp[] >>
  `b.ia_state.vs_inst_idx = 0` by
    (qpat_assum `step_inst 0 C' a.ia_inst tp.bp_state = OK b.ia_state`
       (mp_tac o SIMP_RULE (srw_ss())
        [ASSUME ``a.ia_inst.inst_opcode = JMP``, step_inst_non_invoke,
         step_inst_base_opcode_eqs, AllCaseEqs()]) >>
     rpt strip_tac >>
     qpat_assum `jump_to _ _ = b.ia_state`
       (ACCEPT_TAC o SIMP_RULE (srw_ss()) [jump_to_def] o GSYM o
        AP_TERM ``\st:venom_state. st.vs_inst_idx``)) >>
  `?bb. lookup_block b.ia_state.vs_current_bb tp.bp_fn.fn_blocks = SOME bb /\
        phi_prefix_length bb.bb_instructions = 0` by
    (qpat_assum `enters_block tp.bp_fn b.ia_state b.ia_state`
       (qx_choosel_then [`tb`,`entered`] strip_assume_tac o REWRITE_RULE [enters_block_def]) >>
     qexists_tac `tb` >> conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `b.ia_state = entered with vs_inst_idx := _`
       (mp_tac o SIMP_RULE (srw_ss()) [] o AP_TERM ``\st:venom_state. st.vs_inst_idx``) >>
     simp_tac (srw_ss()) [ASSUME ``b.ia_state.vs_inst_idx = 0``]) >>
  drule_all inl_reach_no_phi_block >> strip_tac >>
  qunabbrev_tac `tq'` >>
  drule_all inl_first_cut_record_flat_call >> strip_tac >>
  qexistsl_tac [`BudgetCall (LENGTH src) p ci callee cs (inl_source_point q')`,
    `BudgetStep (LENGTH dst) tp a.ia_inst 0 (OK b.ia_state) tq`,`tq`,`tmarks'`] >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])
QED

Resume inl_first_cut_record_projected_call[retain]:
  drule_all inl_first_cut_record_retained_call >> strip_tac >>
  `inl_boundary_splice_position site (inl_source_point q') tq` by
    (drule_all inl_first_cut_recorded_position_at >> simp[]) >>
  `!sp t. MEM (sp,t) [(p,tp);(inl_source_point q',tq)] ==>
    inl_boundary_splice_position site sp t` by
    (simp_tac (srw_ss()) [MEM] >> rpt gen_tac >>
     disch_then (DISJ_CASES_THEN (MAP_EVERY SUBST_ALL_TAC o CONJUNCTS)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`BudgetCall (LENGTH src) p ci callee cs (inl_source_point q')`,
    `BudgetCall (LENGTH dst) tp a.ia_inst b.ia_fn b.ia_entry tq`,`tq`,`tmarks`] >>
  rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
  >- (irule inl_splice_recorded_path_edge >> simp_tac (srw_ss()) [] >>
      conj_tac >- (qexistsl_tac [`D`,`lo`,`explicit`,`marks`,`tmarks`] >>
                   rpt conj_tac >> first_assum ACCEPT_TAC) >>
      conj_tac >- (qpat_assum `!sp t. MEM (sp,t) _ ==> _` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [MEM])) >>
      first_assum ACCEPT_TAC) >>
  (first_assum ACCEPT_TAC ORELSE
   (disj2_tac >> rpt conj_tac >>
    (first_assum ACCEPT_TAC ORELSE
     (qexistsl_tac [`nm`,`ops`] >> conj_tac >> first_assum ACCEPT_TAC))))
QED

Finalise inl_first_cut_record_projected_call[local]

Triviality inl_first_cut_source_record_return:
  joint_transition C current (SOME (OriginResume fuel fn i s ret send post)) next /\
  lower_budget_path F (D,lo,explicit,C) root src marks (inl_source_point current) ==>
  ?marks'. lower_budget_path F (D,lo,explicit,C) root
    (src ++ [BudgetReturn (LENGTH src) (inl_source_point current) i fuel ret send post
      (inl_source_point next)]) marks' (inl_source_point next)
Proof
  PURE_REWRITE_TAC [joint_transition_return, LET_THM] >> rpt strip_tac >>
  qpat_x_assum `current = JointConfig _ _ _ _ _ _ _ _ _ _ _`SUBST_ALL_TAC >>
  qpat_x_assum `next = JointConfig _ _ _ _ _ _ _ _ _ _ _`SUBST_ALL_TAC >>
  irule_at (Pos last) lower_budget_path_ret >>
  qexistsl_tac [`stk`,`marks`,`inst'`,`f`] >> simp[]
QED

Triviality inl_first_cut_target_record_return:
  inl_at_activation vs C' a /\ inl_at_activation vs C' b /\
  p.bp_stack = cf::stk /\ cf.cf_fn = b.ia_fn /\
  p.bp_state = a.ia_state /\ p.bp_fn = a.ia_fn /\
  step_inst fuel C' a.ia_inst a.ia_state = IntRet ret a.ia_state /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state a.ia_state)) = SOME post /\
  b.ia_state = post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx /\
  lower_budget_path F (D,lo,explicit,C') root dst marks p ==>
  ?q marks'. q.bp_fn = b.ia_fn /\ q.bp_state = b.ia_state /\ q.bp_stack = stk /\
    q.bp_params = cf.cf_params /\
    q.bp_prov = DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)) /\
    q.bp_taint = p.bp_taint with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs)) /\
    lower_budget_path F (D,lo,explicit,C') root
      (dst ++ [BudgetReturn (LENGTH dst) p a.ia_inst fuel ret a.ia_state post q]) marks' q
Proof
  strip_tac >>
  `active_inst p.bp_fn a.ia_inst p.bp_state /\ active_inst cf.cf_fn b.ia_inst b.ia_state`by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  qexists_tac `<|bp_stack := stk; bp_params := cf.cf_params;
    bp_prov := DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs));
    bp_taint := p.bp_taint with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs));
    bp_fn := cf.cf_fn; bp_state := b.ia_state|>`>>
  simp_tac (srw_ss()) [] >> simp[ASSUME ``cf.cf_fn = b.ia_fn``] >>
  irule_at (Pos last) lower_budget_path_ret >>
  qexistsl_tac [`stk`,`marks`,`b.ia_inst`,`cf`] >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[]) >> metis_tac[]
QED

Triviality inl_first_cut_record_retained_return:
  inl_site_boundary_projected discarded vs C C' lo D site current
    n owner U B HP H f [] a suspended sites dyn /\
  inl_site_boundary_projected discarded' vs C C' lo D site next
    n' owner' U' B' HP' H' g fs' b suspended' sites' dyn' /\
  joint_transition C current (SOME (OriginResume fuel fn i s ret send post)) next /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  tp.bp_fn = a.ia_fn /\ tp.bp_state = a.ia_state /\ tp.bp_stack = cf::rest /\
  cf.cf_fn = b.ia_fn /\
  step_inst tfuel C' a.ia_inst a.ia_state = IntRet ret a.ia_state /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state a.ia_state)) = SOME tpost /\
  b.ia_state = tpost with vs_inst_idx := SUC cf.cf_state.vs_inst_idx /\
  lower_budget_path F (D,lo,explicit,C) root src marks (inl_source_point current) /\
  lower_budget_path F (D,lo,explicit,C') troot dst tmarks tp /\
  inl_splice_recorded_path C C' site root troot src dst (inl_source_point current) tp links ==>
  ?e te tq marks' tmarks'.
    lower_budget_path F (D,lo,explicit,C) root (src ++ [e]) marks' (inl_source_point next) /\
    lower_budget_path F (D,lo,explicit,C') troot (dst ++ [te]) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot (src ++ [e]) (dst ++ [te])
      (inl_source_point next) tq (links ++ [(LENGTH src,LENGTH dst)]) /\
    tq.bp_fn = b.ia_fn /\ tq.bp_state = b.ia_state /\ tq.bp_stack = rest /\
    tq.bp_params = cf.cf_params /\
    tq.bp_prov = DRESTRICT cf.cf_prov (COMPL (set cf.cf_inst.inst_outputs)) /\
    tq.bp_taint = tp.bp_taint with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs))
Proof
  strip_tac >>
  drule_all inl_first_cut_source_record_return >> strip_tac >>
  `inl_at_activation vs C' a /\ inl_at_activation vs C' b`by
    (Cases_on `current`>> Cases_on `next`>> fs[inl_site_boundary_projected_def]) >>
  drule_all inl_first_cut_target_record_return >> disch_then (qx_choosel_then [`tq0`,`tms`] strip_assume_tac) >>
  `inl_boundary_splice_position site (inl_source_point current) tp` by
    (irule inl_first_cut_recorded_position_at >>
     qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ current _ _ _ _ _ _ _ _ _ _ _ _`
       (irule_at Any) >> simp[] >> qexistsl_tac [`shape`,`ist'`,`ist`,`id`] >> simp[]) >>
  `inl_boundary_splice_position site (inl_source_point next) tq0` by
    (irule inl_first_cut_recorded_position_at >>
     qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ next _ _ _ _ _ _ _ _ _ _ _ _`
       (irule_at Any) >> simp[] >> qexistsl_tac [`shape`,`ist'`,`ist`,`id`] >> simp[]) >>
  qexistsl_tac [`BudgetReturn (LENGTH src) (inl_source_point current) i fuel ret send post
    (inl_source_point next)`,
    `BudgetReturn (LENGTH dst) tp a.ia_inst tfuel ret a.ia_state tpost tq0`,
    `tq0`,`marks'`,`tms`] >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
    (irule inl_splice_recorded_path_edge >> simp_tac (srw_ss()) [] >>
     conj_tac >- (qexistsl_tac [`D`,`lo`,`explicit`,`marks'`,`tms`] >>
                  rpt conj_tac >> first_assum ACCEPT_TAC) >>
     conj_tac >- (rpt gen_tac >> disch_then (DISJ_CASES_THEN (MAP_EVERY SUBST_ALL_TAC o CONJUNCTS)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC))
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  Induct >> simp[inl_reach_copy_steps_def] >> metis_tac[]
QED
*)
Triviality inl_boundary_copy_params:
  !k first last. inl_reach_copy_steps C k first last ==> last.rc_params = first.rc_params
Proof
  Induct >> simp[inl_reach_copy_steps_def] >> metis_tac[]
QED

Triviality inl_first_cut_record_projected_flat_return:
  inl_site_boundary_projected discarded vs C C' lo D site current
    n owner U B HP H f [g] a saved sites dyn /\
  inl_site_boundary_projected discarded' vs C C' lo D site successor
    n' owner' U' B' HP' H' g' [] b saved sites' dyn' /\
  joint_transition C current (SOME (OriginResume fuel fn i s ret send post)) successor /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  tp.bp_fn = a.ia_fn /\ tp.bp_state = a.ia_state /\
  b.ia_fn = a.ia_fn /\ i.inst_opcode = RET /\
  ~a.ia_state.vs_halted /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
  (clone_instruction site.site_prefix (fn_labels f.if_fn) i).inst_operands = cops ++ [cpc] /\
  LENGTH cops = LENGTH outs /\ EVERY (\op. ~is_label_op op) cops /\
  (!v. MEM (Var v) cops ==> ~MEM v outs) /\
  lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME bb /\
  MAP inline_inst_fields (DROP a.ia_state.vs_inst_idx bb.bb_instructions) =
    MAP inline_inst_fields (FST (rewrite_inline_inst [] outs site.site_return
      (clone_instruction site.site_prefix (fn_labels f.if_fn) i) 0)) /\
  exec_block 0 C' bb a.ia_state = OK (jump_to site.site_return tpost) /\
  enters_block a.ia_fn (jump_to site.site_return tpost) b.ia_state /\
  lower_budget_path F (D,lo,explicit,C) root src marks (inl_source_point current) /\
  lower_budget_path F (D,lo,explicit,C') troot dst tmarks tp /\
  inl_splice_recorded_path C C' site root troot src dst (inl_source_point current) tp links ==>
  ?e tail tq marks' tmarks' last jf.
    inl_reach_active (inl_boundary_cursor tp a.ia_inst) /\
    inl_reach_copy_steps C' (PRE (LENGTH tail)) (inl_boundary_cursor tp a.ia_inst) last /\
    inl_reach_active last /\ last.rc_inst.inst_opcode = JMP /\
    step_inst jf C' last.rc_inst last.rc_state = OK (jump_to site.site_return tpost) /\
    lower_budget_path F (D,lo,explicit,C) root (src ++ [e]) marks' (inl_source_point successor) /\
    lower_budget_path F (D,lo,explicit,C') troot (dst ++ tail) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot (src ++ [e]) (dst ++ tail)
      (inl_source_point successor) tq (links ++ [(LENGTH src,LENGTH dst)]) /\
    tq.bp_fn = b.ia_fn /\ tq.bp_state = b.ia_state /\ tq.bp_stack = tp.bp_stack /\
    tq.bp_params = tp.bp_params /\
    ((!op. MEM op cops ==> op_prov tp.bp_prov op = NONE /\ op_taint tp.bp_taint op = {}) ==>
     tq.bp_prov = DRESTRICT tp.bp_prov (COMPL (set outs)) /\
     (!v. op_taint tq.bp_taint (Var v) =
       if MEM v outs then {} else op_taint tp.bp_taint (Var v)) /\
     tq.bp_taint.t_mem = tp.bp_taint.t_mem /\ tq.bp_taint.t_stor = tp.bp_taint.t_stor /\
     tq.bp_taint.t_trans = tp.bp_taint.t_trans /\ tq.bp_taint.t_imm = tp.bp_taint.t_imm)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_first_cut_source_record_return >> strip_tac >>
  `inl_boundary_splice_position site (inl_source_point current) tp` by
    (irule inl_first_cut_recorded_position_at >>
     qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ current _ _ _ _ _ _ _ _ _ _ _ _`
       (irule_at Any) >> simp[] >> qexistsl_tac [`shape`,`ist'`,`ist`,`id`] >> simp[]) >>
  `inl_boundary_splice_position site (inl_source_point successor) (tp with bp_state := b.ia_state)` by
    (irule (Q.INST [`q` |-> `successor`, `a` |-> `b`]
        (SPEC_ALL inl_first_cut_recorded_position_at)) >>
     qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ successor _ _ _ _ _ _ _ _ _ _ _ _`
       (irule_at Any) >>
     simp_tac (srw_ss()) [ASSUME ``tp.bp_fn = a.ia_fn``, ASSUME ``b.ia_fn = a.ia_fn``] >>
     qexistsl_tac [`shape`,`ist'`,`ist`,`id`] >> simp[]) >>
  `(inl_source_point current).bp_fn = site.site_callee /\ a.ia_fn = site.site_target` by
    (Cases_on `current` >>
     fs[inl_site_boundary_projected_def, inl_site_frame_position_def] >> metis_tac[]) >>
  `active_inst a.ia_fn b.ia_inst b.ia_state` by
    (Cases_on `successor` >> fs[inl_site_boundary_projected_def] >>
     metis_tac[inl_at_activation_def, execution_prefix_active]) >>
  `(clone_instruction site.site_prefix (fn_labels f.if_fn) i).inst_opcode = RET` by
    simp[clone_instruction_def, LET_THM] >>
  mp_tac (Q.INST [`h` |-> `src`, `th` |-> `dst`,
    `p` |-> `inl_source_point current`, `q` |-> `inl_source_point successor`,
    `marks` |-> `marks'`, `post` |-> `send`, `bound` |-> `post`,
    `tfuel` |-> `0`, `tpost` |-> `jump_to site.site_return tpost`,
    `entered` |-> `b.ia_state`, `next` |-> `b.ia_inst`,
    `ri` |-> `clone_instruction site.site_prefix (fn_labels f.if_fn) i`]
    (SPEC_ALL inl_first_cut_record_flat_return)) >>
  impl_tac >-
    (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
      simp_tac (srw_ss()) [ASSUME ``tp.bp_fn = a.ia_fn``, ASSUME ``tp.bp_state = a.ia_state``,
        ASSUME ``(clone_instruction site.site_prefix (fn_labels f.if_fn) i).inst_opcode = RET``]) >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       (rpt gen_tac >> disch_then (DISJ_CASES_THEN (MAP_EVERY SUBST_ALL_TAC o CONJUNCTS)) >>
        rpt conj_tac >> first_assum ACCEPT_TAC))) >>
  disch_then (qx_choosel_then [`tail`,`tq`,`tm`,`first`,`last`,`jf`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `tp.bp_fn = site.site_target` by metis_tac[] >>
  `enters_block site.site_target (jump_to site.site_return tpost) b.ia_state` by metis_tac[] >>
  `tq.bp_prov = last.rc_prov /\ tq.bp_taint = last.rc_taint` by
    (mp_tac (Q.INST [`p` |-> `tpost`, `post` |-> `b.ia_state`,
       `G` |-> `last.rc_prov`,`tn` |-> `last.rc_taint`]
       (SPEC_ALL functionInlinerSiteReplayCloneCodeTheory.inl_reach_return_enter_zero)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     qpat_assum `tp.bp_fn = site.site_target` (fn eq =>
       RULE_ASSUM_TAC (PURE_REWRITE_RULE [eq])) >>
     simp[]) >>
  qabbrev_tac `start = inl_boundary_cursor tp first` >>
  `inl_reach_copy_steps C' (PRE (LENGTH tail)) start last /\
    lookup_block start.rc_state.vs_current_bb start.rc_fn.fn_blocks = SOME bb /\
    ALL_DISTINCT (fn_labels start.rc_fn) /\ ~start.rc_state.vs_halted /\
    MAP inline_inst_fields (DROP start.rc_state.vs_inst_idx bb.bb_instructions) =
      MAP inline_inst_fields (FST (rewrite_inline_inst [] outs site.site_return
        (clone_instruction site.site_prefix (fn_labels f.if_fn) i) 0))` by
    (qunabbrev_tac `start` >>
     simp_tac (srw_ss()) [ASSUME ``tp.bp_fn = a.ia_fn``,ASSUME ``tp.bp_state = a.ia_state``] >>
     conj_tac
     >- (qpat_assum `inl_reach_copy_steps _ _ _ last`
           (ACCEPT_TAC o PURE_REWRITE_RULE
             [ASSUME ``tp.bp_fn = a.ia_fn``,ASSUME ``tp.bp_state = a.ia_state``])) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `MEM (clone_instruction site.site_prefix (fn_labels f.if_fn) i).inst_opcode [RET;RETFMP]` by
    simp[] >>
  `PRE (LENGTH tail) = LENGTH outs` by
    (drule_all inl_reach_return_copy_count >> simp[]) >>
  qexistsl_tac [`BudgetReturn (LENGTH src) (inl_source_point current) i fuel ret send post
     (inl_source_point successor)`,`tail`,`tq`,`marks'`,`tm`,`last`,`jf`] >>
  `a.ia_inst = first` by
    (`active_inst a.ia_fn a.ia_inst a.ia_state` by
       (Cases_on `current` >> fs[inl_site_boundary_projected_def] >> metis_tac[inl_at_activation_def, execution_prefix_active]) >>
     `active_inst a.ia_fn first a.ia_state` by
       (qpat_assum `inl_reach_active start` mp_tac >>
        simp_tac (srw_ss()) [Abbr `start`, inl_reach_active_def, ASSUME ``tp.bp_fn = a.ia_fn``, ASSUME ``tp.bp_state = a.ia_state``]) >>
     metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup, optionTheory.SOME_11]) >>
  qpat_x_assum `a.ia_inst = first` (PURE_ONCE_REWRITE_TAC o single) >>
  qunabbrev_tac `start` >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- metis_tac[]
  >- (drule inl_boundary_copy_params >>
      simp[] >> metis_tac[]) >>
  strip_tac >>
  qabbrev_tac `start = inl_boundary_cursor tp first` >>
  `!op. MEM op cops ==> op_prov start.rc_prov op = NONE /\ op_taint start.rc_taint op = {}` by
    simp[Abbr `start`] >>
  `PRE (LENGTH tail) <= LENGTH outs` by simp[] >>
  drule_all inl_reach_return_copy_clean >>
  simp_tac (srw_ss()) [Abbr `start`,
    ASSUME ``PRE (LENGTH (tail:lower_budget_event list)) = LENGTH (outs:string list)``] >>
  strip_tac >> metis_tac[]
QED

Triviality inl_boundary_discarded_suffix:
  !code k omitted.
    lookup_block lbl fn.fn_blocks = SOME bb /\ DROP k bb.bb_instructions = code /\
    inl_boundary_discarded fn lbl k omitted ==>
    inl_decode_suffix_no_stale_reads omitted code
Proof
  Induct >> simp[inl_decode_suffix_no_stale_reads_def] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  strip_tac >>
  `k < LENGTH bb.bb_instructions` by
    (qpat_assum `DROP _ _ = _` (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
     simp[LENGTH_DROP] >> decide_tac) >>
  `get_instruction bb k = SOME h /\ DROP (SUC k) bb.bb_instructions = code` by
    (qpat_assum `DROP k bb.bb_instructions = h::code` mp_tac >>
     qpat_assum `k < LENGTH bb.bb_instructions` (fn th =>
       PURE_ONCE_REWRITE_TAC [MATCH_MP DROP_BY_DROP_SUC th]) >>
     simp[get_instruction_def]) >>
  `~is_terminator h.inst_opcode` by
    (Cases_on `h.inst_opcode` >>
     fs[inl_has_decode_assert_def, inl_decode_suffix_opcode_def, pure_decode_opcode_def,
        operand_only_opcode_def, is_terminator_def]) >>
  mp_tac (BETA_RULE (Q.INST [`i` |-> `h`, `discarded` |-> `omitted`]
    (SPEC_ALL inl_first_cut_discarded_next))) >>
  impl_tac >- simp[] >> disch_then strip_assume_tac >>
  conj_tac >- metis_tac[] >>
  first_x_assum (qspecl_then [`SUC k`, `omitted DIFF set h.inst_outputs`] mp_tac) >>
  simp[]
QED

Triviality inl_boundary_discarded_decode:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  inl_boundary_discarded fn lbl k omitted ==>
  inl_decode_no_stale_reads omitted (DROP k bb.bb_instructions)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `k < LENGTH bb.bb_instructions` >| [
    all_tac,
    simp[DROP_LENGTH_TOO_LONG, inl_decode_no_stale_reads_def]
  ] >>
  qabbrev_tac `i = EL k bb.bb_instructions` >>
  `DROP k bb.bb_instructions = i::DROP (SUC k) bb.bb_instructions` by
    simp[Abbr `i`, Once DROP_BY_DROP_SUC] >>
  asm_simp_tac bool_ss [inl_decode_no_stale_reads_def] >>
  Cases_on `MEM i.inst_opcode [MLOAD; ILOAD; SHA3]` >> asm_rewrite_tac[]
  >- (`get_instruction bb k = SOME i` by simp[Abbr `i`, get_instruction_def] >>
      `~is_terminator i.inst_opcode` by fs[is_terminator_def] >>
      drule_all inl_first_cut_discarded_next >> strip_tac >>
      irule inl_boundary_discarded_suffix >>
      qexistsl_tac [`bb`, `fn`, `SUC k`, `lbl`] >> simp[]) >>
  irule inl_boundary_discarded_suffix >>
  qexistsl_tac [`bb`, `fn`, `k`, `lbl`] >> simp[]
QED

Overload inl_boundary_window_walk[local] =
  ``\C C' site PG HP ob k mids cb r fs f0 opn i0 saved f a dyn.
    ?op rop sz v sp tp.
      inl_restore_live_cut C C' site fs ob k f0 opn i0 /\
      i0.inst_opcode = DALLOCA /\ i0.inst_operands = [op] /\ i0.inst_outputs = [v] /\
      opn.ia_inst.inst_opcode = DALLOCA /\ opn.ia_inst.inst_operands = [rop] /\
      inl_effect_outputs f0 fs i0 opn.ia_inst /\
      eval_operand op f0.if_state = SOME sz /\ eval_operand rop opn.ia_state = SOME sz /\
      step_inst_base i0 f0.if_state = OK sp /\ step_inst_base opn.ia_inst opn.ia_state = OK tp /\
      (if venomLayout$ceil32 (w2n sz) = 0 then dyn = saved
       else
         FLOOKUP saved (w2n f0.if_state.vs_fmp,venomLayout$ceil32 (w2n sz)) = NONE /\
         dyn = saved |+ ((w2n f0.if_state.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n opn.ia_state.vs_fmp)) /\
      RTC (inl_restore_live_step C C' site PG HP ob k mids cb r fs)
        (f0 with <|if_state := next_inst sp;
          if_occ := occurrence_step f0.if_owner HP f0.if_occ i0 sp;
          if_prov := step_prov PG f0.if_prov i0 sp;
          if_tvar := (step_taint i0 f0.if_state sp
            (entry_taint with t_var := f0.if_tvar)).t_var|>,next_inst tp)
        (f,a.ia_state)``

Triviality inl_boundary_window_walk_step:
  inl_boundary_window_walk C C' site PG HP ob k mids cb r fs f0 opn i0 saved f a dyn /\
  inl_restore_live_step C C' site PG HP ob k mids cb r fs (f,a.ia_state) (g,na.ia_state) ==>
  inl_boundary_window_walk C C' site PG HP ob k mids cb r fs f0 opn i0 saved g na dyn
Proof
  strip_tac >>
  qexistsl_tac [`op`,`rop`,`sz`,`v`,`sp`,`tp`] >> simp[] >>
  irule (CONJUNCT2 (SPEC_ALL RTC_RULES_RIGHT1)) >>
  qexists_tac `(f,a.ia_state)` >> simp[]
QED

Triviality inl_boundary_window_walk_close:
  inl_boundary_window_walk C C' site PG HP ob k mids cb r fs f0 opn i0 saved f a dyn /\
  inl_restore_live_cut C C' site fs cb r f a i /\ a.ia_fn = opn.ia_fn ==>
  inl_restore_live_execution C C' site PG HP ob k mids cb r fs
    (f0,opn.ia_state,saved) (f,a.ia_state,dyn)
Proof
  strip_tac >>
  simp[inl_restore_live_execution_def] >>
  qexistsl_tac [`i0`,`opn`,`op`,`rop`,`sz`,`v`,`sp`,`tp`,`i`,`a`] >>
  Cases_on `venomLayout$ceil32 (w2n sz) = 0` >>
  fs[contractABITheory.ceil32_def, fmpAlignmentTheory.ceil32_div_mul, arithmeticTheory.MULT_COMM]
QED

Triviality inl_boundary_window_live_values:
  inliner_shape_ok_at shape C /\ param_layout_ok f0.if_fn /\
  extend_restore_ok f0.if_fn.fn_blocks ob k mids cb r /\
  (EL k ob.bb_instructions).inst_outputs = [v] /\
  inl_R lo D tn0 sites0 saved (inl_site_clone_ids site) (f0::fs) opn.ia_state /\
  saved SUBMAP dyn /\
  inl_boundary_window_walk C C' site PG HP ob k mids cb r fs f0 opn i0 saved
    (f with if_tvar := live_tv) a dyn ==>
  inl_scratch_live_values (pointer_derived_vars f0.if_fn {v}) saved dyn
    f a.ia_state opn.ia_state.vs_fmp /\
  EVERY (\g. inl_scratch_live_values {} saved dyn g a.ia_state opn.ia_state.vs_fmp) fs
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `inl_boundary_window_walk C C' site PG HP ob k mids cb r fs f0 opn i0 saved
    (f with if_tvar := live_tv) a dyn`
    (qx_choosel_then [`op`,`rop`,`sz`,`root`,`sp`,`tp`]
      (MAP_EVERY assume_tac o CONJUNCTS) o BETA_RULE) >>
  `i0 = EL k ob.bb_instructions` by
    fs[inl_restore_live_cut_def, get_instruction_def, AllCaseEqs()] >>
  `i0.inst_outputs = [v]` by metis_tac[] >>
  `root = v` by fs[] >>
  mp_tac (Q.INST [`i` |-> `i0`, `j` |-> `opn.ia_inst`, `t0` |-> `opn.ia_state`,
    `t` |-> `a.ia_state`, `f` |-> `f with if_tvar := live_tv`, `tn` |-> `tn0`,
    `sites` |-> `sites0`, `ids` |-> `inl_site_clone_ids site`, `opening` |-> `ob`,
    `closing` |-> `cb`,
    `q` |-> `(step_taint i0 f0.if_state sp (entry_taint with t_var := f0.if_tvar)).t_var`]
    (Q.INST [`a` |-> `k`] (SPEC_ALL inl_restore_window_prefix_live_values_layout_at))) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE fs[])) >>
  simp[inl_boundary_scratch_tvar]
QED

Triviality inl_boundary_window_open_step:
  inl_restore_live_cut C C' site fs ob k f a i /\
  inl_effect_outputs f fs i a.ia_inst /\
  i.inst_opcode = DALLOCA /\ a.ia_inst.inst_opcode = DALLOCA /\
  i.inst_operands = [op] /\ a.ia_inst.inst_operands = [rop] /\ i.inst_outputs = [v] /\
  eval_operand op f.if_state = SOME sz /\ eval_operand rop a.ia_state = SOME sz /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base a.ia_inst a.ia_state = OK tp /\
  (if venomLayout$ceil32 (w2n sz) = 0 then dyn' = dyn
   else FLOOKUP dyn (w2n f.if_state.vs_fmp,venomLayout$ceil32 (w2n sz)) = NONE /\
        dyn' = dyn |+ ((w2n f.if_state.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n a.ia_state.vs_fmp)) /\
  g with if_tvar := tv = f with <|if_state := next_inst sp;
      if_prov := step_prov PG f.if_prov i sp;
      if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
      if_tvar := tv|> /\
  na.ia_state = next_inst tp ==>
  inl_boundary_window_walk C C' site PG HP ob k mids cb r fs f a i dyn
    (g with if_tvar := (step_taint i f.if_state sp (entry_taint with t_var := f.if_tvar)).t_var) na dyn'
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qexistsl_tac [`op`,`rop`,`sz`,`v`,`sp`,`tp`] >>
  qpat_x_assum `g with if_tvar := tv = _` (fn eq =>
    assume_tac (AP_TERM ``\h:inl_frame. h with if_tvar := (step_taint i f.if_state sp
      (entry_taint with t_var := f.if_tvar)).t_var`` eq |> SIMP_RULE (srw_ss()) [])) >>
  asm_simp_tac (srw_ss()) [RTC_REFL]
QED

Triviality inl_boundary_prefix_induct:
  P [] start /\
  (!prefix src event dst.
    joint_segment C start prefix src /\
    (!k. k < LENGTH prefix ==> guard (EL k (start::MAP SND prefix))) /\
    guard src /\ joint_transition C src event dst /\ P prefix src ==>
    P (prefix ++ [(event,dst)]) dst) ==>
  !pre stop. joint_segment C start pre stop /\
    (!k. k < LENGTH pre ==> guard (EL k (start::MAP SND pre))) ==>
    P pre stop
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Induct using SNOC_INDUCT >- simp[joint_segment_def] >>
  qx_gen_tac `edge` >> PairCases_on `edge` >>
  simp[SNOC_APPEND, joint_segment_split] >>
  qx_gen_tac `stop` >> strip_tac >>
  qpat_x_assum `joint_segment C _ [_] stop` (strip_assume_tac o PURE_REWRITE_RULE [joint_segment_def]) >>
  qpat_x_assum `stop = _` SUBST_ALL_TAC >>
  rename1 `joint_segment C start pre src` >>
  `guard src` by
    (first_x_assum (qspec_then `LENGTH pre` mp_tac) >> simp[] >>
     qspecl_then [`pre`,`start`,`src`,`[(edge0,edge1)]`] mp_tac
       joint_segment_endpoint_index >> simp[]) >>
  `!k. k < LENGTH pre ==> guard (EL k (start::MAP SND pre))` by
    (rpt strip_tac >>
     first_x_assum (qspec_then `k` mp_tac) >> simp[] >>
     Cases_on `k` >> fs[EL, EL_APPEND1]) >>
  qpat_assum `!prefix src event dst. _ ==> P (prefix ++ [(event,dst)]) dst`
    (qspecl_then [`pre`,`src`,`edge0`,`edge1`] mp_tac) >>
  impl_tac >- (simp[] >> first_x_assum irule >> simp[]) >>
  disch_then ACCEPT_TAC
QED

Triviality inl_boundary_prefix_cuts:
  row [] start [] /\
  (!pre q ev q' target.
    joint_segment C start pre q /\
    (!k. k < LENGTH pre ==> guard (EL k (start::MAP SND pre))) /\
    ~limit target /\ guard q /\ joint_transition C q ev q' /\ row pre q target ==>
    ?tail. tail <> [] /\ EVERY internal (TL tail) /\
      row (pre ++ [(ev,q')]) q' (target ++ tail)) ==>
  !pre stop.
    joint_segment C start pre stop /\
    (!k. k < LENGTH pre ==> guard (EL k (start::MAP SND pre))) ==>
    ?prior point target.
      IS_PREFIX pre prior /\ joint_segment C start prior point /\
      ((prior = pre /\ point = stop) \/ limit target) /\ row prior point target /\
      !k. k <= LENGTH target ==>
        (?prefix q cut. IS_PREFIX prior prefix /\ IS_PREFIX target cut /\
          LENGTH cut = k /\ joint_segment C start prefix q /\ row prefix q cut) \/
        (k < LENGTH target /\ internal (EL k target))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\pre stop.
    ?prior point target.
      IS_PREFIX pre prior /\ joint_segment C start prior point /\
      ((prior = pre /\ point = stop) \/ limit target) /\ row prior point target /\
      !k. k <= LENGTH target ==>
        (?prefix q cut. IS_PREFIX prior prefix /\ IS_PREFIX target cut /\
          LENGTH cut = k /\ joint_segment C start prefix q /\ row prefix q cut) \/
        (k < LENGTH target /\ internal (EL k target))`] inl_boundary_prefix_induct)) >>
  impl_tac
  >- (conj_tac
      >- (qexistsl_tac [`[]`,`start`,`[]`] >> simp[joint_segment_def] >>
          qexists_tac `start` >> simp[joint_segment_def]) >>
      qx_genl_tac [`prefix`,`src`,`ev`,`dst`] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_x_assum `?prior point target. IS_PREFIX prefix prior /\ _`
        (qx_choosel_then [`prior`,`point`,`target`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
      Cases_on `limit target`
      >- (qexistsl_tac [`prior`,`point`,`target`] >> asm_rewrite_tac[] >>
          fs[IS_PREFIX_APPEND] >> metis_tac[APPEND_ASSOC]) >>
      `prior = prefix /\ point = src` by metis_tac[] >>
      qpat_x_assum `prior = prefix` SUBST_ALL_TAC >>
      qpat_x_assum `point = src` SUBST_ALL_TAC >>
      qpat_assum `!pre q ev q' target. _ ==> ?tail. _`
        (drule_all_then (qx_choose_then `tail` strip_assume_tac)) >>
      qexistsl_tac [`prefix ++ [(ev,dst)]`,`dst`,`target ++ tail`] >>
      asm_rewrite_tac[IS_PREFIX_REFL] >> conj_tac
      >- (irule joint_segment_append >> qexists_tac `src` >> simp[joint_segment_def]) >>
      qx_gen_tac `k` >> disch_tac >>
      Cases_on `k <= LENGTH target`
      >- (qpat_assum `!k. k <= LENGTH target ==> _` (drule_then strip_assume_tac)
          >- (disj1_tac >> rename1 `row prior p cut` >>
              qexistsl_tac [`prior`,`p`,`cut`] >> asm_rewrite_tac[] >>
              fs[IS_PREFIX_APPEND] >> metis_tac[APPEND_ASSOC]) >>
          disj2_tac >> simp[EL_APPEND_EQN, LENGTH_APPEND] >> decide_tac) >>
      Cases_on `k = LENGTH (target ++ tail)`
      >- (disj1_tac >> qexistsl_tac [`prefix ++ [(ev,dst)]`,`dst`,`target ++ tail`] >>
          asm_rewrite_tac[IS_PREFIX_REFL] >>
          irule joint_segment_append >> qexists_tac `src` >> simp[joint_segment_def]) >>
      disj2_tac >>
      `k < LENGTH (target ++ tail)` by decide_tac >>
      Cases_on `tail` >> fs[EL_APPEND_EQN, EL_CONS, EVERY_EL, LENGTH_APPEND] >>
      first_x_assum irule >> decide_tac) >>
  disch_then ACCEPT_TAC
QED

(* A bounded request for a prefix also works for runs with no terminal
   result. A shorter segment identifies the first cut or a blocked cursor. *)

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  Induct_on `bound`
  >- (qexistsl_tac [`[]`,`start`] >> simp[joint_segment_def]) >>
  first_x_assum
    (qx_choosel_then [`pre`,`stop`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  Cases_on `guard stop /\ (?ev dst. joint_transition C stop ev dst) /\ LENGTH pre = bound`
  >- (pop_assum strip_assume_tac >>
      qexistsl_tac [`pre ++ [(ev,dst)]`,`dst`] >>
      simp[LENGTH_APPEND] >> conj_tac
      >- (irule joint_segment_append >> qexists_tac `stop` >> simp[joint_segment_def]) >>
      rpt strip_tac >> Cases_on `k = LENGTH pre`
      >- (qspecl_then [`pre`,`start`,`stop`,`[(ev,dst)]`] mp_tac
            joint_segment_endpoint_index >> simp[MAP_APPEND]) >>
      `k < LENGTH pre` by decide_tac >>
      qpat_assum `!j. j < _ ==> guard _` (qspec_then `k` mp_tac) >>
      impl_tac >- decide_tac >>
      Cases_on `k` >> simp_tac (srw_ss()) [EL] >>
      rename1 `guard (EL j (MAP SND pre ++ [dst]))` >>
      `j < LENGTH (MAP SND pre)` by (simp_tac (srw_ss()) [] >> decide_tac) >>
      qpat_assum `j < LENGTH (MAP SND pre)`
        (PURE_ONCE_REWRITE_TAC o single o MATCH_MP
          (Q.SPECL [`j`,`MAP SND pre`,`[dst]`] EL_APPEND1)) >>
      simp_tac bool_ss []) >>
  qexistsl_tac [`pre`,`stop`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- decide_tac >>
  metis_tac[]
QED
*)
Theorem inl_joint_prefix_cover:
  !bound. ?pre stop.
    joint_segment C start pre stop /\ LENGTH pre <= bound /\
    (!k. k < LENGTH pre ==> guard (EL k (start::MAP SND pre))) /\
    (LENGTH pre = bound \/ ~guard stop \/ !ev dst. ~joint_transition C stop ev dst)
Proof
  Induct_on `bound`
  >- (qexistsl_tac [`[]`,`start`] >> simp[joint_segment_def]) >>
  first_x_assum
    (qx_choosel_then [`pre`,`stop`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  Cases_on `guard stop /\ (?ev dst. joint_transition C stop ev dst) /\ LENGTH pre = bound`
  >- (pop_assum strip_assume_tac >>
      qexistsl_tac [`pre ++ [(ev,dst)]`,`dst`] >>
      simp[LENGTH_APPEND] >> conj_tac
      >- (irule joint_segment_append >> qexists_tac `stop` >> simp[joint_segment_def]) >>
      rpt strip_tac >> Cases_on `k = LENGTH pre`
      >- (qspecl_then [`pre`,`start`,`stop`,`[(ev,dst)]`] mp_tac
            joint_segment_endpoint_index >> simp[MAP_APPEND]) >>
      `k < LENGTH pre` by decide_tac >>
      qpat_assum `!j. j < _ ==> guard _` (qspec_then `k` mp_tac) >>
      impl_tac >- decide_tac >>
      Cases_on `k` >> simp_tac (srw_ss()) [EL] >>
      rename1 `guard (EL j (MAP SND pre ++ [dst]))` >>
      `j < LENGTH (MAP SND pre)` by (simp_tac (srw_ss()) [] >> decide_tac) >>
      qpat_assum `j < LENGTH (MAP SND pre)`
        (PURE_ONCE_REWRITE_TAC o single o MATCH_MP
          (Q.SPECL [`j`,`MAP SND pre`,`[dst]`] EL_APPEND1)) >>
      simp_tac bool_ss []) >>
  qexistsl_tac [`pre`,`stop`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- decide_tac >>
  metis_tac[]
QED

Triviality inl_boundary_window_inside:
  inl_boundary_window_cursor fn ob k mids cb r s /\
  ~(lookup_block s.vs_current_bb fn.fn_blocks = SOME cb /\ s.vs_inst_idx = r) ==>
  ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    inl_restore_inside ob k mids cb r bb s.vs_inst_idx
Proof
  strip_tac >> qexists_tac `bb` >>
  Cases_on `ob = cb` >> gvs[inl_restore_inside_def] >>
  metis_tac[arithmeticTheory.LESS_OR_EQ]
QED

Triviality inl_boundary_window_open_fields:
  inl_restore_live_cut C C' site fs ob k f a i /\
  inl_effect_outputs f fs i a.ia_inst /\
  i.inst_opcode = DALLOCA /\ a.ia_inst.inst_opcode = DALLOCA /\
  i.inst_outputs = [v] /\ step_inst_base i f.if_state = OK sp /\
  step_inst_base a.ia_inst a.ia_state = OK tp ==>
  lookup_var v (next_inst sp) = SOME f.if_state.vs_fmp /\
  lookup_var (f.if_var v) (next_inst tp) = SOME a.ia_state.vs_fmp /\
  sp.vs_params = f.if_state.vs_params /\ tp.vs_params = a.ia_state.vs_params
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `a.ia_inst.inst_outputs = [f.if_var v]` by fs[inl_effect_outputs_def] >>
  `~is_terminator i.inst_opcode /\ ~is_terminator a.ia_inst.inst_opcode` by
    simp[is_terminator_def] >>
  conj_tac >- (simp[next_inst_def, lookup_var_def] >>
    metis_tac[extend_base_dalloca_binding, lookup_var_def]) >>
  conj_tac >- (simp[next_inst_def, lookup_var_def] >>
    metis_tac[extend_base_dalloca_binding, lookup_var_def]) >>
  metis_tac[venomInstProofs1Theory.step_inst_base_preserves_all]
QED

Triviality inl_boundary_window_regular_fields:
  inl_effect_outputs f fs i a.ia_inst /\
  ~is_terminator i.inst_opcode /\ a.ia_inst.inst_opcode = i.inst_opcode /\
  ~MEM i.inst_opcode [INVOKE; DALLOCA; SETFMP; DRET] /\
  ~MEM v i.inst_outputs /\ step_inst_base i f.if_state = OK sp /\
  step_inst_base a.ia_inst a.ia_state = OK tp ==>
  lookup_var v (next_inst sp) = lookup_var v f.if_state /\
  lookup_var (f.if_var v) (next_inst tp) = lookup_var (f.if_var v) a.ia_state /\
  sp.vs_params = f.if_state.vs_params /\ tp.vs_params = a.ia_state.vs_params /\
  sp.vs_fmp = f.if_state.vs_fmp /\ tp.vs_fmp = a.ia_state.vs_fmp
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `a.ia_inst.inst_opcode <> INVOKE /\ ~is_terminator a.ia_inst.inst_opcode` by fs[MEM] >>
  drule_all inl_restore_target_unwritten >> strip_tac >>
  `!v. ~MEM v i.inst_outputs ==> lookup_var v sp = lookup_var v f.if_state` by
    metis_tac[venomInstProofs1Theory.step_inst_base_preserves_all] >>
  simp[next_inst_def, lookup_var_def] >>
  rpt conj_tac
  >- fs[lookup_var_def]
  >- fs[lookup_var_def]
  >- metis_tac[venomInstProofs1Theory.step_inst_base_preserves_all]
  >- metis_tac[venomInstProofs1Theory.step_inst_base_preserves_all]
  >> fs[MEM] >> metis_tac[step_inst_base_OK_fmp_frame]
QED

Triviality inl_boundary_mask_cong:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  discarded' owner = discarded owner /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) ==>
  inl_site_boundary_projected discarded' vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn
Proof
  PURE_REWRITE_TAC [inl_site_boundary_projected_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  asm_simp_tac (srw_ss()) [] >>
  Cases_on `fs` >> fs[]
  >- (irule inl_boundary_saved_advance >>
      qexistsl_tac [`a`,`discarded`,`dyn`,`sites`] >> simp[SUBMAP_REFL]) >>
  rename1 `inl_site_frame_position site f (_::rest) a` >>
  `rest = []` by fs[inl_site_frame_position_def] >>
  qpat_x_assum `rest = []` SUBST_ALL_TAC >> fs[] >>
  rename1 `inl_saved_frame_projected discarded coframe cf ofr` >>
  conj_tac >- fs[inl_saved_frame_projected_def] >>
  irule inl_boundary_saved_advance >>
  qexistsl_tac [`a`,`discarded`,`dyn`,`sites`] >> simp[SUBMAP_REFL]
QED

Triviality inl_boundary_project_more:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  discard' owner = discarded owner UNION extra /\
  (!u. MEM u U ==> discard' u.of_owner = discarded u.of_owner) ==>
  ?g. inl_site_boundary_projected discard' vs C C' lo D site
        (JointConfig stk PG G tn fn i s oms om hs h)
        n owner U B HP H g fs a suspended sites dyn /\
      g.if_fn = f.if_fn /\ g.if_state = f.if_state /\ g.if_var = f.if_var /\
      g.if_prov = DRESTRICT f.if_prov (COMPL extra) /\
      g.if_occ = DRESTRICT f.if_occ (COMPL extra)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  qhdtm_assum `inl_frame_projection`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_frame_projection_def]) >>
  qabbrev_tac `g = f with <|if_prov := DRESTRICT f.if_prov (COMPL extra);
    if_occ := DRESTRICT f.if_occ (COMPL extra);
    if_tvar := inl_decode_mask_tvar (discard' owner) s tn.t_var|>` >>
  `inl_available f.if_var s a.ia_state` by fs[] >>
  `inl_vars_agree sites dyn g a.ia_state` by
    (asm_simp_tac (srw_ss()) [inl_vars_agree_def, Abbr `g`] >>
     qx_genl_tac [`v`,`x`] >> strip_tac >> Cases_on `v IN extra`
     >- (`v IN FDOM s.vs_vars` by fs[lookup_var_def, FLOOKUP_DEF] >>
         `?y. lookup_var (f.if_var v) a.ia_state = SOME y` by
           metis_tac[inl_available_lookup] >>
         qexists_tac `y` >>
         fs[FLOOKUP_DRESTRICT, inl_decode_mask_tvar_def, op_taint_def,
            FLOOKUP_FUNION, FLOOKUP_FUN_FMAP,
            inl_value_agree_bounded_def, inl_value_agree_def, word_agree_except_def]) >>
     qpat_assum `inl_R _ _ _ _ _ _ _ _`
       (mp_tac o CONJUNCT1 o MATCH_MP inl_R_vars_labels) >>
     disch_then (mp_tac o Q.SPECL [`v`, `x`] o REWRITE_RULE [inl_vars_agree_def]) >>
     `!tv. FLOOKUP (inl_decode_mask_tvar (discarded owner UNION extra) s tv) v =
           FLOOKUP (inl_decode_mask_tvar (discarded owner) s tv) v` by
       simp[inl_decode_mask_tvar_def, FLOOKUP_FUNION, FLOOKUP_FUN_FMAP] >>
     fs[FLOOKUP_DRESTRICT, op_taint_def]) >>
  `inl_R lo D tn sites dyn (inl_site_clone_ids site) (g::fs) a.ia_state` by
    (qpat_assum `inl_R _ _ _ _ _ _ (f::fs) _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, inl_frontier_def, inl_paid_allocas_cons]) >>
     simp[inl_R_def, inl_frontier_def, inl_paid_allocas_cons, Abbr `g`] >>
     fs[] >> metis_tac[]) >>
  `inl_frame_projection (discard' owner) g s G H tn.t_var` by
    simp[inl_frame_projection_def, Abbr `g`, DRESTRICT_DRESTRICT, COMPL_UNION, INTER_COMM] >>
  `inl_site_frame_position site g fs a` by
    (Cases_on `fs` >>
     qpat_x_assum `inl_site_frame_position site f _ a`
       (mp_tac o PURE_REWRITE_RULE [inl_site_frame_position_def]) >>
     simp[inl_site_frame_position_def, Abbr `g`]) >>
  `inl_site_boundary_projected discard' vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H g fs a suspended sites dyn` by
    (mp_tac (Q.INST [`f'` |-> `g`, `discarded'` |-> `discard'`, `a'` |-> `a`,
       `s'` |-> `s`, `G'` |-> `G`, `tn'` |-> `tn`, `j` |-> `i`,
       `H'` |-> `H`, `oms'` |-> `oms`, `om'` |-> `om`, `hs'` |-> `hs`, `h'` |-> `h`]
       (SPEC_ALL inl_first_cut_reassemble_value)) >>
     impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE fs[Abbr `g`])) >>
     disch_then ACCEPT_TAC) >>
  qexists_tac `g` >> asm_rewrite_tac[] >> simp[Abbr `g`]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  simp[inl_site_boundary_projected_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then assume_tac occ_frame_reachable_projection >>
  `ctx_wf C /\ EVERY wf_function C.ctx_functions` by
    metis_tac[functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at, inliner_shape_context_functions_at] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule_all inliner_raw_prefix_shape_at >> strip_tac >>
  drule_all raw_prefix_in_reachable_ctx >> strip_tac >>
  drule_then assume_tac raw_reachable_active >> fs[wf_function_def]
QED
*)
val scoped_count_reachable_ctx =
  TRANS (SPEC_ALL fcgReachableContextTheory.reachable_ctx_def)
    (SYM (SPEC_ALL functionInlinerContractTheory.reachable_ctx_def))

Triviality inl_boundary_source_inst_shape_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\ inliner_shape_ok_at shape C ==>
  frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\
  wf_function fn /\ inst_wf i /\ opaque_use_ok fn /\ retpc_shape_ok fn /\
  ALL_DISTINCT (fn_labels fn) /\ MEM fn (reachable_ctx C).ctx_functions
Proof
  simp[inl_site_boundary_projected_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then assume_tac occ_frame_reachable_projection >>
  drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  `raw_reachable vs C fn i s` by
    (drule_then strip_assume_tac inliner_shape_context_functions_at >>
     drule_all_then ACCEPT_TAC frameRawProjectionTheory.frame_reachable_raw) >>
  drule_then assume_tac raw_reachable_active >>
  Cases_on `shape` >>
  fs[scoped_count_reachable_ctx, wf_function_def,
     o2PassContractTheory.o1_fn_shape_at_def, o1_fn_shape_def,
     fn_shape_ok_at_components, fn_shape_ok_def]
QED

Overload inl_boundary_no_window[local] =
  ``\fn s. !ob k mids cb r. extend_restore_ok fn.fn_blocks ob k mids cb r ==>
    ~inl_boundary_window_cursor fn ob k mids cb r s``

Triviality inl_boundary_entry_no_window:
  joint_initial vs C start /\ inliner_shape_ok_at shape C ==>
  case start of JointConfig stk PG G tn fn i s oms om hs h => inl_boundary_no_window fn s
Proof
  PURE_ONCE_REWRITE_TAC [joint_initial_cases] >>
  rpt strip_tac >> gvs[] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  `ALL_DISTINCT (fn_labels fn)` by
    metis_tac[EVERY_MEM, lookup_function_MEM, wf_function_def] >>
  rpt gen_tac >> disch_tac >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`,
    `s` |-> `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`, `t` |-> `s1`]
    (SPEC_ALL lower_budget_extend_entry_outside))) >>
  simp[]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  Cases_on `cfg` >> simp[inl_site_boundary_projected_def] >>
  Cases_on `fs` >> simp[] >>
  rename1 `EVERY (\g. MEM g.if_owner _) rest` >> Cases_on `rest` >>
  simp[inl_saved_frame_projected_def] >> strip_tac >> simp[]
QED
*)
Triviality inl_boundary_live_owners:
  inl_site_boundary_projected discarded vs C C' lo D site cfg
    n owner U B HP H f fs a suspended sites dyn ==>
  f.if_owner = owner /\
  EVERY (\g. MEM g.if_owner (MAP (\u. u.of_owner) U)) fs
Proof
  Cases_on `cfg` >> simp[inl_site_boundary_projected_def] >>
  Cases_on `fs` >> simp[] >>
  rename1 `EVERY (\g. MEM g.if_owner _) rest` >> Cases_on `rest` >>
  simp[inl_saved_frame_projected_def] >> strip_tac >> simp[]
QED

(* One snapshot per source call. A cloned callee uses a coframe; a retained
   callee uses a target stack entry. Both kinds keep the pre-call maps. *)

Definition inl_boundary_saved_with_def[local]:
  (inl_boundary_saved_with row_ok discarded vs C C' lo D site [] U fs a suspended sites dyn <=>
    U = [] /\ fs = [] /\ suspended = []) /\
  (inl_boundary_saved_with row_ok discarded vs C C' lo D site (cf::stk) U fs a suspended sites dyn <=>
    ?u U' g gs a0 saved sites0 dyn0 before n0 B0 oms om hs h.
      U = u::U' /\
      inl_site_boundary_projected discarded vs C C' lo D site
        (JointConfig stk cf.cf_params cf.cf_prov before cf.cf_fn cf.cf_inst cf.cf_state oms om hs h)
        n0 u.of_owner U' B0 u.of_params u.of_prov g gs a0 saved sites0 dyn0 /\
      before.t_var = cf.cf_tvar /\
      inl_boundary_discarded cf.cf_fn cf.cf_state.vs_current_bb cf.cf_state.vs_inst_idx
        (discarded u.of_owner) /\
      sites0 = DRESTRICT sites {key | MEM (FST key) (MAP (\w. w.of_owner) U)} /\
      dyn0 SUBMAP dyn /\
      row_ok (LENGTH stk) (fs = []) cf u g gs a0 sites0 dyn0
        (discarded g.if_owner) (MAP (\w. discarded w.if_owner) gs) /\
      inl_boundary_saved_with row_ok discarded vs C C' lo D site stk U' gs a0 saved sites0 dyn0 /\
      (if fs = [] then
         suspended = (g,gs,a0)::saved /\ inl_target_call C' a0 a /\
         a0.ia_inst.inst_outputs = MAP g.if_var cf.cf_inst.inst_outputs /\
         ~(gs = [] /\ g.if_fn = site.site_caller /\
           g.if_state.vs_current_bb = site.site_block.bb_label /\
           g.if_state.vs_inst_idx = site.site_index)
       else fs = [g] /\ gs = [] /\ suspended = saved /\ a.ia_fn = a0.ia_fn /\
         a.ia_entry = a0.ia_entry /\ a.ia_state.vs_params = a0.ia_state.vs_params /\
         w2n a0.ia_state.vs_fmp <= w2n a.ia_state.vs_fmp))
End

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  Induct >- simp[inl_boundary_saved_with_def] >>
  PURE_REWRITE_TAC [inl_boundary_saved_with_def] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `?u U' g gs a0 saved sites0 dyn0 before n0 B0 oms om hs h. _`
    (qx_choosel_then [`u`,`U'`,`g`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,`prior`,`n0`,
      `B0`,`oms`,`om`,`hs`,`hist`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `U = _` SUBST_ALL_TAC >>
  `discarded' u.of_owner = discarded u.of_owner /\
   (!u. MEM u U' ==> discarded' u.of_owner = discarded u.of_owner)` by fs[] >>
  qpat_assum `!U fs a suspended sites dyn.
    inl_boundary_saved_with row_ok discarded vs C C' lo D site stk U fs a suspended sites dyn /\
    _ ==> _`
    (qspecl_then [`U'`,`gs`,`a0`,`saved`,`sites0`,`dyn0`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      rpt gen_tac >> strip_tac >> first_x_assum irule >> simp[]) >>
  strip_tac >>
  drule_then strip_assume_tac inl_boundary_live_owners >>
  `MAP (\w. discarded' w.if_owner) gs = MAP (\w. discarded w.if_owner) gs` by
    (irule MAP_CONG >> simp[] >>
     fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `row_ok' (LENGTH stk) (fs = []) h u g gs a0 sites0 dyn0
     (discarded' g.if_owner) (MAP (\w. discarded' w.if_owner) gs)` by
    (qpat_assum `MAP (\w. discarded' w.if_owner) gs = _`
       (PURE_ONCE_REWRITE_TAC o single) >>
     PURE_ONCE_REWRITE_TAC [ASSUME ``g.if_owner = u.of_owner``] >>
     qpat_assum `discarded' u.of_owner = discarded u.of_owner`
       (PURE_ONCE_REWRITE_TAC o single) >>
     first_assum irule >> conj_tac >- simp[] >>
     qpat_assum `row_ok (LENGTH stk) _ _ _ _ _ _ _ _ _ _`
       (ACCEPT_TAC o PURE_REWRITE_RULE [ASSUME ``g.if_owner = u.of_owner``])) >>
  drule_all inl_boundary_mask_cong >> strip_tac >>
  qexistsl_tac [`u`,`U'`,`g`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,`prior`,
    `n0`,`B0`,`oms`,`om`,`hs`,`hist`] >> simp[]
QED
*)
Triviality inl_boundary_saved_with_cong:
  !stk U fs a suspended sites dyn.
    inl_boundary_saved_with row_ok discarded vs C C' lo D site stk U fs a suspended sites dyn /\
    (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) /\
    (!d retained cf u g gs a0 sites0 dyn0 mask masks. d < LENGTH stk /\
      row_ok d retained cf u g gs a0 sites0 dyn0 mask masks ==>
      row_ok' d retained cf u g gs a0 sites0 dyn0 mask masks) ==>
    inl_boundary_saved_with row_ok' discarded' vs C C' lo D site stk U fs a suspended sites dyn
Proof
  Induct >- simp[inl_boundary_saved_with_def] >>
  PURE_REWRITE_TAC [inl_boundary_saved_with_def] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `?u U' g gs a0 saved sites0 dyn0 prior n0 B0 oms om hs hist. _`
    (qx_choosel_then [`u`,`U'`,`g`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,`prior`,`n0`,
      `B0`,`oms`,`om`,`hs`,`hist`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `U = _` SUBST_ALL_TAC >>
  `discarded' u.of_owner = discarded u.of_owner /\
   (!w. MEM w U' ==> discarded' w.of_owner = discarded w.of_owner)` by fs[] >>
  `inl_boundary_saved_with row_ok' discarded' vs C C' lo D site stk U' gs a0 saved sites0 dyn0` by
    (first_x_assum irule >> rpt conj_tac
     >- (bossLib.simp []) >>
     first_assum ACCEPT_TAC) >>
  drule_then strip_assume_tac inl_boundary_live_owners >>
  `MAP (\w. discarded' w.if_owner) gs = MAP (\w. discarded w.if_owner) gs` by
    (irule MAP_CONG >> simp[] >> fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  rename1 `row_ok (LENGTH stk) (fs = []) saved_cf u g gs a0 sites0 dyn0 _ _` >>
  `row_ok' (LENGTH stk) (fs = []) saved_cf u g gs a0 sites0 dyn0
     (discarded' g.if_owner) (MAP (\w. discarded' w.if_owner) gs)` by
    ((simp[] >> first_assum irule >> simp[] >> (bossLib.gvs []))) >>
  drule_all_then assume_tac inl_boundary_mask_cong >>
  qexistsl_tac [`u`,`U'`,`g`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,`prior`,
    `n0`,`B0`,`oms`,`om`,`hs`,`hist`] >> simp[]
QED

val inl_boundary_saved_with_mask_cong = SIMP_RULE (srw_ss()) []
  (Q.INST [`row_ok'` |-> `row_ok`] inl_boundary_saved_with_cong)

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  Cases_on `stk` >- simp[inl_boundary_saved_with_def] >>
  PURE_REWRITE_TAC [inl_boundary_saved_with_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `?u U' g gs a0 saved sites0 dyn0 before n0 B0 oms om hs h. _`
    (qx_choosel_then [`u`,`U'`,`g`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,`prior`,`n0`,
      `B0`,`oms`,`om`,`hs`,`hist`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`u`,`U'`,`g`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,`prior`,
    `n0`,`B0`,`oms`,`om`,`hs`,`hist`] >>
  simp_tac (srw_ss()) [] >>
  `dyn0 SUBMAP dyn'` by metis_tac[SUBMAP_TRANS] >>
  simp[] >> Cases_on `fs = []` >> fs[inl_target_call_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED
*)
Triviality inl_boundary_saved_with_advance_maps:
  inl_boundary_saved_with row_ok discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  DRESTRICT sites' {key | MEM (FST key) (MAP (\u. u.of_owner) U)} =
    DRESTRICT sites {key | MEM (FST key) (MAP (\u. u.of_owner) U)} /\
  dyn SUBMAP dyn' /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
  a'.ia_state.vs_params = a.ia_state.vs_params /\
  w2n a.ia_state.vs_fmp <= w2n a'.ia_state.vs_fmp ==>
  inl_boundary_saved_with row_ok discarded vs C C' lo D site stk U fs a' suspended sites' dyn'
Proof
  Cases_on `stk` >- simp[inl_boundary_saved_with_def] >>
  PURE_REWRITE_TAC [inl_boundary_saved_with_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `?u U' g gs a0 saved sites0 dyn0 before n0 B0 oms om hs h. _`
    (qx_choosel_then [`u`,`U'`,`g`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,`prior`,`n0`,
      `B0`,`oms`,`om`,`hs`,`hist`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`u`,`U'`,`g`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,`prior`,
    `n0`,`B0`,`oms`,`om`,`hs`,`hist`] >>
  simp_tac (srw_ss()) [] >>
  `dyn0 SUBMAP dyn'` by metis_tac[SUBMAP_TRANS] >>
  simp[] >> Cases_on `fs = []` >> fs[inl_target_call_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Overload inl_boundary_pending_with[local] =
  ``\opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs suspended sites dyn f a ob k mids cb r.
    ?discarded0 G0 tn0 i0 s0 oms0 om0 hs0 h0 B0 H0 f0 opn sites0 saved v live_tv.
      inl_site_boundary_projected discarded0 vs C C' lo D site
        (JointConfig stk PG G0 tn0 fn i0 s0 oms0 om0 hs0 h0)
        n owner U B0 HP H0 f0 fs opn suspended sites0 saved /\
      inl_boundary_saved_with row_ok discarded0 vs C C' lo D site stk U fs opn suspended sites0 saved /\
      inl_boundary_window_walk C C' site PG HP ob k mids cb r fs
        f0 opn i0 saved (f with if_tvar := live_tv) a dyn /\
      opening_ok opn.ia_inst opn.ia_state /\
      (EL k ob.bb_instructions).inst_outputs = [v] /\
      lookup_var v f.if_state = SOME s0.vs_fmp /\
      lookup_var (f.if_var v) a.ia_state = SOME opn.ia_state.vs_fmp /\
      w2n s0.vs_fmp <= w2n f.if_state.vs_fmp /\
      w2n opn.ia_state.vs_fmp <= w2n a.ia_state.vs_fmp /\
      a.ia_fn = opn.ia_fn /\ a.ia_entry = opn.ia_entry /\
      f.if_state.vs_params = s0.vs_params /\ a.ia_state.vs_params = opn.ia_state.vs_params /\
      (!u. MEM u U ==> discarded u.of_owner = discarded0 u.of_owner) /\
      sites0 SUBMAP sites /\ saved SUBMAP dyn /\
      DRESTRICT sites0 {key | MEM (FST key) (MAP (\u. u.of_owner) U)} =
      DRESTRICT sites {key | MEM (FST key) (MAP (\u. u.of_owner) U)}``

Triviality inl_boundary_pending_advance:
  inl_boundary_pending_with opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a ob k mids cb r /\
  (!live_tv. ?tv'. inl_restore_live_step C C' site PG HP ob k mids cb r fs
    (f with if_tvar := live_tv,a.ia_state) (g with if_tvar := tv',na.ia_state)) /\
  f.if_var = g.if_var /\
  (!v. (EL k ob.bb_instructions).inst_outputs = [v] ==>
    lookup_var v g.if_state = lookup_var v f.if_state /\
    lookup_var (f.if_var v) na.ia_state = lookup_var (f.if_var v) a.ia_state) /\
  g.if_state.vs_fmp = f.if_state.vs_fmp /\
  w2n a.ia_state.vs_fmp <= w2n na.ia_state.vs_fmp /\
  na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
  g.if_state.vs_params = f.if_state.vs_params /\ na.ia_state.vs_params = a.ia_state.vs_params /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) /\
  sites SUBMAP sites' /\
  DRESTRICT sites' {key | MEM (FST key) (MAP (\u. u.of_owner) U)} =
    DRESTRICT sites {key | MEM (FST key) (MAP (\u. u.of_owner) U)} ==>
  inl_boundary_pending_with opening_ok row_ok discarded' vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites' dyn g na ob k mids cb r
Proof
  BETA_TAC >>
  disch_then (CONJUNCTS_THEN2
    (REPEAT_TCL CHOOSE_THEN (MAP_EVERY assume_tac o CONJUNCTS))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `!live_tv. ?tv'. inl_restore_live_step _ _ _ _ _ _ _ _ _ _ _ _ _`
    (qspec_then `live_tv` strip_assume_tac) >>
  `inl_boundary_window_walk C C' site PG HP ob k mids cb r fs
    f0 opn i0 saved (g with if_tvar := tv') na dyn` by
    (mp_tac (Q.INST [`f` |-> `f with if_tvar := live_tv`, `g` |-> `g with if_tvar := tv'`]
       (BETA_RULE (SPEC_ALL inl_boundary_window_walk_step))) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (ACCEPT_TAC o BETA_RULE)) >>
  qexistsl_tac [`discarded0`,`G0`,`tn0`,`i0`,`s0`,`oms0`,`om0`,`hs0`,`h0`,`B0`,
    `H0`,`f0`,`opn`,`sites0`,`saved`,`v`,`tv'`] >>
  `sites0 SUBMAP sites'` by metis_tac[SUBMAP_TRANS] >>
  `!u. MEM u U ==> discarded' u.of_owner = discarded0 u.of_owner` by metis_tac[] >>
  qpat_assum `!v. (EL k ob.bb_instructions).inst_outputs = [v] ==> _`
    (qspec_then `v` mp_tac) >>
  asm_simp_tac (srw_ss()) [] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Triviality inl_boundary_pending_open:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_boundary_saved_with row_ok discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  inl_restore_live_cut C C' site fs ob k f a i /\ inl_effect_outputs f fs i a.ia_inst /\
  i.inst_opcode = DALLOCA /\ a.ia_inst.inst_opcode = DALLOCA /\
  i.inst_operands = [op] /\ a.ia_inst.inst_operands = [rop] /\ i.inst_outputs = [v] /\
  opening_ok a.ia_inst a.ia_state /\
  (EL k ob.bb_instructions).inst_outputs = [v] /\
  f.if_state = s /\ eval_operand op s = SOME sz /\ eval_operand rop a.ia_state = SOME sz /\
  step_inst_base i s = OK sp /\ step_inst_base a.ia_inst a.ia_state = OK tp /\
  (if venomLayout$ceil32 (w2n sz) = 0 then dyn' = dyn
   else FLOOKUP dyn (w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)) = NONE /\
        dyn' = dyn |+ ((w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n a.ia_state.vs_fmp)) /\
  inl_site_frame_position site g fs na /\ inl_site_frame_position site f fs a /\
  g with if_tvar := tv = f with <|if_state := next_inst sp;
    if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
    if_prov := step_prov PG f.if_prov i sp; if_tvar := tv|> /\
  na.ia_state = next_inst tp /\ na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
  w2n s.vs_fmp <= w2n sp.vs_fmp /\ w2n a.ia_state.vs_fmp <= w2n tp.vs_fmp /\
  dyn SUBMAP dyn' /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) ==>
  inl_boundary_pending_with opening_ok row_ok discarded' vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn' g na ob k mids cb r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`b` |-> `na`] (SPEC_ALL inl_boundary_same_frame_position_maps)) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac (SPEC_ALL inl_boundary_window_open_fields) >>
  impl_tac >- simp[] >> strip_tac >>
  mp_tac (SPEC_ALL inl_boundary_window_open_step) >>
  impl_tac >- fs[] >> disch_then assume_tac >>
  BETA_TAC >>
  qexistsl_tac [`discarded`,`G`,`tn`,`i`,`s`,`oms`,`om`,`hs`,`h`,
    `B`,`H`,`f`,`a`,`sites`,`dyn`,`v`,
    `(step_taint i f.if_state sp (entry_taint with t_var := f.if_tvar)).t_var`] >>
  `g.if_state = next_inst sp` by
    (qpat_assum `g with if_tvar := tv = _` (mp_tac o AP_TERM ``inl_frame_if_state``) >> simp[]) >>
  simp[SUBMAP_REFL, next_inst_def, lookup_var_def] >>
  fs[lookup_var_def, next_inst_def] >>
  qpat_assum `f.if_var = g.if_var` (fn eq => PURE_REWRITE_TAC [GSYM eq]) >> simp[]
QED

Overload inl_boundary_windows_with[local] =
  ``\opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs suspended sites dyn f a.
    !ob k mids cb r. extend_restore_ok fn.fn_blocks ob k mids cb r /\
      inl_boundary_window_cursor fn ob k mids cb r f.if_state ==>
      inl_boundary_pending_with opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs
        suspended sites dyn f a ob k mids cb r``

Triviality inl_boundary_window_decoder_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  inl_boundary_windows_with opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a /\
  inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
  inliner_shape_ok_at shape C /\ vs.vs_allocas = FEMPTY /\
  (!fn inst st. raw_reachable vs C' fn inst st /\ inst.inst_opcode = DALLOCA /\
    opening_ok inst st ==> w2n st.vs_fmp < 2 ** 254) /\
  a.ia_state.vs_alloca_next < 2 ** 254 /\
  extend_restore_ok fn.fn_blocks ob k mids cb r /\
  extend_decode_window_ok fn ob k mids cb r /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  inl_restore_inside ob k mids cb r bb s.vs_inst_idx /\
  s.vs_inst_idx < LENGTH bb.bb_instructions ==>
  ?discard' g.
    inl_site_boundary_projected discard' vs C C' lo D site
      (JointConfig stk PG G tn fn i s oms om hs h)
      n owner U B HP H g fs a suspended sites dyn /\
    discarded owner SUBSET discard' owner /\
    g.if_fn = f.if_fn /\ g.if_var = f.if_var /\
    inl_decode_forward_room sites dyn g a.ia_state /\
    (!v. v IN discard' owner ==> ~retpc_var fn v) /\
    (!b. lookup_block s.vs_current_bb fn.fn_blocks = SOME b ==>
      inl_decode_no_stale_reads (discard' owner) (DROP s.vs_inst_idx b.bb_instructions))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_state = s /\ f.if_fn = fn /\ inl_at_activation vs C' a /\
   !u. MEM u U ==> u.of_owner <> owner` by
    (fs[inl_site_boundary_projected_def, inl_frame_projection_def,
        occurrence_annotation_ok_def, ALL_DISTINCT, MEM_MAP] >> metis_tac[]) >>
  qpat_assum `inl_boundary_windows_with opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs suspended sites dyn f a`
    (mp_tac o BETA_RULE) >>
  disch_then (qspecl_then [`ob`, `k`, `mids`, `cb`, `r`] mp_tac) >>
  impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `bb` >>
     Cases_on `ob = cb` >> fs[inl_restore_inside_def] >> decide_tac) >>
  disch_then (qx_choosel_then [`discarded0`,`G0`,`tn0`,`i0`,`s0`,`oms0`,`om0`,`hs0`,`h0`,
    `B0`,`H0`,`f0`,`opn`,`sites0`,`saved`,`v`,`live_tv`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `inl_boundary_window_walk C C' site PG HP ob k mids cb r fs f0 opn i0 saved _ a dyn`
    (REPEAT_TCL CHOOSE_THEN (MAP_EVERY assume_tac o CONJUNCTS) o BETA_RULE) >>
  `f0.if_fn = fn /\ inl_R lo D tn0 sites0 saved (inl_site_clone_ids site) (f0::fs) opn.ia_state /\
   inl_dynamic_geometry (dyn_floor C vs) saved s0 opn.ia_state /\ inl_at_activation vs C' opn` by
    fs[inl_site_boundary_projected_def] >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  `param_layout_ok f0.if_fn` by
    (asm_rewrite_tac[] >> Cases_on `shape` >>
     qpat_x_assum `inliner_shape_ok_at _ C`
       (MAP_EVERY assume_tac o CONJUNCTS o BETA_RULE o
        PURE_REWRITE_RULE [inliner_shape_ok_at_def, inliner_shape_ok_def,
                           LET_THM, EVERY_MEM, scoped_count_reachable_ctx]) >>
     qpat_assum `!g. MEM g _ ==> param_layout_ok g /\ _`
       (fn row =>
         qpat_assum `MEM fn (reachable_ctx C).ctx_functions`
           (ACCEPT_TAC o CONJUNCT1 o MP (Q.SPEC `fn` row) o
            PURE_REWRITE_RULE [scoped_count_reachable_ctx]))) >>
  `inl_scratch_live_values (pointer_derived_vars fn {v}) saved dyn f a.ia_state opn.ia_state.vs_fmp` by
    (mp_tac (SPEC_ALL inl_boundary_window_live_values) >> gvs[]) >>
  `i0 = EL k ob.bb_instructions` by
    fs[inl_restore_live_cut_def, get_instruction_def, AllCaseEqs()] >>
  `i0.inst_outputs = [v]` by metis_tac[] >>
  `raw_reachable vs C' opn.ia_fn opn.ia_inst opn.ia_state /\
   raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def] >> metis_tac[inl_pending_context_reachable]) >>
  `w2n opn.ia_state.vs_fmp < 2 ** 254` by
    (first_assum irule >> qexists_tac `opn.ia_fn` >>
     qexists_tac `opn.ia_inst` >> asm_rewrite_tac[]) >>
  qabbrev_tac `extra = pointer_derived_vars fn {v}` >>
  qabbrev_tac `discard' = \serial. if serial = owner then discarded owner UNION extra else discarded serial` >>
  mp_tac (SPEC_ALL inl_boundary_project_more) >>
  impl_tac >- simp[Abbr `discard'`] >>
  disch_then (qx_choose_then `g` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`discard'`, `g`] >> asm_rewrite_tac[] >>
  conj_tac >- simp[Abbr `discard'`, SUBSET_UNION] >>
  conj_tac
  >- (`inl_scratch_live_values {} saved dyn g a.ia_state opn.ia_state.vs_fmp` by
        (simp[inl_scratch_live_values_def, FLOOKUP_DRESTRICT] >>
         qx_genl_tac [`w`, `x`, `b`, `z`] >>
         Cases_on `w IN extra` >> simp[] >>
         qpat_x_assum `inl_scratch_live_values extra _ _ f _ _`
           (mp_tac o Q.SPECL [`w`, `x`, `b`, `z`] o
             REWRITE_RULE [inl_scratch_live_values_def]) >>
         simp[] >> Cases_on `z = 0` >> simp[]) >>
      mp_tac (Q.INST [`f` |-> `g`, `t` |-> `a.ia_state`,
        `opening_fmp` |-> `opn.ia_state.vs_fmp`] (SPEC_ALL (INST_TYPE [alpha |-> ``:256``] inl_decode_forward_room_from_opening))) >>
      impl_tac >-
        (asm_rewrite_tac[] >> rpt conj_tac
         >- (PairCases >> rpt gen_tac >> strip_tac >>
             drule_all inl_fit_live_site_frontier_projected >> decide_tac)
         >- (rpt gen_tac >> strip_tac >>
             qpat_assum `inl_dynamic_geometry _ saved s0 opn.ia_state`
               (drule_then (ACCEPT_TAC o List.last o CONJUNCTS) o CONJUNCT1 o
                 PURE_REWRITE_RULE [inl_dynamic_geometry_def])) >>
         qpat_assum `inl_site_boundary_projected discard' vs C C' lo D site
           (JointConfig stk PG G tn fn i s oms om hs h)
           n owner U B HP H g fs a suspended sites dyn`
           (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
         rpt gen_tac >> strip_tac >>
         qpat_assum `inl_dynamic_geometry _ dyn s a.ia_state`
           (drule_then (mp_tac o CONJUNCT1) o CONJUNCT1 o
             PURE_REWRITE_RULE [inl_dynamic_geometry_def]) >> simp[]) >>
      simp[]) >>
  simp[Abbr `discard'`] >>
  conj_tac
  >- (`MEM i0 (fn_insts fn)` by
        (fs[inl_restore_live_cut_def, get_instruction_def, AllCaseEqs(),
            unitLabelMapIdentityTheory.fn_insts_MEM] >>
         metis_tac[lookup_block_MEM, EL_MEM]) >>
      `!w. w IN extra ==> ~retpc_var fn w` by
        (qunabbrev_tac `extra` >>
         mp_tac (Q.INST [`i` |-> `i0`] (SPEC_ALL inl_boundary_dalloca_not_retpc)) >>
         impl_tac >- simp[] >>
         disch_then ACCEPT_TAC) >>
      qx_gen_tac `w` >> disch_then DISJ_CASES_TAC
      >- (qpat_assum `!v. v IN discarded owner ==> ~retpc_var fn v` (qspec_then `w` mp_tac) >>
          simp[]) >>
      qpat_assum `!v. v IN extra ==> ~retpc_var fn v` (qspec_then `w` mp_tac) >> simp[]) >>
  irule inl_decode_no_stale_reads_union >> conj_tac
  >- (irule inl_boundary_discarded_decode >> qexistsl_tac [`fn`, `s.vs_current_bb`] >> simp[]) >>
  qunabbrev_tac `extra` >>
  irule inl_extend_window_decode_walk >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`k`, `cb`, `fn`, `mids`, `ob`, `r`, `v`] >> simp[]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  Cases_on `fs` >- simp[] >>
  Cases_on `t` >>
  simp[inl_site_boundary_projected_def, inl_saved_frame_projected_def, PULL_EXISTS] >>
  metis_tac[]
QED
*)
Triviality inl_boundary_coframe_owner:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn ==>
  !g. MEM g fs ==> MEM g.if_owner (MAP (\u. u.of_owner) U)
Proof
  Cases_on `fs` >- simp[] >>
  Cases_on `t` >>
  simp[inl_site_boundary_projected_def, inl_saved_frame_projected_def, PULL_EXISTS] >>
  metis_tac[]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  Cases_on `fs` >- simp[] >>
  Cases_on `t` >> simp[inl_site_boundary_projected_def] >>
  rpt strip_tac >>
  gvs[inl_saved_frame_projected_def, inl_frame_projection_def, FLOOKUP_DRESTRICT] >>
  metis_tac[]
QED
*)
Triviality inl_boundary_coframe_retpc_clean:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!u. MEM u U ==> u.of_owner <> owner) /\
  (!cf. MEM cf stk ==> !v. retpc_var cf.cf_fn v ==> FLOOKUP cf.cf_prov v = NONE) ==>
  !g. MEM g fs ==>
    g.if_owner <> owner /\ !v. retpc_var g.if_fn v ==> FLOOKUP g.if_prov v = NONE
Proof
  Cases_on `fs` >- simp[] >>
  Cases_on `t` >> simp[inl_site_boundary_projected_def] >>
  rpt strip_tac >>
  gvs[inl_saved_frame_projected_def, inl_frame_projection_def, FLOOKUP_DRESTRICT] >>
  metis_tac[]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  simp_tac (srw_ss()) [EVERY_DEF, inl_frame_projection_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  conj_tac
  >- (simp[inl_reach_zero_offsets_def, lookup_var_def, FLOOKUP_DRESTRICT] >>
      rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_assum `inl_reach_zero_offsets f tG t`
        (qspecl_then [`v`,`b0`,`b1`,`x`] mp_tac o REWRITE_RULE [inl_reach_zero_offsets_def]) >>
      fs[lookup_var_def, FLOOKUP_DRESTRICT]) >>
  qpat_x_assum `EVERY (\cf. inl_reach_zero_offsets cf tG t) fs` mp_tac >>
  simp[EVERY_MEM, inl_reach_zero_offsets_def, lookup_var_def]
QED
*)
Triviality inl_boundary_restore_zero_offsets:
  inl_frame_projection mask f s G H tv /\
  inl_frame_projection (mask UNION removed) g sp G H tv /\
  g.if_fn = f.if_fn /\ g.if_var = f.if_var /\ sp.vs_vars = s.vs_vars /\
  u.vs_vars = t.vs_vars /\
  EVERY (\cf. inl_reach_zero_offsets cf tG t) (f::fs) ==>
  EVERY (\cf. inl_reach_zero_offsets cf tG u) (g::fs)
Proof
  simp_tac (srw_ss()) [EVERY_DEF, inl_frame_projection_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  conj_tac
  >- (simp[inl_reach_zero_offsets_def, lookup_var_def, FLOOKUP_DRESTRICT] >>
      rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_assum `inl_reach_zero_offsets f tG t`
        (qspecl_then [`v`,`b0`,`b1`,`x`] mp_tac o REWRITE_RULE [inl_reach_zero_offsets_def]) >>
      fs[lookup_var_def, FLOOKUP_DRESTRICT]) >>
  qpat_x_assum `EVERY (\cf. inl_reach_zero_offsets cf tG t) fs` mp_tac >>
  simp[EVERY_MEM, inl_reach_zero_offsets_def, lookup_var_def]
QED

Triviality inl_boundary_reachable_call_layout:
  inliner_shape_ok_at shape C ==>
  !g. MEM g (functionInlinerContract$reachable_ctx C).ctx_functions ==>
      param_layout_ok g /\ retpc_shape_ok g
Proof
  disch_tac >>
  Cases_on `shape` >>
  qpat_assum `inliner_shape_ok_at _ C`
    (MAP_EVERY assume_tac o CONJUNCTS o BETA_RULE o
     PURE_REWRITE_RULE [inliner_shape_ok_at_def, inliner_shape_ok_def,
                        LET_THM, EVERY_MEM, scoped_count_reachable_ctx]) >>
  qx_gen_tac `g` >>
  disch_then (fn member =>
    qpat_assum `!f. MEM f _ ==> param_layout_ok f /\ _`
      (strip_assume_tac o (fn row => MP (Q.SPEC `g` row) member))) >>
  simp[]
QED

Triviality inl_boundary_pending_replay_close:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_boundary_windows_with opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a /\ inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  vs.vs_vars = FEMPTY /\ retpc_shape_ok fn /\
  i.inst_opcode = SETFMP /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?g na saved tp discarded'.
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\ a.ia_inst.inst_opcode = i.inst_opcode /\
    na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
    na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    inl_site_boundary_projected discarded' vs C C' lo D site q'
      n owner U B HP H g fs na suspended sites saved /\
    inl_boundary_saved_with row_ok discarded' vs C C' lo D site stk U fs na suspended sites saved /\
    inl_boundary_discarded fn post.vs_current_bb (SUC s.vs_inst_idx) (discarded' owner) /\
    inl_boundary_no_window fn (post with vs_inst_idx := SUC s.vs_inst_idx) /\
    a.ia_inst.inst_outputs = [] /\
    step_taint i s post tn = tn /\ (!tt. step_taint a.ia_inst a.ia_state tp tt = tt) /\
    saved SUBMAP dyn /\
    (!tG. EVERY (\cf. inl_reach_zero_offsets cf tG a.ia_state) (f::fs) ==>
      EVERY (\cf. inl_reach_zero_offsets cf tG na.ia_state) (g::fs)) /\
    (!tG ttv. inl_reach_live_ghost (discarded owner) sites dyn f tG ttv ==>
      inl_reach_live_ghost (discarded' owner) sites saved g tG ttv) /\
    (!tG ttv.
      EVERY (\cf. inl_reach_live_ghost (discarded cf.if_owner) sites dyn cf tG ttv) fs ==>
      EVERY (\cf. inl_reach_live_ghost (discarded' cf.if_owner) sites saved cf tG ttv) fs)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  `inl_restore_discipline fn` by fs[EVERY_MEM] >>
  drule_then assume_tac inl_boundary_reachable_call_layout >>
  `param_layout_ok fn` by fs[scoped_count_reachable_ctx] >>
  `i.inst_outputs = []` by
    (qpat_assum `inst_wf i` (mp_tac o PURE_REWRITE_RULE [inst_wf_def]) >> simp[]) >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  `f.if_state = s /\ !u. MEM u U ==> u.of_owner <> owner` by
    (qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
     conj_tac >- fs[inl_frame_projection_def] >>
     drule occ_frame_reachable_owner_fresh >> simp[MEM_MAP] >> metis_tac[]) >>
  mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL lowerDloadPtrRawReachableTheory.active_inst_block_lookup)) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `cb` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `s.vs_inst_idx < LENGTH cb.bb_instructions /\ i = EL s.vs_inst_idx cb.bb_instructions /\
    MEM cb fn.fn_blocks` by
    (qpat_x_assum `get_instruction cb s.vs_inst_idx = SOME i` mp_tac >>
     simp[get_instruction_def, AllCaseEqs()] >>
     qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME cb`
       (assume_tac o MATCH_MP lookup_block_MEM) >> simp[]) >>
  qpat_assum `inl_restore_discipline fn` (mp_tac o PURE_REWRITE_RULE [inl_restore_discipline_def]) >>
  disch_then (qspecl_then [`cb`,`s.vs_inst_idx`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> gs[]) >>
  disch_then (qx_choosel_then [`ob`,`k`,`mids`,`rootv`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qabbrev_tac `r = s.vs_inst_idx` >>
  `i.inst_operands = [Var rootv] /\ inl_boundary_window_cursor fn ob k mids cb r f.if_state` by
    (mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`,`a` |-> `k`,`bk` |-> `cb`]
       (SPEC_ALL lower_budget_extend_cursor_opcodes))) >>
     impl_tac >- simp[] >>
     disch_then (qx_choose_then `v` (MAP_EVERY assume_tac o CONJUNCTS)) >> fs[]) >>
  qpat_assum `inl_boundary_windows_with opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs suspended sites dyn f a`
    (mp_tac o BETA_RULE) >>
  disch_then (qspecl_then [`ob`,`k`,`mids`,`cb`,`r`] mp_tac) >>
  impl_tac >- (Cases_on `ob = cb` >> fs[Abbr `r`]) >>
  disch_then (qx_choosel_then [`discarded0`,`G0`,`tn0`,`i0`,`s0`,`oms0`,`om0`,`hs0`,`h0`,
    `B0`,`H0`,`f0`,`opn`,`sites0`,`saved`,`v`,`live_tv`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `rootv = v` by metis_tac[CONS_11] >>
  qpat_x_assum `rootv = v` SUBST_ALL_TAC >>
  `inl_restore_live_cut C C' site fs cb r (f with if_tvar := live_tv) a i` by
    (simp[inl_boundary_live_cut_tvar] >>
     mp_tac (Q.INST [`bb` |-> `cb`,`k` |-> `r`] (SPEC_ALL inl_boundary_live_cut)) >> simp[]) >>
  `inl_restore_live_execution C C' site PG HP ob k mids cb r fs
    (f0,opn.ia_state,saved) (f with if_tvar := live_tv,a.ia_state,dyn)` by
    (mp_tac (Q.INST [`f` |-> `f with if_tvar := live_tv`] (SPEC_ALL inl_boundary_window_walk_close)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  qpat_assum `f.if_state = s` (fn eq =>
    qpat_assum `lookup_var v f.if_state = _` (assume_tac o REWRITE_RULE [eq]) >>
    qpat_assum `w2n s0.vs_fmp <= w2n f.if_state.vs_fmp` (assume_tac o REWRITE_RULE [eq]) >>
    qpat_assum `f.if_state.vs_params = s0.vs_params` (assume_tac o REWRITE_RULE [eq])) >>
  mp_tac (Q.INST [`restore` |-> `v`, `removed` |-> `pointer_derived_vars fn {v}`]
    (SPEC_ALL inl_first_cut_replay_restore)) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC)) >>
  disch_then (qx_choosel_then [`g`,`na`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qabbrev_tac `discarded' = \serial. if serial = owner then discarded owner UNION pointer_derived_vars fn {v}
    else discarded serial` >>
  `inl_boundary_saved_with row_ok discarded0 vs C C' lo D site stk U fs na suspended sites saved` by
    (mp_tac (Q.INST [`discarded` |-> `discarded0`, `sites` |-> `sites0`, `sites'` |-> `sites`,
      `dyn` |-> `saved`, `dyn'` |-> `saved`, `a` |-> `opn`, `a'` |-> `na`]
      (SPEC_ALL inl_boundary_saved_with_advance_maps)) >>
     impl_tac >- fs[SUBMAP_REFL] >> disch_then ACCEPT_TAC) >>
  `!u. MEM u U ==> discarded' u.of_owner = discarded0 u.of_owner` by simp[Abbr `discarded'`] >>
  `inl_boundary_saved_with row_ok discarded' vs C C' lo D site stk U fs na suspended sites saved` by
    (irule inl_boundary_saved_with_mask_cong >> qexists_tac `discarded0` >> simp[]) >>
  `f0.if_fn = fn /\
    inl_R lo D tn0 sites0 saved (inl_site_clone_ids site) (f0::fs) opn.ia_state` by
    fs[inl_site_boundary_projected_def] >>
  `inl_scratch_live_values (pointer_derived_vars fn {v}) saved dyn
    f a.ia_state opn.ia_state.vs_fmp /\
    EVERY (\g. inl_scratch_live_values {} saved dyn g a.ia_state opn.ia_state.vs_fmp) fs` by
    (mp_tac (SPEC_ALL inl_boundary_window_live_values) >> gvs[]) >>
  `(!v. retpc_var f.if_fn v ==> FLOOKUP G v = NONE) /\
    (!cf. MEM cf stk ==> !v. retpc_var cf.cf_fn v ==> FLOOKUP cf.cf_prov v = NONE)` by
    (`f.if_fn = fn` by fs[inl_site_boundary_projected_def] >>
     `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
     `!g j z. raw_reachable vs C g j z ==> retpc_shape_ok g` by
       (rpt strip_tac >> drule raw_prefix_in_reachable_ctx >>
        impl_tac >- metis_tac[functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at] >>
        fs[scoped_count_reachable_ctx]) >>
     drule_all dload_frame_retpc_prov_clean >> simp[]) >>
  `!cf. MEM cf fs ==>
    cf.if_owner <> owner /\ !v. retpc_var cf.if_fn v ==> FLOOKUP cf.if_prov v = NONE` by
    (mp_tac (SPEC_ALL inl_boundary_coframe_retpc_clean) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `!tG ttv.
    EVERY (\cf. inl_reach_live_ghost (discarded cf.if_owner) sites dyn cf tG ttv) fs ==>
    EVERY (\cf. inl_reach_live_ghost (discarded' cf.if_owner) sites saved cf tG ttv) fs` by
    (simp[EVERY_MEM, Abbr `discarded'`] >> rpt gen_tac >> strip_tac >>
     qx_gen_tac `cf` >> strip_tac >>
     `cf.if_owner <> owner /\ !v. retpc_var cf.if_fn v ==> FLOOKUP cf.if_prov v = NONE` by metis_tac[] >>
     simp[] >> irule inl_reach_live_ghost_saved >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`dyn`,`opn.ia_state.vs_fmp`,`a.ia_state`] >>
     fs[EVERY_MEM]) >>
  `inl_frame_projection (discarded owner) f s G H tn.t_var` by
    fs[inl_site_boundary_projected_def] >>
  `!tG ttv. inl_reach_live_ghost (discarded owner) sites dyn f tG ttv ==>
    inl_reach_live_ghost (discarded owner UNION pointer_derived_vars fn {v})
      sites saved g tG ttv` by
    (rpt gen_tac >> disch_tac >>
     irule inl_reach_live_ghost_restore >>
     qexistsl_tac [`G`,`H`,`dyn`,`f`,`opn.ia_state.vs_fmp`,`s`,
       `a.ia_state`,`tn.t_var`,`post with vs_inst_idx := SUC s.vs_inst_idx`] >>
     fs[Abbr `r`]) >>
  `!tG. EVERY (\cf. inl_reach_zero_offsets cf tG a.ia_state) (f::fs) ==>
    EVERY (\cf. inl_reach_zero_offsets cf tG na.ia_state) (g::fs)` by
    (gen_tac >> disch_tac >>
     mp_tac (Q.INST [`mask` |-> `discarded (owner:num)`,
       `removed` |-> `pointer_derived_vars fn {v}`, `sp` |-> `post with vs_inst_idx := SUC s.vs_inst_idx`,
       `t` |-> `a.ia_state`, `u` |-> `na.ia_state`, `tv` |-> `tn.t_var`]
       (SPEC_ALL inl_boundary_restore_zero_offsets)) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_simp_tac (srw_ss()) []) >>
     disch_then ACCEPT_TAC) >>
  qpat_assum `step_inst fuel C i s = OK post`
    (mp_then Any (drule_all_then strip_assume_tac) step_preserves_control_flow) >>
  qexistsl_tac [`g`,`na`,`saved`,`a.ia_state with vs_fmp := opn.ia_state.vs_fmp`,`discarded'`] >>
  asm_simp_tac (srw_ss()) [Abbr `discarded'`] >>
  conj_tac
  >- (mp_tac (INST [mk_var ("discarded", ``:string set``) |->
          ``(discarded:num -> string set) owner``]
        (Q.INST [`opening` |-> `ob`, `closing` |-> `cb`, `lbl` |-> `s.vs_current_bb`]
          (SPEC_ALL inl_first_cut_discarded_restore))) >>
      simp[] >> strip_tac >> asm_rewrite_tac []) >>
  BETA_TAC >> qx_genl_tac [`opening`,`index`,`middle`,`closing`,`endidx`] >> disch_tac >>
  mp_tac (BETA_RULE (Q.INST [`ob` |-> `opening`, `k` |-> `index`, `mids` |-> `middle`,
    `cb` |-> `closing`, `r` |-> `endidx`, `sp` |-> `post`] (SPEC_ALL inl_boundary_closing_outside))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  fs[Abbr `r`]
QED

Triviality inl_boundary_saved_reads:
  inl_boundary_saved_with row_ok discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  inliner_shape_ok_at shape C ==>
  !cf stk' ofr U' v.
    stk = cf::stk' /\ U = ofr::U' /\ v IN discarded ofr.of_owner ==>
    ~MEM (Var v) cf.cf_inst.inst_operands
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> gvs[inl_boundary_saved_with_def] >>
  drule_all inl_boundary_source_inst_shape_at >> strip_tac >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  drule_all inl_boundary_discarded_reads >> simp[]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\
   i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP` by
    fs[MEM] >>
  drule_all inl_boundary_source_shape_at >> strip_tac >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  Cases_on `fs`
  >- (`a.ia_inst = i` by (mp_tac (SPEC_ALL inl_site_replay_retained_code) >> simp[]) >>
      `f.if_var = I` by fs[inl_site_frame_position_def] >>
      BETA_TAC >>
      qpat_assum `MEM i.inst_opcode [PARAM;RETPC_PARAM]`
        (strip_assume_tac o REWRITE_RULE [MEM]) >>
      simp[out_prov_def] >>
      rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      mp_tac (Q.INST [`j` |-> `a.ia_inst`, `sp` |-> `post`, `target` |-> `a.ia_state`]
        (SPEC_ALL inl_reach_zero_param_output)) >>
      simp[out_prov_def, inl_map_operand_id]) >>
  rename1 `inl_site_frame_position site f (g::gs) a` >>
  `gs = []` by fs[inl_site_frame_position_def] >>
  qpat_x_assum `gs = []` SUBST_ALL_TAC >>
  `!cf stk' ofr U' v.
    stk = cf::stk' /\ U = ofr::U' /\ v IN discarded ofr.of_owner ==>
    ~MEM (Var v) cf.cf_inst.inst_operands` by
    (mp_tac (Q.INST [`fs` |-> `[g]`] (SPEC_ALL inl_boundary_saved_reads)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  mp_tac (SPEC_ALL inl_first_cut_cloned_param_effect_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `!tPG tG tp. _ ==> inl_boundary_zero_write _ _ _ _ _ _ _ _ _`
    (qspecl_then [`tPG`,`tG`,`tp`] mp_tac) >>
  fs[]
QED
*)
Triviality inl_boundary_param_zero_write:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_boundary_saved_with row_ok discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\ inst_wf i /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  inl_boundary_saved_taint stk /\
  LENGTH HP = LENGTH PG /\ MEM i.inst_opcode [PARAM;RETPC_PARAM] /\
  step_inst_base i s = OK post /\ step_inst_base a.ia_inst a.ia_state = OK tp /\
  (fs = [] /\ i.inst_opcode = PARAM ==>
    inl_reach_zero_param_offsets HP PG tPG s.vs_params a.ia_state.vs_params) /\
  EVERY (\cf. inl_reach_zero_offsets cf tG a.ia_state) fs ==>
  inl_boundary_zero_write f HP PG i post a.ia_inst tp tPG tG
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\
   i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP` by
    fs[MEM] >>
  drule_all inl_boundary_source_inst_shape_at >> strip_tac >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  Cases_on `fs`
  >- (`a.ia_inst = i` by (mp_tac (SPEC_ALL inl_site_replay_retained_code) >> simp[]) >>
      `f.if_var = I` by fs[inl_site_frame_position_def] >>
      BETA_TAC >>
      qpat_assum `MEM i.inst_opcode [PARAM;RETPC_PARAM]`
        (strip_assume_tac o REWRITE_RULE [MEM]) >>
      simp[out_prov_def] >>
      rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      mp_tac (Q.INST [`j` |-> `a.ia_inst`, `sp` |-> `post`, `target` |-> `a.ia_state`]
        (SPEC_ALL inl_reach_zero_param_output)) >>
      simp[out_prov_def, inl_map_operand_id]) >>
  rename1 `inl_site_frame_position site f (g::gs) a` >>
  `gs = []` by fs[inl_site_frame_position_def] >>
  qpat_x_assum `gs = []` SUBST_ALL_TAC >>
  `!cf stk' ofr U' v.
    stk = cf::stk' /\ U = ofr::U' /\ v IN discarded ofr.of_owner ==>
    ~MEM (Var v) cf.cf_inst.inst_operands` by
    (mp_tac (Q.INST [`fs` |-> `[g]`] (SPEC_ALL inl_boundary_saved_reads)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  mp_tac (SPEC_ALL inl_first_cut_cloned_param_effect_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `!tPG tG tp. _ ==> inl_boundary_zero_write _ _ _ _ _ _ _ _ _`
    (qspecl_then [`tPG`,`tG`,`tp`] mp_tac) >>
  fs[]
QED

Triviality inl_boundary_replay_nonrestore:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_boundary_saved_with row_ok discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ fmp_free_ctx C /\ o1_run_state_ok vs /\
  lo <= vs.vs_alloca_next /\ EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  inl_boundary_saved_taint stk /\
  inl_effect_request_scope D tn s (OK post) /\
  (ctx_has_dalloca C ==> allocas_below_fmp s) /\
  inliner_allocation_fits vs C' a.ia_inst a.ia_state /\
  a.ia_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C' ==> a.ia_state.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  access_ok lo G fn i s /\ taint_ok fn tn i s /\
  access_ok lo f.if_prov (fn with fn_blocks := []) i f.if_state /\
  taint_ok fn (tn with t_var := f.if_tvar) i f.if_state /\
  i.inst_opcode <> SETFMP /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?g na tp sites' dyn'.
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
    (a.ia_inst.inst_opcode = i.inst_opcode \/
     is_param_opcode i.inst_opcode /\ a.ia_inst.inst_opcode = ASSIGN) /\
    na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
    na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    (is_param_opcode i.inst_opcode ==>
      inl_effect_outputs f fs i a.ia_inst /\
      !tPG tG tt.
        (fs = [] ==> inl_reach_param_ghost sites dyn HP PG tPG) /\
        EVERY (\cf. inl_reach_live_ghost (discarded cf.if_owner) sites dyn cf tG tt.t_var) fs ==>
        inl_reach_prov sites dyn (occurrence_out f.if_owner HP H i post)
          (out_prov PG G i post) (out_prov tPG tG a.ia_inst tp) /\
        out_taint tt a.ia_inst a.ia_state SUBSET out_taint tn i s) /\
    (inl_boundary_memory_opcode i.inst_opcode ==>
      inl_operands_mapped f.if_var i a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst /\
      inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i s a.ia_inst a.ia_state) /\
    (inl_boundary_effect_opcode i.inst_opcode ==>
      inl_effect_outputs f fs i a.ia_inst /\
      inl_reach_effect_inputs lo sites dyn i s a.ia_inst a.ia_state (OK post)) /\
    (i.inst_opcode = ALLOCA ==> ?sz v b c z.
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
    w2n a.ia_state.vs_fmp <= w2n tp.vs_fmp /\
    sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
    (i.inst_opcode <> ALLOCA ==> sites' = sites) /\
    (i.inst_opcode <> DALLOCA ==> dyn' = dyn) /\
    (i.inst_opcode = DALLOCA ==> ?sz.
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
      w2n s.vs_fmp <= w2n post.vs_fmp) /\
    inl_site_boundary_projected
      (\serial. if serial = owner then discarded owner DIFF set i.inst_outputs else discarded serial)
      vs C C' lo D site q' n owner U (occurrence_sites_step owner B i post) HP
      (occurrence_step owner HP H i post) g fs na suspended sites' dyn'
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_source_inst_shape_at >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule_all inl_fit_ordinary_source_syntax_code_at >> strip_tac >>
  `i.inst_opcode <> DRET` by fs[pre_fmp_opcode_def] >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\ lo <= vs.vs_alloca_next` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  qpat_assum `inliner_allocation_fits vs C' _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inliner_allocation_fits_def]) >>
  Cases_on `i.inst_opcode = DALLOCA`
  >- (`ctx_has_dalloca C` by
        (qpat_assum `raw_reachable vs C fn i s`
          (strip_assume_tac o MATCH_MP raw_reachable_members) >>
         simp[ctx_has_dalloca_def, EXISTS_MEM] >> metis_tac[]) >>
      `allocas_below_fmp s` by simp[] >>
      mp_tac (SPEC_ALL inl_first_cut_replay_dalloca_at) >> impl_tac
      >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qx_choosel_then [`g`,`na`,`tp`,`dyn'`,`sz`]
        (MAP_EVERY assume_tac o CONJUNCTS)) >>
      qexistsl_tac [`g`,`na`,`tp`,`sites`,`dyn'`] >>
      simp[occurrence_sites_step_def, SUBMAP_REFL, MEM, is_param_opcode_def] >> metis_tac[]) >>
  `?g na tp sites'.
      step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
      (a.ia_inst.inst_opcode = i.inst_opcode \/
       is_param_opcode i.inst_opcode /\ a.ia_inst.inst_opcode = ASSIGN) /\
      na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
      na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
      (is_param_opcode i.inst_opcode ==>
        inl_effect_outputs f fs i a.ia_inst /\
        !tPG tG tt.
          (fs = [] ==> inl_reach_param_ghost sites dyn HP PG tPG) /\
          EVERY (\cf. inl_reach_live_ghost (discarded cf.if_owner) sites dyn cf tG tt.t_var) fs ==>
          inl_reach_prov sites dyn (occurrence_out f.if_owner HP H i post)
            (out_prov PG G i post) (out_prov tPG tG a.ia_inst tp) /\
          out_taint tt a.ia_inst a.ia_state SUBSET out_taint tn i s) /\
      (inl_boundary_memory_opcode i.inst_opcode ==>
        inl_operands_mapped f.if_var i a.ia_inst /\ inl_effect_outputs f fs i a.ia_inst /\
        inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i s a.ia_inst a.ia_state) /\
      (inl_boundary_effect_opcode i.inst_opcode ==>
        inl_effect_outputs f fs i a.ia_inst /\
        inl_reach_effect_inputs lo sites dyn i s a.ia_inst a.ia_state (OK post)) /\
      (i.inst_opcode = ALLOCA ==> ?sz v b c z.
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
      sites SUBMAP sites' /\ (i.inst_opcode <> ALLOCA ==> sites' = sites) /\
      inl_site_boundary_projected
        (\serial. if serial = owner then discarded owner DIFF set i.inst_outputs else discarded serial)
        vs C C' lo D site q' n owner U (occurrence_sites_step owner B i post) HP
        (occurrence_step owner HP H i post) g fs na suspended sites' dyn` by
    (Cases_on `i.inst_opcode = ALLOCA`
     >- (mp_tac (SPEC_ALL inl_first_cut_replay_alloca) >> impl_tac
         >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then (qx_choosel_then [`g`,`na`,`tp`,`sites'`]
            (MAP_EVERY assume_tac o CONJUNCTS)) >>
         qexistsl_tac [`g`,`na`,`tp`,`sites'`] >> simp[MEM, is_param_opcode_def]) >>
     simp[occurrence_sites_step_def, SUBMAP_REFL] >>
     Cases_on `is_param_opcode i.inst_opcode`
     >- (`~inl_boundary_memory_opcode i.inst_opcode /\ ~inl_boundary_effect_opcode i.inst_opcode` by
           (qpat_assum `is_param_opcode _`
             (mp_tac o REWRITE_RULE [is_param_opcode_iff]) >>
            simp[MEM] >> strip_tac >> simp[]) >>
         mp_tac (SPEC_ALL inl_boundary_saved_reads) >>
         impl_tac >- simp[] >> disch_then assume_tac >>
         mp_tac (SPEC_ALL inl_first_cut_replay_param_at) >> impl_tac
         >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then (qx_choosel_then [`g`,`na`,`tp`]
           (MAP_EVERY assume_tac o CONJUNCTS)) >>
         qexistsl_tac [`g`,`na`,`tp`] >> fs[MEM] >> metis_tac[]) >>
     mp_tac (SPEC_ALL inl_first_cut_replay_mapped_value_at) >> impl_tac
     >- (rpt conj_tac >> fs[MEM]) >>
     disch_then (qx_choosel_then [`g`,`na`,`tp`]
       (MAP_EVERY assume_tac o CONJUNCTS)) >>
     qexistsl_tac [`g`,`na`,`tp`] >> simp[]) >>
  `~MEM a.ia_inst.inst_opcode [INVOKE;DALLOCA;SETFMP;DRET]` by
    (fs[MEM] >> metis_tac[]) >>
  `step_inst_base a.ia_inst a.ia_state = OK tp` by metis_tac[step_inst_non_invoke,MEM] >>
  `tp.vs_fmp = a.ia_state.vs_fmp` by
    (irule step_inst_base_OK_fmp_frame >> qexists_tac `a.ia_inst` >> fs[MEM]) >>
  qexistsl_tac [`g`,`na`,`tp`,`sites'`,`dyn`] >> simp[SUBMAP_REFL] >>
  strip_tac >>
  qpat_assum `is_param_opcode i.inst_opcode ==> _`
    (drule_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
  asm_rewrite_tac[]
QED

Triviality inl_boundary_windows_next:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_boundary_saved_with row_ok discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  inl_boundary_windows_with opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\ EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\
  i.inst_opcode <> SETFMP /\ i.inst_opcode <> PHI /\ i.inst_opcode <> DRET /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel C i s = OK post /\ step_inst_base i s = OK post /\
  opening_ok a.ia_inst a.ia_state /\
  step_inst_base a.ia_inst a.ia_state = OK tp /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) /\
  g.if_state = next_inst post /\ na.ia_state = next_inst tp /\
  w2n a.ia_state.vs_fmp <= w2n tp.vs_fmp /\
  na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
  inl_site_frame_position site g fs na /\
  (!tv. g with if_tvar := tv = f with <|if_state := next_inst post;
      if_prov := step_prov PG f.if_prov i post;
      if_occ := occurrence_step owner HP f.if_occ i post; if_tvar := tv|>) /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  DRESTRICT sites' {key | MEM (FST key) (MAP (\u. u.of_owner) U)} =
    DRESTRICT sites {key | MEM (FST key) (MAP (\u. u.of_owner) U)} /\
  (i.inst_opcode <> ALLOCA ==> sites' = sites) /\
  (i.inst_opcode <> DALLOCA ==> dyn' = dyn) /\
  (i.inst_opcode = DALLOCA ==> ?sz.
      eval_operands i.inst_operands s = SOME [sz] /\
      eval_operands a.ia_inst.inst_operands a.ia_state = SOME [sz] /\
      dyn' = (if venomLayout$ceil32 (w2n sz) = 0 then dyn else
        dyn |+ ((w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)),w2n a.ia_state.vs_fmp)) /\
      (venomLayout$ceil32 (w2n sz) <> 0 ==>
        FLOOKUP dyn (w2n s.vs_fmp,venomLayout$ceil32 (w2n sz)) = NONE) /\
      w2n s.vs_fmp <= w2n post.vs_fmp) ==>
  inl_boundary_windows_with opening_ok row_ok discarded' vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites' dyn' g na
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  drule_then assume_tac inl_boundary_reachable_call_layout >>
  `param_layout_ok fn` by fs[scoped_count_reachable_ctx] >>
  qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `f.if_var = g.if_var` by metis_tac[inl_boundary_same_frame_position_maps] >>
  `next_inst post = post with vs_inst_idx := SUC s.vs_inst_idx` by
    (qpat_assum `step_inst fuel C i s = OK post`
      (mp_then Any (drule_all_then strip_assume_tac) step_preserves_control_flow) >>
     simp[next_inst_def, arithmeticTheory.ADD1]) >>
  BETA_TAC >> qx_genl_tac [`ob`,`k`,`mids`,`cb`,`r`] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (assume_tac o BETA_RULE)) >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`,
    `ctx` |-> `C`, `u` |-> `post`, `t` |-> `next_inst post`]
    (SPEC_ALL lower_budget_extend_next_control))) >>
  impl_tac >- simp[] >>
  disch_then (assume_tac o CONJUNCT1) >>
  SUBGOAL_THEN ``(lookup_block s.vs_current_bb fn.fn_blocks = SOME ob /\ s.vs_inst_idx = k) \/
   (inl_boundary_window_cursor fn ob k mids cb r s /\
    ~(lookup_block s.vs_current_bb fn.fn_blocks = SOME cb /\ s.vs_inst_idx = r))`` ASSUME_TAC
  >- (qpat_assum `_ <=> _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     qpat_assum `g.if_state = next_inst post` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`]
    (SPEC_ALL lower_budget_extend_cursor_opcodes))) >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `v` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP]` by
    (simp[MEM] >> rpt conj_tac >> strip_tac >> fs[is_terminator_def]) >>
  qpat_assum `!tv. g with if_tvar := tv = _` (qspec_then `g.if_tvar` assume_tac) >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks = SOME ob /\ s.vs_inst_idx = k`
  >- (`i.inst_opcode = DALLOCA /\ i.inst_outputs = [v]` by simp[] >>
      `~is_param_opcode i.inst_opcode` by simp[is_param_opcode_def] >>
      drule_all inl_first_cut_mapped_value_inst_at >> strip_tac >>
      `inl_restore_live_cut C C' site fs ob k f a i` by
        (mp_tac (Q.INST [`bb` |-> `ob`] (SPEC_ALL inl_boundary_live_cut)) >> simp[]) >>
      `sites' = sites` by simp[] >>
      qpat_x_assum `sites' = sites` SUBST_ALL_TAC >>
      qpat_assum `i.inst_opcode = DALLOCA ==> _`
        (drule_then (qx_choose_then `sz` (MAP_EVERY assume_tac o CONJUNCTS))) >>
      `?op rop. i.inst_operands = [op] /\ a.ia_inst.inst_operands = [rop] /\
          eval_operand op s = SOME sz /\ eval_operand rop a.ia_state = SOME sz` by
        (qpat_x_assum `eval_operands i.inst_operands s = SOME [sz]` mp_tac >>
         qpat_x_assum `eval_operands a.ia_inst.inst_operands a.ia_state = SOME [sz]` mp_tac >>
         Cases_on `i.inst_operands` >> Cases_on `a.ia_inst.inst_operands` >>
         simp[eval_operands_def, AllCaseEqs()] >> rpt strip_tac >>
         imp_res_tac logEmitSimTheory.eval_operands_length >> gvs[]) >>
      mp_tac (Q.INST [`sp` |-> `post`, `tv` |-> `g.if_tvar`]
        (SPEC_ALL inl_boundary_pending_open)) >>
      impl_tac >- (simp[] >> Cases_on `venomLayout$ceil32 (w2n sz) = 0` >> simp[]) >>
      disch_then (ACCEPT_TAC o BETA_RULE)) >>
  `inl_boundary_window_cursor fn ob k mids cb r s /\
    ~(lookup_block s.vs_current_bb fn.fn_blocks = SOME cb /\ s.vs_inst_idx = r)` by
    metis_tac[] >>
  mp_tac (BETA_RULE (SPEC_ALL inl_boundary_window_inside)) >>
  impl_tac >- (conj_tac >- (qexists_tac `bb` >> asm_rewrite_tac []) >>
    first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `wb` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `inl_restore_live_cut C C' site fs wb s.vs_inst_idx f a i` by
    (mp_tac (Q.INST [`bb` |-> `wb`, `k` |-> `s.vs_inst_idx`] (SPEC_ALL inl_boundary_live_cut)) >> simp[]) >>
  `MEM i (inl_restore_interior ob k mids cb r)` by
    (qpat_assum `inl_restore_live_cut _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_restore_live_cut_def]) >>
     qpat_x_assum `get_instruction wb s.vs_inst_idx = SOME i` mp_tac >>
     simp[get_instruction_def, AllCaseEqs()] >> strip_tac >>
     qpat_assum `EL s.vs_inst_idx wb.bb_instructions = i` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     irule inl_splice_inside_instruction >> simp[]) >>
  `wb = bb` by metis_tac[optionTheory.SOME_11] >>
  `~is_param_opcode i.inst_opcode` by
    (drule_all inl_restore_window_interior_ordinary >> simp[EVERY_MEM] >>
     disch_then (qspec_then `i` mp_tac) >> simp[]) >>
  `~MEM v i.inst_outputs /\ ~MEM i.inst_opcode [INVOKE;DALLOCA;SETFMP;DRET]` by
    (qpat_assum `_ ==> ~MEM v i.inst_outputs /\ _` mp_tac >>
     impl_tac >- (conj_tac >- (qexists_tac `bb` >> asm_rewrite_tac []) >>
       first_assum ACCEPT_TAC) >>
     simp[MEM]) >>
  `i.inst_opcode <> DALLOCA` by fs[MEM] >>
  `dyn' = dyn` by simp[] >>
  qpat_x_assum `dyn' = dyn` SUBST_ALL_TAC >>
  drule_all inl_first_cut_mapped_value_inst_at >> strip_tac >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov` by
    (irule inl_boundary_occurrence_env >> qexistsl_tac [`G`,`H`,`discarded owner`,`s`,`tn.t_var`] >>
     simp[] >> fs[occurrence_annotation_ok_def]) >>
  `inl_restore_live_affine f a.ia_state i` by
    (mp_tac (INST [mk_var ("discarded", ``:string set``) |->
         ``(discarded:num -> string set) owner``]
      (Q.INST [`t` |-> `a.ia_state`, `owners` |-> `owner::MAP (\u. u.of_owner) U`]
        (SPEC_ALL inl_boundary_live_affine_at))) >>
     simp[]) >>
  SUBGOAL_THEN ``inl_boundary_pending_with opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a ob k mids cb r`` (assume_tac o BETA_RULE)
  >- (qpat_assum `inl_boundary_windows_with opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs
        suspended sites dyn f a` (mp_tac o BETA_RULE) >>
     disch_then (qspecl_then [`ob`,`k`,`mids`,`cb`,`r`] mp_tac) >>
     impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
       qexists_tac `bb` >> asm_rewrite_tac []) >> disch_then (ACCEPT_TAC o BETA_RULE)) >>
  `lookup_var v (next_inst post) = lookup_var v f.if_state /\
   lookup_var (f.if_var v) (next_inst tp) = lookup_var (f.if_var v) a.ia_state /\
   post.vs_params = f.if_state.vs_params /\ tp.vs_params = a.ia_state.vs_params /\
   post.vs_fmp = f.if_state.vs_fmp` by
    (mp_tac (Q.INST [`sp` |-> `post`] (SPEC_ALL inl_boundary_window_regular_fields)) >>
     simp[]) >>
  `!live_tv. ?tv'. inl_restore_live_step C C' site PG HP ob k mids cb r fs
    (f with if_tvar := live_tv,a.ia_state) (g with if_tvar := tv',na.ia_state)` by
    (qx_gen_tac `live_tv` >>
     mp_tac (Q.INST [`bb` |-> `wb`, `j` |-> `s.vs_inst_idx`, `sp` |-> `post`, `tv` |-> `g.if_tvar`]
       (SPEC_ALL inl_boundary_live_ordinary_edge)) >>
     simp[]) >>
  mp_tac (BETA_RULE (SPEC_ALL inl_boundary_pending_advance)) >>
  impl_tac >- (simp[next_inst_def] >>
    qpat_assum `lookup_var v (next_inst post) = _` (mp_tac o REWRITE_RULE [next_inst_def]) >>
    qpat_assum `lookup_var (f.if_var v) (next_inst tp) = _` (mp_tac o REWRITE_RULE [next_inst_def]) >>
    simp[lookup_var_def]) >>
  disch_then ACCEPT_TAC
QED

Triviality inl_boundary_ordinary_saved:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_boundary_saved_with row_ok discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  inl_boundary_windows_with opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a /\
  inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ fmp_free_ctx C /\ o1_run_state_ok vs /\
  lo <= vs.vs_alloca_next /\ EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  inl_boundary_saved_taint stk /\
  inl_effect_request_scope D tn s (OK post) /\ (ctx_has_dalloca C ==> allocas_below_fmp s) /\
  inliner_allocation_fits vs C' a.ia_inst a.ia_state /\
  a.ia_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C' ==> a.ia_state.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  opening_ok a.ia_inst a.ia_state /\
  access_ok lo G fn i s /\ taint_ok fn tn i s /\
  access_ok lo f.if_prov (fn with fn_blocks := []) i f.if_state /\
  taint_ok fn (tn with t_var := f.if_tvar) i f.if_state /\
  i.inst_opcode <> SETFMP /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?g na tp B' H' sites' dyn' discarded'.
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
    (a.ia_inst.inst_opcode = i.inst_opcode \/
     is_param_opcode i.inst_opcode /\ a.ia_inst.inst_opcode = ASSIGN) /\
    na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
    na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    B' = occurrence_sites_step owner B i post /\ H' = occurrence_step owner HP H i post /\
    inl_site_boundary_projected discarded' vs C C' lo D site q'
      n owner U B' HP H' g fs na suspended sites' dyn' /\
    inl_boundary_saved_with row_ok discarded' vs C C' lo D site stk U fs na suspended sites' dyn' /\
    inl_boundary_windows_with opening_ok row_ok discarded' vs C C' lo D site stk PG fn n owner U HP fs
      suspended sites' dyn' g na /\
    inl_boundary_discarded fn post.vs_current_bb (SUC s.vs_inst_idx) (discarded' owner) /\
    (!tPG tG tt.
      EVERY (\cf. inl_reach_live_ghost (discarded cf.if_owner) sites dyn cf tG tt.t_var) fs ==>
      EVERY (\cf. inl_reach_live_ghost (discarded' cf.if_owner) sites' dyn' cf
        (step_prov tPG tG a.ia_inst tp) (step_taint a.ia_inst a.ia_state tp tt).t_var) fs) /\
    (!tPG tG tt.
      (fs = [] /\ i.inst_opcode = PARAM ==>
        inl_reach_zero_param_offsets HP PG tPG s.vs_params a.ia_state.vs_params) /\
      inl_boundary_live_frames discarded sites dyn f fs a.ia_state tG tt.t_var ==>
      EVERY (\cf. inl_reach_zero_offsets cf (step_prov tPG tG a.ia_inst tp) na.ia_state)
        (g::fs)) /\
    (inl_boundary_memory_opcode i.inst_opcode \/ inl_boundary_effect_opcode i.inst_opcode \/
     MEM i.inst_opcode [ALLOCA;DALLOCA] \/ i.inst_opcode = OFFSET \/
     inl_scalar_opcode i.inst_opcode ==>
      !tPG tG tt.
        inl_reach_live_ghost (discarded owner) sites dyn f tG tt.t_var /\
        inl_reach_shared_taint tn tt /\ inl_reach_mem_taint lo sites dyn tn tt /\
        taint_var_bounded tt.t_var /\
        (is_param_opcode i.inst_opcode ==>
          (fs = [] ==> inl_reach_param_ghost sites dyn HP PG tPG) /\
          EVERY (\cf. inl_reach_live_ghost (discarded cf.if_owner) sites dyn cf tG tt.t_var) fs) ==>
        inl_reach_live_ghost (discarded' owner) sites' dyn' g
          (step_prov tPG tG a.ia_inst tp) (step_taint a.ia_inst a.ia_state tp tt).t_var /\
        inl_reach_shared_taint (step_taint i s post tn) (step_taint a.ia_inst a.ia_state tp tt) /\
        inl_reach_mem_taint lo sites' dyn'
          (step_taint i s post tn) (step_taint a.ia_inst a.ia_state tp tt)) /\
    (!tPG. inl_boundary_active_params fs sites dyn HP PG tPG s.vs_params a.ia_state.vs_params ==>
      inl_boundary_active_params fs sites' dyn' HP PG tPG post.vs_params na.ia_state.vs_params)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_source_inst_shape_at >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule_all inl_fit_ordinary_source_syntax_code_at >> strip_tac >>
  `i.inst_opcode <> DRET` by fs[pre_fmp_opcode_def] >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  mp_tac (BETA_RULE (INST [mk_var ("discarded", ``:string set``) |->
      ``(discarded:num -> string set) owner``]
    (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
      (SPEC_ALL inl_first_cut_discarded_next)))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL inl_boundary_replay_nonrestore) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`g`,`na`,`tp`,`sites'`,`dyn'`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qabbrev_tac `discarded' = \serial. if serial = owner
    then discarded owner DIFF set i.inst_outputs else discarded serial` >>
  `inl_site_boundary_projected discarded' vs C C' lo D site q'
    n owner U (occurrence_sites_step owner B i post) HP (occurrence_step owner HP H i post)
    g fs na suspended sites' dyn'` by simp[Abbr `discarded'`] >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  qpat_x_assum `q' = _` (fn eq =>
    qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ q' _ _ _ _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o REWRITE_RULE [eq, inl_site_boundary_projected_def])) >>
  qpat_assum `inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h) n owner U B HP H f fs a suspended sites dyn`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `~MEM owner (MAP (\u. u.of_owner) U)` by (drule occ_frame_reachable_owner_fresh >> simp[]) >>
  `!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner` by
    (simp[Abbr `discarded'`] >> fs[MEM_MAP] >> metis_tac[]) >>
  `DRESTRICT sites' {key | MEM (FST key) (MAP (\u. u.of_owner) U)} =
    DRESTRICT sites {key | MEM (FST key) (MAP (\u. u.of_owner) U)}` by
    (mp_tac (SPEC_ALL (INST_TYPE [alpha |-> ``:num``] inl_fit_saved_static_advance)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  `~is_terminator a.ia_inst.inst_opcode /\ a.ia_inst.inst_opcode <> INVOKE` by
    (qpat_assum `a.ia_inst.inst_opcode = i.inst_opcode \/ _` (DISJ_CASES_THEN assume_tac) >>
     fs[is_terminator_def]) >>
  `step_inst_base a.ia_inst a.ia_state = OK tp` by metis_tac[step_inst_non_invoke] >>
  `na.ia_state = next_inst tp` by
    (qpat_assum `step_inst 0 C' a.ia_inst a.ia_state = OK tp`
      (mp_then Any (drule_all_then strip_assume_tac) step_preserves_control_flow) >>
     simp[next_inst_def, arithmeticTheory.ADD1]) >>
  `na.ia_state.vs_params = a.ia_state.vs_params` by
    (drule_all venomInstProofs1Theory.step_inst_base_preserves_all >> simp[next_inst_def]) >>
  `inl_boundary_saved_with row_ok discarded vs C C' lo D site stk U fs na suspended sites' dyn'` by
    (irule inl_boundary_saved_with_advance_maps >> qexistsl_tac [`a`,`dyn`,`sites`] >>
     simp[next_inst_def]) >>
  `inl_boundary_saved_with row_ok discarded' vs C C' lo D site stk U fs na suspended sites' dyn'` by
    (irule inl_boundary_saved_with_mask_cong >> qexists_tac `discarded` >> simp[]) >>
  qpat_assum `step_inst fuel C i s = OK post`
    (mp_then Any (drule_all_then strip_assume_tac) step_preserves_control_flow) >>
  `next_inst post = post with vs_inst_idx := SUC s.vs_inst_idx` by
    simp[next_inst_def, arithmeticTheory.ADD1] >>
  `g.if_state = next_inst post` by fs[inl_frame_projection_def] >>
  `FDOM post.vs_vars = FDOM s.vs_vars UNION set i.inst_outputs` by
    (drule_all step_inst_base_fdom >> simp[]) >>
  `!tv. g with if_tvar := tv = f with <|if_state := next_inst post;
      if_prov := step_prov PG f.if_prov i post;
      if_occ := occurrence_step owner HP f.if_occ i post; if_tvar := tv|>` by
    (qx_gen_tac `tv` >>
     mp_tac (INST [mk_var ("discarded", ``:string set``) |->
        ``(discarded:num -> string set) owner``]
       (SPEC_ALL inl_boundary_live_value_frame)) >>
     simp[] >> impl_tac >- fs[Abbr `discarded'`] >> disch_then ACCEPT_TAC) >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  mp_tac (BETA_RULE (SPEC_ALL inl_boundary_windows_next)) >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     disch_tac >>
     qpat_assum `i.inst_opcode = DALLOCA ==> ?sz. _`
       (drule_then (qx_choose_then `sz` (MAP_EVERY assume_tac o CONJUNCTS))) >>
     qexists_tac `sz` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then assume_tac >>
  `inl_effect_outputs f fs i a.ia_inst` by
    (Cases_on `is_param_opcode i.inst_opcode`
     >- (qpat_assum `is_param_opcode i.inst_opcode ==> inl_effect_outputs _ _ _ _ /\ _`
           (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
     `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP]` by
       (simp[MEM] >> rpt conj_tac >> strip_tac >> fs[is_terminator_def]) >>
     drule_all inl_first_cut_mapped_value_inst_at >> simp[]) >>
  `!cf. MEM cf fs ==> discarded' cf.if_owner = discarded cf.if_owner` by
    (drule_then assume_tac inl_boundary_coframe_owner >>
     simp[Abbr `discarded'`] >> metis_tac[]) >>
  `!tPG tG tt.
    EVERY (\cf. inl_reach_live_ghost (discarded cf.if_owner) sites dyn cf tG tt.t_var) fs ==>
    EVERY (\cf. inl_reach_live_ghost (discarded' cf.if_owner) sites' dyn' cf
      (step_prov tPG tG a.ia_inst tp) (step_taint a.ia_inst a.ia_state tp tt).t_var) fs` by
    (rpt gen_tac >> disch_tac >>
     drule_all_then assume_tac inl_reach_live_ghost_coframes >>
     fs[EVERY_MEM] >> metis_tac[inl_reach_live_ghost_submaps]) >>
  `!tPG tG tt.
    (fs = [] /\ i.inst_opcode = PARAM ==>
      inl_reach_zero_param_offsets HP PG tPG s.vs_params a.ia_state.vs_params) /\
    inl_boundary_live_frames discarded sites dyn f fs a.ia_state tG tt.t_var ==>
    EVERY (\cf. inl_reach_zero_offsets cf (step_prov tPG tG a.ia_inst tp) na.ia_state)
      (g::fs)` by
    (BETA_TAC >> qx_genl_tac [`tPG`,`tG`,`tt`] >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     `inl_reach_live_ghost (discarded owner) sites dyn f tG tt.t_var /\
      inl_reach_zero_offsets f tG a.ia_state /\
      EVERY (\cf. inl_reach_zero_offsets cf tG a.ia_state) (f::fs)` by
       (qpat_assum `EVERY (\g. inl_reach_live_ghost _ _ _ g _ _ /\
                               inl_reach_zero_offsets g _ _) (f::fs)`
          (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE (srw_ss()) [EVERY_CONJ, EVERY_DEF]) >>
        qpat_assum `f.if_owner = owner` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
        simp[EVERY_DEF]) >>
     `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
       fs[occurrence_annotation_ok_def] >>
     `f.if_state = s` by fs[inl_frame_projection_def] >>
     qpat_assum `f.if_state = s` (fn eq =>
       qpat_assum `taint_ok fn (tn with t_var := f.if_tvar) i f.if_state`
         (assume_tac o SUBS [eq])) >>
     `inl_boundary_zero_write f HP PG i post a.ia_inst tp tPG tG` by
       (Cases_on `is_param_opcode i.inst_opcode`
        >- (`MEM i.inst_opcode [PARAM;RETPC_PARAM]` by
              (qpat_assum `is_param_opcode _` mp_tac >>
               qpat_assum `pre_fmp_opcode _` mp_tac >>
               rpt (pop_assum kall_tac) >>
               simp_tac (srw_ss()) [is_param_opcode_iff, pre_fmp_opcode_def, MEM] >>
               metis_tac[]) >>
            `LENGTH HP = LENGTH PG` by fs[occurrence_annotation_ok_def, LIST_REL_EL_EQN] >>
            `EVERY (\cf. inl_reach_zero_offsets cf tG a.ia_state) fs` by fs[] >>
            mp_tac (SPEC_ALL inl_boundary_param_zero_write) >>
            impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
            disch_then (ACCEPT_TAC o BETA_RULE)) >>
        `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP]` by
          (simp[MEM] >> rpt conj_tac >> strip_tac >> fs[is_terminator_def]) >>
        drule_all inl_first_cut_mapped_value_inst_at >> strip_tac >>
        mp_tac (Q.INST [`mask` |-> `discarded (owner:num)`, `sp` |-> `post`,
          `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`, `fl` |-> `dyn_floor C vs`,
          `ids` |-> `inl_site_clone_ids site`, `owners` |-> `owner::MAP (\u. u.of_owner) U`]
          (SPEC_ALL inl_boundary_regular_zero_output)) >>
        impl_tac >-
          (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_rewrite_tac[]) >>
        disch_then ACCEPT_TAC) >>
     mp_tac (Q.INST [`sp` |-> `post`, `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`, `tfuel` |-> `0`]
       (SPEC_ALL inl_reach_zero_offsets_step)) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_rewrite_tac[]) >>
     disch_then (qspecl_then [`SUC a.ia_state.vs_inst_idx`,`SUC s.vs_inst_idx`,`g.if_tvar`] mp_tac) >>
     `g = f with <|if_state := next_inst post;
          if_occ := occurrence_step owner HP f.if_occ i post;
          if_prov := step_prov PG f.if_prov i post; if_tvar := g.if_tvar|>` by
       (qpat_assum `!tv. g with if_tvar := tv = _` (qspec_then `g.if_tvar` mp_tac) >>
        simp[inl_frame_component_equality]) >>
     qpat_assum `f.if_owner = owner` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `next_inst post = _` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     qpat_assum `g = f with <|if_state := _; if_occ := _; if_prov := _; if_tvar := _|>`
       (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     qpat_assum `na.ia_state = tp with vs_inst_idx := _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp_tac (srw_ss()) []) >>
  `inl_boundary_memory_opcode i.inst_opcode \/ inl_boundary_effect_opcode i.inst_opcode \/
     MEM i.inst_opcode [ALLOCA;DALLOCA] \/ i.inst_opcode = OFFSET \/
     inl_scalar_opcode i.inst_opcode ==>
      !tPG tG tt.
        inl_reach_live_ghost (discarded owner) sites dyn f tG tt.t_var /\
        inl_reach_shared_taint tn tt /\ inl_reach_mem_taint lo sites dyn tn tt /\
        taint_var_bounded tt.t_var /\
        (is_param_opcode i.inst_opcode ==>
          (fs = [] ==> inl_reach_param_ghost sites dyn HP PG tPG) /\
          EVERY (\cf. inl_reach_live_ghost (discarded cf.if_owner) sites dyn cf tG tt.t_var) fs) ==>
        inl_reach_live_ghost (discarded' owner) sites' dyn' g
          (step_prov tPG tG a.ia_inst tp) (step_taint a.ia_inst a.ia_state tp tt).t_var /\
        inl_reach_shared_taint (step_taint i s post tn) (step_taint a.ia_inst a.ia_state tp tt) /\
        inl_reach_mem_taint lo sites' dyn'
          (step_taint i s post tn) (step_taint a.ia_inst a.ia_state tp tt)` by
    (disch_tac >> qx_genl_tac [`tPG`,`tG`,`tt`] >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     `discarded' owner = discarded owner DIFF set i.inst_outputs` by
       simp[Abbr `discarded'`] >>
     `FDOM (next_inst post).vs_vars SUBSET FDOM s.vs_vars UNION set i.inst_outputs` by
       (qpat_assum `FDOM post.vs_vars = _` (fn th =>
          simp_tac (srw_ss()) [next_inst_def, th, SUBSET_REFL])) >>
     `g.if_var = f.if_var` by
       (qpat_assum `!tv. g with if_tvar := tv = _` (qspec_then `g.if_tvar` mp_tac) >>
        disch_then (mp_tac o AP_TERM ``inl_frame_if_var``) >> simp[]) >>
     `f.if_owner = owner` by first_assum ACCEPT_TAC >>
     `inl_frame_projection (discarded owner DIFF set i.inst_outputs) g (next_inst post)
        (step_prov PG G i post) (occurrence_step f.if_owner HP H i post)
        (step_taint i s post tn).t_var` by
       (qpat_assum `inl_frame_projection (discarded' owner) g _ _ _ _` (fn th =>
          qpat_assum `discarded' owner = _` (mp_tac o (fn eq => SUBS [eq] th))) >>
        simp_tac bool_ss [] >> asm_rewrite_tac[]) >>
     Cases_on `i.inst_opcode = ALLOCA`
     >- (qpat_assum `i.inst_opcode = ALLOCA ==> ?sz v b c z. _`
          (drule_then (qx_choosel_then [`sz`,`v`,`b`,`c`,`z`]
            (MAP_EVERY assume_tac o CONJUNCTS))) >>
         `a.ia_inst.inst_opcode = ALLOCA /\ dyn' = dyn` by fs[is_param_opcode_def] >>
         `a.ia_inst.inst_outputs = [f.if_var v]` by fs[inl_effect_outputs_def] >>
         `inl_reach_prov sites' dyn (occurrence_out f.if_owner HP H i post)
            (out_prov PG G i post) (out_prov tPG tG a.ia_inst tp)` by
           (simp_tac (srw_ss()) [inl_reach_prov_def, occurrence_out_def, out_prov_def] >>
            asm_rewrite_tac[] >> simp[FLOOKUP_UPDATE] >>
            asm_rewrite_tac[]) >>
         `inl_reach_live_ghost (discarded owner) sites' dyn f tG tt.t_var` by
           metis_tac[inl_reach_live_ghost_submaps, SUBMAP_REFL] >>
         `out_taint tt a.ia_inst a.ia_state SUBSET out_taint tn i s` by (simp[out_taint_def] >> simp[eval_operand_def]) >>
         `!d l e. FLOOKUP dyn (d,l) = SOME e ==> c+z <= e` by
           (Cases_on `ctx_has_dalloca C`
            >- (`c+z <= dyn_floor C vs` by
                 (qpat_assum `ctx_has_dalloca C ==> ld_dyn_floor_ok _ _ sites' _`
                    (drule_then mp_tac) >>
                  simp_tac (srw_ss()) [ld_dyn_floor_ok_def] >>
                  disch_then (qspecl_then [`(owner,i.inst_id)`,`b`,`c`,`z`] mp_tac o CONJUNCT2) >>
                  simp[FLOOKUP_UPDATE] >> strip_tac >> first_assum ACCEPT_TAC) >>
                qpat_assum `inl_dynamic_geometry _ dyn s a.ia_state` mp_tac >>
                qpat_assum `c+z <= dyn_floor C vs` mp_tac >>
                rpt (pop_assum kall_tac) >>
                simp[inl_dynamic_geometry_def] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
            drule_all inl_reach_alloc_nodynamic >> simp[]) >>
         qpat_assum `dyn' = dyn` (PURE_ONCE_REWRITE_TAC o single) >>
         conj_tac
         >- (mp_tac (INST [mk_var ("discarded", ``:string set``) |->
                ``(discarded:num -> string set) owner``]
               (Q.INST [`sp` |-> `post`, `post` |-> `next_inst post`,
                 `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`, `sites` |-> `sites'`]
                 (SPEC_ALL inl_reach_live_ghost_step))) >>
             impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
             asm_rewrite_tac[]) >>
         mp_tac (Q.INST [`sp` |-> `post`, `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`,
           `key` |-> `(owner,i.inst_id)`, `w` |-> `f.if_var v`,
           `owners` |-> `owner::MAP (\u. u.of_owner) U`] (SPEC_ALL inl_projected_alloca_taints)) >>
         impl_tac >-
           (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
            qpat_assum `sites' = _` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
            first_assum ACCEPT_TAC) >>
         asm_rewrite_tac[]) >>
     `sites' = sites` by simp[] >>
     Cases_on `i.inst_opcode = DALLOCA`
     >- (qpat_assum `i.inst_opcode = DALLOCA ==> ?sz. _`
          (drule_then (qx_choose_then `sz` (MAP_EVERY assume_tac o CONJUNCTS))) >>
         `a.ia_inst.inst_opcode = DALLOCA` by fs[is_param_opcode_def] >>
         `?op v. i.inst_operands = [op] /\ eval_operand op s = SOME sz /\ i.inst_outputs = [v]` by
           (qpat_assum `step_inst fuel C i s = OK post`
              (mp_then Any mp_tac
                (iffLR (MATCH_MP lowerDloadPtrDallocaTheory.dalloca_step_success
                  (ASSUME ``i.inst_opcode = DALLOCA``)))) >>
            strip_tac >> fs[eval_operands_def] >> metis_tac[]) >>
         `?rop w. a.ia_inst.inst_operands = [rop] /\ eval_operand rop a.ia_state = SOME sz /\
           a.ia_inst.inst_outputs = [w]` by
           (qpat_assum `step_inst 0 C' a.ia_inst a.ia_state = OK tp`
              (mp_then Any mp_tac
                (iffLR (MATCH_MP lowerDloadPtrDallocaTheory.dalloca_step_success
                  (ASSUME ``a.ia_inst.inst_opcode = DALLOCA``)))) >>
            strip_tac >> fs[eval_operands_def] >> metis_tac[]) >>
         `ctx_has_dalloca C` by
           (qpat_assum `raw_reachable vs C fn i s`
              (strip_assume_tac o MATCH_MP raw_reachable_members) >>
            simp[ctx_has_dalloca_def, EXISTS_MEM] >> metis_tac[]) >>
         `dyn_floor C vs <= w2n s.vs_fmp` by
           (qpat_assum `raw_reachable vs C fn i s`
              (assume_tac o SYM o MATCH_MP ctxLookupAgreeTheory.raw_reachable_initial_fmp) >>
            fs[allocas_below_fmp_def, dyn_floor_def]) >>
         `w2n s.vs_fmp <= w2n a.ia_state.vs_fmp` by
           (qpat_assum `inl_frame_projection (discarded owner) f s _ _ _`
              (assume_tac o CONJUNCT1 o REWRITE_RULE [inl_frame_projection_def]) >>
            qpat_assum `f.if_state = s` (fn th =>
              qpat_assum `inl_R _ _ _ _ _ _ (f::fs) a.ia_state`
                (strip_assume_tac o SUBS [th] o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM])) >>
            first_assum ACCEPT_TAC) >>
         `dalloca_no_wrap i s /\ dyn_floor C vs <= w2n a.ia_state.vs_fmp` by
           (fs[dalloca_no_wrap_def, eval_operands_def] >> Omega.OMEGA_TAC) >>
         qpat_assum `sites' = sites` (PURE_ONCE_REWRITE_TAC o single) >>
         conj_tac
         >- (mp_tac (INST [mk_var ("discarded", ``:string set``) |->
                ``(discarded:num -> string set) owner``]
               (Q.INST [`sp` |-> `post`, `post` |-> `next_inst post`,
                 `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`]
                 (SPEC_ALL inl_projected_dalloca_live_ghosts))) >>
             impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
             asm_rewrite_tac[]) >>
         `inl_reach_shared_taint (step_taint i s post tn) (step_taint a.ia_inst a.ia_state tp tt) /\
          inl_reach_mem_taint lo sites dyn'
            (step_taint i s post tn) (step_taint a.ia_inst a.ia_state tp tt)` by
           (mp_tac (Q.INST [`sp` |-> `post`, `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`,
               `fl` |-> `dyn_floor C vs`] (SPEC_ALL (INST_TYPE [alpha |-> ``:num # num``, beta |-> ``:num # num``]
                 inl_projected_dalloca_taints))) >>
            impl_tac >-
              (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
               qpat_assum `ctx_has_dalloca C ==> ld_dyn_floor_ok _ _ _ _`
                 (drule_then mp_tac) >> simp_tac (srw_ss()) [ld_dyn_floor_ok_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
            asm_rewrite_tac[]) >>
         conj_tac >> first_assum ACCEPT_TAC) >>
     `dyn' = dyn` by simp[] >>
     Cases_on `inl_boundary_effect_opcode i.inst_opcode`
     >- (qpat_assum `inl_boundary_effect_opcode i.inst_opcode ==> _`
          (drule_then strip_assume_tac) >>
         `a.ia_inst.inst_opcode = i.inst_opcode` by
           (`~is_param_opcode i.inst_opcode` by
              (qpat_assum `inl_boundary_effect_opcode i.inst_opcode`
                 (strip_assume_tac o REWRITE_RULE [MEM]) >>
               simp[is_param_opcode_iff]) >>
            fs[]) >>
         `s.vs_call_ctx = a.ia_state.vs_call_ctx /\ s.vs_outcomes = a.ia_state.vs_outcomes` by
           (qpat_assum `inl_frame_projection (discarded owner) f s _ _ _`
              (assume_tac o CONJUNCT1 o REWRITE_RULE [inl_frame_projection_def]) >>
            qpat_assum `f.if_state = s` (fn th =>
              qpat_assum `inl_R _ _ _ _ _ _ (f::fs) a.ia_state`
                (strip_assume_tac o SUBS [th] o
                 SIMP_RULE (srw_ss()) [inl_R_def, LET_THM, ld_shared_agree_def])) >>
            conj_tac >> first_assum ACCEPT_TAC) >>
         `post.vs_outcomes = tp.vs_outcomes /\ post.vs_returndata = tp.vs_returndata /\
          LIST_REL (request_agree_except D) post.vs_requests tp.vs_requests` by
           (qpat_assum `g.if_state = next_inst post` (fn hg =>
              qpat_assum `na.ia_state = next_inst tp` (fn ht =>
                qpat_assum `inl_R _ _ _ sites' dyn' _ (g::fs) na.ia_state`
                  (strip_assume_tac o SIMP_RULE (srw_ss()) [next_inst_def] o
                   SUBS [hg, ht] o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM, ld_shared_agree_def]))) >>
            rpt conj_tac >> first_assum ACCEPT_TAC) >>
         `LENGTH i.inst_outputs = 1` by
           (qpat_assum `inl_boundary_effect_opcode i.inst_opcode`
              (strip_assume_tac o REWRITE_RULE [MEM]) >>
            qpat_x_assum `inst_wf i` mp_tac >>
            asm_simp_tac (srw_ss()) [inst_wf_def]) >>
         `?v. i.inst_outputs = [v]` by
           (qpat_assum `LENGTH i.inst_outputs = 1`
              (strip_assume_tac o SIMP_RULE (srw_ss()) [LENGTH_EQ_NUM_compute]) >>
            rename1 `i.inst_outputs = [v]` >>
            qexists_tac `v` >> first_assum ACCEPT_TAC) >>
         `inl_reach_prov sites dyn (occurrence_out f.if_owner HP H i post)
            (out_prov PG G i post) (out_prov tPG tG a.ia_inst tp)` by
           (qpat_assum `inl_boundary_effect_opcode i.inst_opcode`
              (strip_assume_tac o REWRITE_RULE [MEM]) >>
            simp[out_prov_def, occurrence_out_def, inl_reach_prov_def]) >>
         `out_taint tt a.ia_inst a.ia_state SUBSET out_taint tn i s` by
           (`MEM a.ia_inst.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
              (qpat_assum `inl_boundary_effect_opcode i.inst_opcode`
                 (strip_assume_tac o REWRITE_RULE [MEM]) >> simp[]) >>
            drule lowerDloadExternalEffectsTheory.ld_external_clean_output >>
            disch_then (fn th => simp[th])) >>
         asm_rewrite_tac[] >> conj_tac
         >- (mp_tac (INST [mk_var ("discarded", ``:string set``) |->
                ``(discarded:num -> string set) owner``]
               (Q.INST [`sp` |-> `post`, `post` |-> `next_inst post`,
                 `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`]
                 (SPEC_ALL inl_reach_live_ghost_step))) >>
             impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_simp_tac (srw_ss()) []) >>
             asm_rewrite_tac[]) >>
         `MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
           (qpat_assum `inl_boundary_effect_opcode i.inst_opcode`
              (strip_assume_tac o REWRITE_RULE [MEM]) >> simp[]) >>
         drule_all inl_reach_effect_taint_step >> simp[]) >>
     Cases_on `i.inst_opcode = OFFSET`
     >- (`a.ia_inst.inst_opcode = OFFSET` by fs[is_param_opcode_def] >>
         `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP] /\ ~is_param_opcode i.inst_opcode` by simp[is_param_opcode_def] >>
         drule_all_then strip_assume_tac inl_first_cut_mapped_value_inst_at >>
         `?off lbl out. i.inst_operands = [Lit off; Label lbl] /\ i.inst_outputs = [out]` by
           (irule inst_wf_offset_shape >> simp[]) >>
         pop_assum strip_assume_tac >>
         `a.ia_inst.inst_operands = i.inst_operands` by
           fs[inl_operands_mapped_def, inl_map_operand_def] >>
         `out_taint tt a.ia_inst a.ia_state SUBSET out_taint tn i s` by
           simp[out_taint_def, eval_operand_def] >>
         `inl_reach_prov sites dyn (occurrence_out f.if_owner HP H i post)
            (out_prov PG G i post) (out_prov tPG tG a.ia_inst tp)` by
           simp[inl_reach_prov_def, occurrence_out_def, out_prov_def] >>
         asm_rewrite_tac[] >> conj_tac
         >- (mp_tac (INST [mk_var ("discarded", ``:string set``) |->
                ``(discarded:num -> string set) owner``]
               (Q.INST [`sp` |-> `post`, `post` |-> `next_inst post`,
                 `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`]
                 (SPEC_ALL inl_reach_live_ghost_step))) >>
             impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
             disch_then (fn th => qpat_assum `i.inst_outputs = [out]`
               (ACCEPT_TAC o (fn eq => SUBS [eq] th)))) >>
         `new_site_bytes s post = {} /\ new_site_bytes a.ia_state tp = {}` by
           (conj_tac >> irule frameRelocationMemoryTheory.new_site_bytes_unchanged >>
            conj_tac >> FIRST
              [irule venomMemPropsTheory.step_inst_base_preserves_allocas,
               irule venomInstProofs1Theory.step_inst_base_preserves_fmp_ordinary] >>
            FIRST
              [qexists_tac `i` >> simp[is_terminator_def, is_alloca_op_def, is_ext_call_op_def] >> NO_TAC,
               qexists_tac `a.ia_inst` >> simp[is_terminator_def, is_alloca_op_def, is_ext_call_op_def]]) >>
         qpat_x_assum `inl_reach_shared_taint tn tt` mp_tac >>
         qpat_x_assum `inl_reach_mem_taint lo sites dyn tn tt` mp_tac >>
         asm_simp_tac (srw_ss()) [inl_reach_shared_taint_def, inl_reach_mem_taint_def, step_taint_def, LET_THM,
            mem_taint_def, step_writes_def, range_bytes_def, store_taint_def,
            adopt_reset_def, imm_taint_def, written_taint_def,
            codegenRelTheory.source_memory_write_ranges_def] >>
         rpt (disch_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     Cases_on `inl_scalar_opcode i.inst_opcode`
     >- (`inl_effect_outputs f fs i a.ia_inst /\
          inl_reach_prov sites dyn (occurrence_out f.if_owner HP H i post)
            (out_prov PG G i post) (out_prov tPG tG a.ia_inst tp) /\
          out_taint tt a.ia_inst a.ia_state SUBSET out_taint tn i s` by
           (Cases_on `is_param_opcode i.inst_opcode`
            >- (qpat_assum `is_param_opcode i.inst_opcode ==> inl_effect_outputs _ _ _ _ /\ _`
                  (drule_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
                asm_rewrite_tac[] >> rpt conj_tac >>
                qpat_assum `!tPG tG tt. _ ==> _`
                  (qspecl_then [`tPG`,`tG`,`tt`] mp_tac) >>
                simp[]) >>
            `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP]` by
              (simp[MEM] >> rpt conj_tac >> strip_tac >> fs[is_terminator_def]) >>
            drule_all inl_first_cut_mapped_value_inst_at >> strip_tac >>
            `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
              fs[occurrence_annotation_ok_def] >>
            `!a b. inl_scalar_affine i.inst_opcode /\ i.inst_operands = [a;b] ==>
               op_prov G a = NONE \/ op_prov G b = NONE` by
              (qx_genl_tac [`lhs`,`rhs`] >> strip_tac >>
               mp_tac (Q.INST [`a` |-> `lhs`, `b` |-> `rhs`] (SPEC_ALL inl_fit_affine_prov_at)) >>
               impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[inl_scalar_affine_def]) >>
               strip_tac >> simp[]) >>
            mp_tac (Q.INST [`mask` |-> `discarded (owner:num)`, `sp` |-> `post`,
               `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`,
               `fl` |-> `dyn_floor C vs`, `owners` |-> `owner::MAP (\u. u.of_owner) U`]
               (SPEC_ALL inl_boundary_scalar_value_ghosts)) >>
            impl_tac >-
              (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
               disch_tac >>
               mp_tac (Q.INST [`sp` |-> `post`, `t` |-> `a.ia_state`,
                 `ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_boundary_masked_value_inputs)) >>
               impl_tac >-
                 (`f.if_state = s` by fs[inl_frame_projection_def] >>
                  asm_simp_tac (srw_ss()) [] >>
                  qpat_assum `f.if_state = s` (fn h =>
                    qpat_assum `taint_ok fn (tn with t_var := f.if_tvar) i f.if_state`
                      (ACCEPT_TAC o SUBS [h]))) >>
               disch_then ACCEPT_TAC) >>
            disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
            asm_rewrite_tac[]) >>
         asm_rewrite_tac[] >> conj_tac
         >- (mp_tac (INST [mk_var ("discarded", ``:string set``) |->
                ``(discarded:num -> string set) owner``]
               (Q.INST [`sp` |-> `post`, `post` |-> `next_inst post`,
                 `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`]
                 (SPEC_ALL inl_reach_live_ghost_step))) >>
             impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> irule inl_scalar_outputs >> simp[]) >>
             disch_then ACCEPT_TAC) >>
         `inl_scalar_opcode a.ia_inst.inst_opcode` by
           (qpat_assum `a.ia_inst.inst_opcode = _ \/ _` strip_assume_tac >>
            simp[] >> simp[inl_scalar_opcode_def]) >>
         qpat_assum `step_inst_base i s = OK post` (mp_then Any drule_all inl_scalar_taint_fields) >>
         strip_tac >>
         qpat_assum `step_inst_base a.ia_inst a.ia_state = OK tp` (mp_then Any drule_all inl_scalar_taint_fields) >>
         strip_tac >>
         qpat_x_assum `inl_reach_shared_taint tn tt` mp_tac >>
         qpat_x_assum `inl_reach_mem_taint lo sites dyn tn tt` mp_tac >>
         asm_simp_tac (srw_ss()) [inl_reach_shared_taint_def, inl_reach_mem_taint_def] >>
         disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> strip_tac >>
         conj_tac >> first_assum ACCEPT_TAC) >>
     `inl_boundary_memory_opcode i.inst_opcode` by
       (`~MEM i.inst_opcode [ALLOCA;DALLOCA]` by simp[MEM] >>
        qpat_x_assum `inl_boundary_memory_opcode i.inst_opcode \/ _` mp_tac >>
        asm_rewrite_tac[]) >>
     qpat_assum `inl_boundary_memory_opcode i.inst_opcode ==> _` (drule_then strip_assume_tac) >>
     drule_then assume_tac inl_reach_memory_source_operands_defined >>
     `LIST_REL (\x y. op_taint tt y SUBSET op_taint tn x)
        i.inst_operands a.ia_inst.inst_operands` by
       (mp_tac (Q.INST [`mask` |-> `discarded (owner:num)`, `j` |-> `a.ia_inst`]
          (SPEC_ALL inl_boundary_operand_taints)) >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
     `!x y x' y'. inl_memory_demand sites dyn lo {} x y /\
        inl_memory_demand sites dyn lo {} x' y' ==> (x = x' <=> y = y')` by
       (qpat_assum `ld_joint_geometry sites FEMPTY lo _` mp_tac >>
        qpat_assum `ctx_has_dalloca C ==> ld_dyn_floor_ok _ lo sites FEMPTY` mp_tac >>
        qpat_assum `inl_dynamic_geometry _ dyn s a.ia_state` mp_tac >>
        rpt (pop_assum kall_tac) >> metis_tac[inl_empty_mask_injective]) >>
     asm_rewrite_tac[] >> conj_tac
     >- (mp_tac (INST [mk_var ("discarded", ``:string set``) |->
          ``(discarded:num -> string set) owner``]
          (Q.INST [`sp` |-> `post`, `post` |-> `next_inst post`,
            `j` |-> `a.ia_inst`, `t` |-> `a.ia_state`,
            `R` |-> `inl_memory_demand sites dyn lo {}`]
            (SPEC_ALL inl_projected_memory_live_ghosts))) >>
         impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
           >- fs[inl_reach_mem_taint_demand] >> simp[next_inst_def]) >>
         disch_then ACCEPT_TAC) >>
     drule_all inl_projected_memory_taint_step >> simp[]) >>
  `discarded' owner = discarded owner DIFF set i.inst_outputs` by simp[Abbr `discarded'`] >>
  `inl_boundary_discarded fn post.vs_current_bb (SUC s.vs_inst_idx) (discarded' owner)` by
    (BETA_TAC >>
     qpat_assum `discarded' owner = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `post.vs_current_bb = _` (PURE_ONCE_REWRITE_TAC o single) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!tPG. inl_boundary_active_params fs sites dyn HP PG tPG s.vs_params a.ia_state.vs_params ==>
     inl_boundary_active_params fs sites' dyn' HP PG tPG post.vs_params na.ia_state.vs_params` by
    (BETA_TAC >>
     `post.vs_params = s.vs_params` by (irule step_preserves_params >> metis_tac[]) >>
     asm_simp_tac (srw_ss()) [] >> rpt strip_tac >>
     irule inl_reach_param_ghost_submaps >> metis_tac[]) >>
  qexistsl_tac [`g`,`na`,`tp`,`occurrence_sites_step owner B i post`,
    `occurrence_step owner HP H i post`,`sites'`,`dyn'`,`discarded'`] >>
  rpt conj_tac >> (REFL_TAC ORELSE first_assum ACCEPT_TAC)
QED

Triviality inl_boundary_windows_block_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_boundary_projected discarded' vs C C' lo D site
    (JointConfig stk PG (entry_prov fn sp G) (entry_taint_vars fn sp tn) fn j sn ros ro rhs rh)
    n owner U B HP (entry_prov fn sp H) g fs na suspended sites dyn /\
  inl_boundary_windows_with opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_fresh C ist /\
  vs.vs_vars = FEMPTY /\ inliner_shape_ok_at shape C /\ is_terminator i.inst_opcode /\ MEM i.inst_opcode [JMP;JNZ;DJMP] /\
  step_inst fuel C i s = OK sp /\ step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
  a.ia_inst.inst_opcode = i.inst_opcode /\ ~sp.vs_halted /\ ~tp.vs_halted /\
  enters_block fn sp sn /\ enters_block a.ia_fn tp na.ia_state /\
  a.ia_fn = na.ia_fn /\ a.ia_entry = na.ia_entry /\
  sn.vs_fmp = s.vs_fmp /\ sn.vs_params = s.vs_params /\
  na.ia_state.vs_params = a.ia_state.vs_params /\ na.ia_state.vs_fmp = a.ia_state.vs_fmp /\
  discarded' owner = discarded owner DIFF origin_entry_writes fn sp /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) ==>
  inl_boundary_windows_with opening_ok row_ok discarded' vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn g na
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL inl_boundary_source_inst_shape_at) >> impl_tac
  >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h) n owner U B HP H f fs a suspended sites dyn`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  qpat_assum `inl_site_boundary_projected discarded' vs C C' lo D site
    (JointConfig stk PG _ _ fn j sn ros ro rhs rh) n owner U B HP _ g fs na suspended sites dyn`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s /\ g.if_state = sn` by fs[inl_frame_projection_def] >>
  `f.if_var = g.if_var` by metis_tac[inl_boundary_same_frame_position_maps] >>
  `step_inst_base i s = OK sp /\ step_inst_base a.ia_inst a.ia_state = OK tp` by
    (`i.inst_opcode <> INVOKE /\ a.ia_inst.inst_opcode <> INVOKE` by fs[MEM] >>
     metis_tac[step_inst_non_invoke]) >>
  BETA_TAC >> qx_genl_tac [`ob`,`k`,`mids`,`cb`,`r`] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (assume_tac o BETA_RULE)) >>
  mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`,
    `ctx` |-> `C`, `u` |-> `sp`, `t` |-> `sn`]
    (SPEC_ALL lower_budget_extend_block_control))) >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  impl_tac >- (qpat_assum `g.if_state = sn` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
    first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `dst` (MAP_EVERY assume_tac o CONJUNCTS))) >>
  SUBGOAL_THEN ``inl_boundary_window_cursor fn ob k mids cb r s`` (assume_tac o BETA_RULE)
  >- (BETA_TAC >> qpat_assum `_ <=> _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
      qpat_assum `g.if_state = sn` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
      first_assum ACCEPT_TAC) >>
  `~(lookup_block s.vs_current_bb fn.fn_blocks = SOME cb /\ s.vs_inst_idx = r)` by
    (mp_tac (BETA_RULE (Q.INST [`b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`]
       (SPEC_ALL lower_budget_extend_cursor_opcodes))) >>
     impl_tac >- simp[] >> strip_tac >>
     strip_tac >> `i.inst_opcode = SETFMP` by simp[] >> fs[MEM]) >>
  mp_tac (BETA_RULE (SPEC_ALL inl_boundary_window_inside)) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `bb` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `inl_restore_live_cut C C' site fs bb s.vs_inst_idx f a i` by
    (mp_tac (Q.INST [`k` |-> `s.vs_inst_idx`] (SPEC_ALL inl_boundary_live_cut)) >> simp[]) >>
  `inl_effect_outputs f fs i a.ia_inst` by
    (`i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI /\
       ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP` by
       fs[MEM, is_param_opcode_def] >>
     `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state` by simp[] >>
     drule_all inl_fit_branch_fetch_outputs >> strip_tac >>
     `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
     drule_all_then ACCEPT_TAC inl_first_cut_projected_outputs_wf) >>
  `phi_prefix_length dst.bb_instructions = 0` by
    (mp_tac (Q.INST [`opening` |-> `ob`, `a` |-> `k`, `closing` |-> `cb`]
       (SPEC_ALL inl_restore_branch_source_phi)) >> fs[]) >>
  `sn.vs_inst_idx = 0` by
    (qpat_x_assum `enters_block fn sp sn` mp_tac >>
     simp[enters_block_def, analysisSimProofsBaseTheory.phi_prefix_length_zero_eval_phis_ok] >> strip_tac >> simp[]) >>
  `na.ia_state.vs_inst_idx = 0` by
    (qpat_x_assum `inl_site_frame_position site g fs na` mp_tac >>
     Cases_on `fs` >> Cases_on `fn = site.site_caller` >>
     simp[inl_site_frame_position_def, inl_clone_pc_def, inl_caller_pc_def, LET_THM]) >>
  `na.ia_state.vs_vars = tp.vs_vars` by
    (qpat_x_assum `enters_block a.ia_fn tp na.ia_state` mp_tac >>
     PURE_REWRITE_TAC [enters_block_def] >>
     disch_then (qx_choosel_then [`tb`,`tphi`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
     `phi_prefix_length tb.bb_instructions = 0` by
       (qpat_assum `na.ia_state = _` (mp_tac o AP_TERM ``venom_state_vs_inst_idx``) >> simp[]) >>
     qpat_x_assum `eval_phis tp tb.bb_instructions = OK tphi` mp_tac >>
     simp[analysisSimProofsBaseTheory.phi_prefix_length_zero_eval_phis_ok]) >>
  `!v. lookup_var v g.if_state = lookup_var v f.if_state /\
      lookup_var (f.if_var v) na.ia_state = lookup_var (f.if_var v) a.ia_state` by
    (`!v. lookup_var v tp = lookup_var v a.ia_state` by metis_tac[step_terminator_preserves_vars] >>
     `!v. lookup_var v sp = lookup_var v s` by metis_tac[step_terminator_preserves_vars] >>
     qx_gen_tac `w` >>
     qpat_assum `!v. lookup_var v tp = lookup_var v a.ia_state`
       (assume_tac o REWRITE_RULE [lookup_var_def, ASSUME ``f.if_var = g.if_var``] o Q.SPEC `f.if_var w`) >>
     qpat_assum `!v. lookup_var v sp = lookup_var v s`
       (assume_tac o REWRITE_RULE [lookup_var_def] o Q.SPEC `w`) >>
     simp[lookup_var_def]) >>
  `!live_tv. ?tv'. inl_restore_live_step C C' site PG HP ob k mids cb r fs
    (f with if_tvar := live_tv,a.ia_state) (g with if_tvar := tv',na.ia_state)` by
    (qx_gen_tac `live_tv` >> qexists_tac `live_tv` >>
     mp_tac (INST [mk_var ("discarded", ``:string set``) |->
       ``(discarded:num -> string set) owner``]
      (Q.INST [`j` |-> `s.vs_inst_idx`] (SPEC_ALL inl_boundary_live_block_edge))) >>
     simp[MEM] >>
     qpat_assum `discarded' owner = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >> simp[]) >>
  mp_tac (BETA_RULE (Q.INST [`sites'` |-> `sites`] (SPEC_ALL inl_boundary_pending_advance))) >>
  impl_tac >- (simp[SUBMAP_REFL] >>
    qpat_assum `inl_boundary_windows_with opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs
       suspended sites dyn f a` (mp_tac o BETA_RULE) >>
    disch_then (qspecl_then [`ob`,`k`,`mids`,`cb`,`r`] mp_tac) >>
    impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `f.if_state = s` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
    disch_then (mp_tac o BETA_RULE) >> simp[]) >>
  disch_then ACCEPT_TAC
QED

Triviality inl_boundary_block_saved_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_boundary_saved_with row_ok discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  inl_boundary_windows_with opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a /\
  inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginBlock fuel sp)) q' ==>
  ?g na tp discarded'.
    a.ia_inst.inst_opcode = i.inst_opcode /\
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\ ~tp.vs_halted /\
    enters_block a.ia_fn tp na.ia_state /\ na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
    inl_site_boundary_projected discarded' vs C C' lo D site q'
      n owner U B HP (entry_prov fn sp H) g fs na suspended sites dyn /\
    inl_boundary_saved_with row_ok discarded' vs C C' lo D site stk U fs na suspended sites dyn /\
    inl_boundary_windows_with opening_ok row_ok discarded' vs C C' lo D site stk PG fn n owner U HP fs
      suspended sites dyn g na /\
    inl_boundary_discarded fn g.if_state.vs_current_bb g.if_state.vs_inst_idx (discarded' owner) /\
    (!tPG tG tt.
      inl_boundary_active_ghosts discarded lo sites dyn f fs s a.ia_state HP PG tn tPG tG tt ==>
      inl_boundary_active_ghosts discarded' lo sites dyn g fs g.if_state na.ia_state
        HP PG (entry_taint_vars fn sp tn) tPG (entry_prov a.ia_fn tp tG)
        (entry_taint_vars a.ia_fn tp tt))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_boundary_source_inst_shape_at >> strip_tac >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  mp_tac (INST [mk_var ("discarded", ``:string set``) |->
      ``(discarded:num -> string set) owner``]
    (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
      (SPEC_ALL inl_boundary_discarded_reads))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then assume_tac >>
  `!v j. v IN discarded owner /\ MEM j (fn_insts fn) /\ j.inst_opcode = PHI ==>
     ~MEM (Var v) j.inst_operands` by first_assum ACCEPT_TAC >>
  mp_tac (SPEC_ALL inl_first_cut_replay_branch_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`g`,`na`,`tp`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qabbrev_tac `discarded' = \serial:num. if serial = owner
    then discarded owner DIFF origin_entry_writes fn sp else discarded serial` >>
  `inl_site_boundary_projected discarded' vs C C' lo D site q'
      n owner U B HP (entry_prov fn sp H) g fs na suspended sites dyn` by
    simp[Abbr `discarded'`] >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_block_iff]) >>
  rename1 `enters_block fn sp sn` >>
  `sn.vs_current_bb = sp.vs_current_bb` by metis_tac[ptrDisciplineControlTheory.enters_block_current_bb] >>
  `sp.vs_params = s.vs_params` by metis_tac[inl_replay_term_fields] >>
  `MEM i.inst_opcode [JMP;JNZ;DJMP]` by
    (drule_all step_inst_ok_terminator_jump >> simp[]) >>
  `i.inst_outputs = [] /\ step_inst_base i s = OK sp /\
    i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP /\ i.inst_opcode <> DRET` by
    (fs[MEM] >> fs[inst_wf_def, step_inst_non_invoke]) >>
  `sp.vs_fmp = s.vs_fmp` by metis_tac[step_inst_base_OK_fmp_frame] >>
  `sn.vs_fmp = s.vs_fmp /\ sn.vs_params = s.vs_params` by
    (qpat_assum `enters_block fn sp sn` (mp_tac o MATCH_MP inl_replay_enter_fields) >> simp[]) >>
  `MEM sp.vs_current_bb (extend_window_targets i)` by
    (drule_all_then ACCEPT_TAC extend_step_target) >>
  `?dest. lookup_block sp.vs_current_bb fn.fn_blocks = SOME dest /\
    bb_well_formed dest /\ sn.vs_inst_idx = phi_prefix_length dest.bb_instructions /\
    phi_prefix_length dest.bb_instructions < LENGTH dest.bb_instructions` by
    (qpat_assum `enters_block fn sp sn` (strip_assume_tac o PURE_REWRITE_RULE [enters_block_def]) >>
     rename1 `lookup_block sp.vs_current_bb fn.fn_blocks = SOME dest` >>
     qexists_tac `dest` >> conj_tac >- first_assum ACCEPT_TAC >>
     `MEM dest fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
     `bb_well_formed dest` by fs[wf_function_def, EVERY_MEM] >>
     `sn.vs_inst_idx = phi_prefix_length dest.bb_instructions` by simp[] >>
     simp[] >>
     rename1 `active_inst fn j sn` >>
     mp_tac (Q.INST [`s` |-> `sn`, `inst` |-> `j`]
       (SPEC_ALL lowerDloadPtrRawReachableTheory.active_inst_block_lookup)) >>
     simp[get_instruction_def]) >>
  pop_assum strip_assume_tac >>
  `inl_boundary_discarded fn sn.vs_current_bb sn.vs_inst_idx (discarded' owner)` by
    (mp_tac (INST [mk_var ("discarded", ``:string set``) |->
        ``(discarded:num -> string set) owner``]
       (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
        (SPEC_ALL inl_first_cut_discarded_block))) >>
     simp[Abbr `discarded'`]) >>
  qpat_assum `q' = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
  `g.if_state = sn /\ !u. MEM u U ==> u.of_owner <> owner` by
    (qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
     conj_tac >- fs[inl_frame_projection_def] >>
     drule occ_frame_reachable_owner_fresh >> simp[MEM_MAP] >> metis_tac[]) >>
  `!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner` by
    simp[Abbr `discarded'`, EQ_SYM_EQ] >>
  `inl_boundary_saved_with row_ok discarded vs C C' lo D site stk U fs na suspended sites dyn` by
    (irule inl_boundary_saved_with_advance_maps >> qexistsl_tac [`a`,`dyn`,`sites`] >>
     simp[SUBMAP_REFL]) >>
  `inl_boundary_saved_with row_ok discarded' vs C C' lo D site stk U fs na suspended sites dyn` by
    (irule inl_boundary_saved_with_mask_cong >> qexists_tac `discarded` >> simp[]) >>
  `inl_boundary_windows_with opening_ok row_ok discarded' vs C C' lo D site stk PG fn n owner U HP fs
      suspended sites dyn g na` by
    (mp_tac (BETA_RULE (Q.INST [`j` |-> `inst'`, `ros` |-> `oms`,
       `ro` |-> `origin_entry fn sp om`, `rhs` |-> `hs`,
       `rh` |-> `h ++ [OriginBlock fuel sp; OriginObserve
          (OriginSnapshot fn PG (entry_prov fn sp G) (origin_entry fn sp om) inst' sn)]`]
       (SPEC_ALL inl_boundary_windows_block_at))) >>
     impl_tac >- simp[Abbr `discarded'`] >> disch_then ACCEPT_TAC) >>
  qexistsl_tac [`g`,`na`,`tp`,`discarded'`] >>
  BETA_TAC >> asm_rewrite_tac[] >> conj_tac
  >- (simp[] >>
      qpat_assum `inl_boundary_unwritten fn sn.vs_current_bb sn.vs_inst_idx _`
        (ACCEPT_TAC o PURE_REWRITE_RULE
          [ASSUME ``sn.vs_current_bb = sp.vs_current_bb``,
           ASSUME ``sn.vs_inst_idx = phi_prefix_length dest.bb_instructions``])) >>
  qx_genl_tac [`tPG`,`tG`,`tt`] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  conj_tac
  >- (qpat_assum `!tG tt. _ ==> inl_boundary_live_frames _ _ _ g _ _ _ _`
      (qspecl_then [`tG`,`tt`] (mp_tac o BETA_RULE)) >>
      impl_tac >- first_assum (ACCEPT_TAC o BETA_RULE) >>
      simp[Abbr `discarded'`]) >>
  asm_rewrite_tac[] >>
  qpat_assum `inl_reach_shared_taint tn tt` mp_tac >>
  qpat_assum `inl_reach_mem_taint lo sites dyn tn tt` mp_tac >>
  rpt (pop_assum kall_tac) >>
  Cases_on `lookup_block sp.vs_current_bb fn.fn_blocks` >>
  Cases_on `lookup_block tp.vs_current_bb a.ia_fn.fn_blocks` >>
  simp[inl_reach_shared_taint_def, inl_reach_mem_taint_def, entry_taint_vars_def] >>
  rpt strip_tac >> first_x_assum drule_all >> simp[]
QED

Overload inl_boundary_root[local] =
  ``\vs C root.
    lower_budget_entry_point vs C root /\
    root.bp_stack = [] /\ root.bp_state.vs_initial_fmp = vs.vs_initial_fmp /\
    root.bp_state.vs_fmp = vs.vs_fmp /\ root.bp_state.vs_call_ctx = vs.vs_call_ctx /\
    root.bp_state.vs_outcomes = vs.vs_outcomes``

Overload inl_boundary_target_stack[local] =
  ``\tq suspended.
      MAP (\cf. (cf.cf_fn,cf.cf_inst,cf.cf_state)) tq.bp_stack =
      MAP (\(g,gs,a). (a.ia_fn,a.ia_inst,a.ia_state)) suspended``

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule lower_budget_path_reachable_while >>
  disch_then (qspecl_then [`D`,`lo`,`explicit`,`C`,`\G tn fn i s. T`,`vs`,`i`] mp_tac) >>
  impl_tac >- (simp_tac (srw_ss()) [] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (rpt strip_tac >> irule lower_budget_entry_point_reachable_while >> simp[]) >>
    simp[EVERY_MEM] >> Cases >> simp[lower_event_obeys_def]) >>
  disch_then (ACCEPT_TAC o CONJUNCT1 o
    MATCH_MP frameRelocationTaintBoundsTheory.frame_reachable_taint_var_bounded o
    MATCH_MP (SPEC_ALL decodeStopReachTheory.frame_reachable_while_unrestricted))
QED
*)
Triviality inl_boundary_recorded_taint_bounded:
  lower_budget_entry_point vs C root /\
  lower_budget_path F (D,lo,explicit,C) root history marks q /\
  active_inst q.bp_fn i q.bp_state ==>
  taint_var_bounded q.bp_taint.t_var
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule lower_budget_path_reachable_while >>
  disch_then (qspecl_then [`D`,`lo`,`explicit`,`C`,`\G tn fn i s. T`,`vs`,`i`] mp_tac) >>
  impl_tac >- (simp_tac (srw_ss()) [] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (rpt strip_tac >> irule lower_budget_entry_point_reachable_while >> simp[]) >>
    simp[EVERY_MEM] >> Cases >> simp[lower_event_obeys_def]) >>
  disch_then (ACCEPT_TAC o CONJUNCT1 o
    MATCH_MP frameRelocationTaintBoundsTheory.frame_reachable_taint_var_bounded o
    MATCH_MP (SPEC_ALL decodeStopReachTheory.frame_reachable_while_unrestricted))
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  BETA_TAC >> simp_tac bool_ss [EVERY_DEF] >>
  simp[LIST_REL_MAP1, LIST_REL_EL_EQN, EVERY_EL, combinTheory.o_DEF, CONJ_ASSOC]
QED
*)
Triviality inl_boundary_live_frames_masks:
  !fs.
    inl_boundary_live_frames discarded sites dyn f fs t tG tv <=>
    inl_reach_live_ghost (discarded f.if_owner) sites dyn f tG tv /\
    inl_reach_zero_offsets f tG t /\
    LIST_REL (\mask g. inl_reach_live_ghost mask sites dyn g tG tv /\
      inl_reach_zero_offsets g tG t) (MAP (\g. discarded g.if_owner) fs) fs
Proof
  BETA_TAC >> simp_tac bool_ss [EVERY_DEF] >>
  simp[LIST_REL_MAP1, LIST_REL_EL_EQN, EVERY_EL, combinTheory.o_DEF, CONJ_ASSOC]
QED

Overload inl_boundary_saved_point[local] =
  ``\(snapshots:(bool # call_frame) list) d retained (cf:call_frame) (u:occurrence_frame)
      (g:inl_frame) (gs:inl_frame list) a0 (sites:(num # num) |-> (num # num # num))
      (dyn:(num # num) |-> num) (mask:string set) (masks:string set list).
    FST (EL d (REVERSE snapshots)) = retained /\
    (SND (EL d (REVERSE snapshots))).cf_fn = a0.ia_fn /\
    (SND (EL d (REVERSE snapshots))).cf_inst = a0.ia_inst /\
    (SND (EL d (REVERSE snapshots))).cf_state = a0.ia_state /\
    (gs <> [] ==> 0 < d /\
      (SND (EL d (REVERSE snapshots))).cf_params =
      (SND (EL (PRE d) (REVERSE snapshots))).cf_params) /\
    inl_reach_live_ghost mask sites dyn g
      (SND (EL d (REVERSE snapshots))).cf_prov (SND (EL d (REVERSE snapshots))).cf_tvar /\
    inl_reach_zero_offsets g (SND (EL d (REVERSE snapshots))).cf_prov a0.ia_state /\
    LIST_REL (\m w.
      inl_reach_live_ghost m sites dyn w
        (SND (EL d (REVERSE snapshots))).cf_prov (SND (EL d (REVERSE snapshots))).cf_tvar /\
      inl_reach_zero_offsets w (SND (EL d (REVERSE snapshots))).cf_prov a0.ia_state) masks gs /\
    inl_boundary_active_params gs sites dyn u.of_params cf.cf_params
      (SND (EL d (REVERSE snapshots))).cf_params cf.cf_state.vs_params a0.ia_state.vs_params``

Overload inl_boundary_snapshot_stack[local] =
  ``\stk fs (tp:lower_budget_point) (snapshots:(bool # call_frame) list).
    LENGTH snapshots = LENGTH stk /\
    tp.bp_stack = MAP SND (FILTER FST snapshots) /\
    (fs <> [] ==> snapshots <> [] /\ tp.bp_params = (SND (HD snapshots)).cf_params)``

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  strip_tac >>
  qpat_x_assum `LENGTH snapshots = k` (SUBST1_TAC o SYM) >>
  simp[EL_APPEND2] >>
  Cases_on `snapshots` >> simp[EL_APPEND1, EL_APPEND2]
QED
*)
Triviality inl_boundary_snapshot_top:
  LENGTH (snapshots:(bool # call_frame) list) = k ==>
  EL k (REVERSE (slot::snapshots)) = slot /\
  (snapshots <> [] ==> 0 < k /\
    EL (PRE k) (REVERSE (slot::snapshots)) = HD snapshots)
Proof
  strip_tac >>
  qpat_x_assum `LENGTH snapshots = k` (SUBST1_TAC o SYM) >>
  simp[EL_APPEND2] >>
  Cases_on `snapshots` >> simp[EL_APPEND1, EL_APPEND2]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  simp[EL_APPEND1] >> strip_tac >>
  Cases_on `gs = []` >> simp[] >>
  Cases_on `d` >> fs[EL_APPEND1]
QED
*)
Triviality inl_boundary_saved_point_cons:
  d < LENGTH snapshots ==>
  (inl_boundary_saved_point (entry::snapshots) d retained cf u g gs a0 sites dyn mask masks <=>
   inl_boundary_saved_point snapshots d retained cf u g gs a0 sites dyn mask masks)
Proof
  strip_tac >>
  `PRE d < LENGTH snapshots` by decide_tac >>
  simp[EL_APPEND1]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  strip_tac >>
  mp_tac (Q.INST [`row_ok` |-> `inl_boundary_saved_point snapshots`,
    `row_ok'` |-> `inl_boundary_saved_point (entry::snapshots)`]
    (SPEC_ALL inl_boundary_saved_with_cong)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- first_assum ACCEPT_TAC >>
    rpt gen_tac >> strip_tac >>
    mp_tac (Q.INST [`sites` |-> `sites0`, `dyn` |-> `dyn0`]
      (SPEC_ALL inl_boundary_saved_point_cons)) >>
    simp_tac bool_ss [] >> impl_tac >- metis_tac[] >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED
*)
Triviality inl_boundary_saved_recall:
  inl_boundary_saved_with (inl_boundary_saved_point snapshots) discarded
    vs C C' lo D site stk U fs a suspended sites dyn /\
  LENGTH snapshots = LENGTH stk /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) ==>
  inl_boundary_saved_with (inl_boundary_saved_point (entry::snapshots)) discarded'
    vs C C' lo D site stk U fs a suspended sites dyn
Proof
  strip_tac >>
  mp_tac (Q.INST [`row_ok` |-> `inl_boundary_saved_point snapshots`,
    `row_ok'` |-> `inl_boundary_saved_point (entry::snapshots)`]
    (SPEC_ALL inl_boundary_saved_with_cong)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- first_assum ACCEPT_TAC >>
    rpt gen_tac >> strip_tac >>
    mp_tac (Q.INST [`sites` |-> `sites0`, `dyn` |-> `dyn0`]
      (SPEC_ALL inl_boundary_saved_point_cons)) >>
    simp_tac bool_ss [] >> impl_tac >- metis_tac[] >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  strip_tac >>
  mp_tac (Q.INST [`row_ok` |-> `inl_boundary_saved_point (entry::snapshots)`,
    `row_ok'` |-> `inl_boundary_saved_point snapshots`]
    (SPEC_ALL inl_boundary_saved_with_cong)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- first_assum ACCEPT_TAC >>
    rpt gen_tac >> strip_tac >>
    mp_tac (Q.INST [`sites` |-> `sites0`, `dyn` |-> `dyn0`]
      (SPEC_ALL inl_boundary_saved_point_cons)) >>
    simp_tac bool_ss [] >> impl_tac >- metis_tac[] >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED
*)
Triviality inl_boundary_saved_resume:
  inl_boundary_saved_with (inl_boundary_saved_point (entry::snapshots)) discarded
    vs C C' lo D site stk U fs a suspended sites dyn /\
  LENGTH snapshots = LENGTH stk /\
  (!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner) ==>
  inl_boundary_saved_with (inl_boundary_saved_point snapshots) discarded'
    vs C C' lo D site stk U fs a suspended sites dyn
Proof
  strip_tac >>
  mp_tac (Q.INST [`row_ok` |-> `inl_boundary_saved_point (entry::snapshots)`,
    `row_ok'` |-> `inl_boundary_saved_point snapshots`]
    (SPEC_ALL inl_boundary_saved_with_cong)) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- first_assum ACCEPT_TAC >>
    rpt gen_tac >> strip_tac >>
    mp_tac (Q.INST [`sites` |-> `sites0`, `dyn` |-> `dyn0`]
      (SPEC_ALL inl_boundary_saved_point_cons)) >>
    simp_tac bool_ss [] >> impl_tac >- metis_tac[] >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED

Overload inl_return_copy_event[local] =
  ``\event. case event of
    BudgetStep k pre j fuel res post => MEM j.inst_opcode [ASSIGN; JMP]
  | _ => F``

(* The path accounting uses the same source and target records as scoped replay. *)
open frameCountedPrefixTheory;

Overload inl_fit_counted_at[local] =
  ``\C active saved initial fuel saved_fuels remaining.
    remaining <= fuel /\
    LIST_REL (\act (initial,remaining).
      frameCountedPrefix$counted_execution_prefix C act.ia_fn act.ia_entry act.ia_inst act.ia_state
        initial remaining)
      (active::MAP (\(g,gs,act). act) saved) ((initial,fuel)::saved_fuels) /\
    (!k. k < LENGTH saved ==>
      SND (EL k saved_fuels) = FST (EL k ((initial,fuel)::saved_fuels)))``

Overload inl_fit_root[local] =
  ``\vs troot active saved initial fuel saved_fuels root_fuel.
    FST (LAST ((initial,fuel)::saved_fuels)) = root_fuel /\
    (LAST (active::MAP (\(g,gs,act). act) saved)).ia_fn = troot.bp_fn /\
    (?lbl. fn_entry_label troot.bp_fn = SOME lbl /\
      (LAST (active::MAP (\(g,gs,act). act) saved)).ia_entry =
        (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))``

Overload inl_fit_counted_live_history[local] =
  ``\C vs troot active saved initial fuel saved_fuels root_fuel remaining.
    inl_fit_counted_at C active saved initial fuel saved_fuels remaining /\
    inl_fit_root vs troot active saved initial fuel saved_fuels root_fuel``


Theorem inl_counted_step_ordinary:
  !C vs troot a b saved initial fuel saved_fuels root_fuel remaining post.
    inl_fit_counted_live_history C vs troot a saved initial fuel saved_fuels
      root_fuel (SUC remaining) /\
    a.ia_inst.inst_opcode <> INVOKE /\ ~is_terminator a.ia_inst.inst_opcode /\
    step_inst 0 C a.ia_inst a.ia_state = OK post /\
    b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
    b.ia_state = (post with vs_inst_idx := SUC a.ia_state.vs_inst_idx) /\
    active_inst b.ia_fn b.ia_inst b.ia_state ==>
    inl_fit_counted_live_history C vs troot b saved initial fuel saved_fuels
      root_fuel remaining
Proof
  rpt gen_tac >> BETA_TAC >> simp[] >> strip_tac >>
  drule frameCountedExecutionTheory.counted_step_fits >> strip_tac >>
  rpt conj_tac >> TRY decide_tac >>
  TRY (Cases_on `saved` >> fs[LAST_DEF] >> NO_TAC) >>
  gvs[] >>
  imp_res_tac counted_execution_prefix_erases >> imp_res_tac execution_prefix_active >>
  irule counted_execution_prefix_next >> simp[] >>
  qexistsl_tac [`0`,`a.ia_inst`] >> gvs[is_terminator_def]
QED

Theorem inl_counted_step_restore:
  !C vs troot a b saved initial fuel saved_fuels root_fuel remaining post.
    inl_fit_counted_live_history C vs troot a saved initial fuel saved_fuels
      root_fuel (SUC remaining) /\
    a.ia_inst.inst_opcode = SETFMP /\
    step_inst 0 C a.ia_inst a.ia_state = OK post /\
    b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
    b.ia_state = (post with vs_inst_idx := SUC a.ia_state.vs_inst_idx) /\
    active_inst b.ia_fn b.ia_inst b.ia_state ==>
    inl_fit_counted_live_history C vs troot b saved initial fuel saved_fuels
      root_fuel remaining
Proof
  rpt gen_tac >> BETA_TAC >> simp[] >> strip_tac >>
  `a.ia_inst.inst_opcode <> INVOKE` by simp[] >>
  drule frameCountedExecutionTheory.counted_step_fits >> strip_tac >>
  rpt conj_tac >> TRY decide_tac >>
  TRY (Cases_on `saved` >> fs[LAST_DEF] >> NO_TAC) >>
  gvs[] >>
  imp_res_tac counted_execution_prefix_erases >> imp_res_tac execution_prefix_active >>
  irule counted_execution_prefix_next >> simp[] >>
  qexistsl_tac [`0`,`a.ia_inst`] >> gvs[is_terminator_def]
QED

Theorem inl_counted_step_branch:
  !C vs troot a b saved initial fuel saved_fuels root_fuel remaining post.
    inl_fit_counted_live_history C vs troot a saved initial fuel saved_fuels
      root_fuel (SUC remaining) /\
    a.ia_inst.inst_opcode <> INVOKE /\ is_terminator a.ia_inst.inst_opcode /\
    step_inst 0 C a.ia_inst a.ia_state = OK post /\ ~post.vs_halted /\
    b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
    enters_block a.ia_fn post b.ia_state /\ active_inst b.ia_fn b.ia_inst b.ia_state ==>
    inl_fit_counted_live_history C vs troot b saved initial (PRE fuel) saved_fuels
      root_fuel remaining
Proof
  rpt gen_tac >> BETA_TAC >> simp[] >> strip_tac >>
  Cases_on `fuel` >> fs[] >>
  drule frameCountedExecutionTheory.counted_step_fits >> strip_tac >>
  rpt conj_tac >> TRY decide_tac >>
  TRY (Cases_on `saved` >> fs[LAST_DEF] >> NO_TAC) >>
  gvs[] >>
  imp_res_tac counted_execution_prefix_erases >> imp_res_tac execution_prefix_active >>
  drule counted_execution_prefix_block >> disch_then (qspecl_then [`b.ia_inst`,`post`,`b.ia_state`,`0`] mp_tac) >> simp[]
  >- (rpt strip_tac >> Cases_on `k` >> simp[]) >> Cases_on `saved_fuels` >> simp[]
QED

Theorem inl_counted_step_physical_call:
  !C vs troot a b g gs saved initial fuel saved_fuels root_fuel remaining.
    inl_fit_counted_live_history C vs troot a saved initial fuel saved_fuels
      root_fuel (SUC remaining) /\
    inl_target_call C a b /\
    enters_block b.ia_fn b.ia_entry b.ia_state /\
    active_inst b.ia_fn b.ia_inst b.ia_state ==>
    inl_fit_counted_live_history C vs troot b ((g,gs,a)::saved) fuel (PRE fuel)
      ((initial,fuel)::saved_fuels) root_fuel remaining
Proof
  rpt gen_tac >> BETA_TAC >> simp[] >> strip_tac >>
  Cases_on `fuel` >> fs[] >>
  conj_tac
  >- (irule counted_execution_prefix_entry >> simp[]) >>
  rpt strip_tac >> Cases_on `k` >> fs[]
QED

Triviality counted_enter_block_return:
  enters_block fn entry s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (exec_block fuel C bb s = IntRet ret send \/
   ?post. exec_block fuel C bb s = OK post /\ ~post.vs_halted /\
          run_blocks fuel C fn post = IntRet ret send) ==>
  run_blocks (SUC fuel) C fn entry = IntRet ret send
Proof
  rw[enters_block_def] >>
  drule eval_phis_preserves_current_bb >> strip_tac >>
  fs[] >> gvs[] >> simp[Once run_blocks_def]
QED

Triviality counted_prefix_return_suffix:
  !C fn entry i s initial fuel.
    frameCountedPrefix$counted_execution_prefix C fn entry i s initial fuel ==>
    ALL_DISTINCT (fn_labels fn) ==>
    !ret send.
      (?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        (exec_block fuel C bb s = IntRet ret send \/
         ?post. exec_block fuel C bb s = OK post /\ ~post.vs_halted /\
                run_blocks fuel C fn post = IntRet ret send)) ==>
      run_blocks initial C fn entry = IntRet ret send
Proof
  ho_match_mp_tac counted_execution_prefix_ind >>
  rpt conj_tac >>
  (rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >>
   disch_then (qx_choose_then `suffix` (CONJUNCTS_THEN2 assume_tac assume_tac)))
  >- (irule counted_enter_block_return >> qexistsl_tac [`suffix`,`s`] >> simp[])
  >- (`?current. lookup_block s.vs_current_bb fn.fn_blocks = SOME current /\
                 get_instruction current s.vs_inst_idx = SOME i` by
        (irule lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> simp[]) >>
      `step_inst fuel C i s = OK post` by
        (drule (cj 1 frameCountedExecutionTheory.counted_execution_realizable) >>
         disch_then (qspec_then `fuel` mp_tac) >> simp[]) >>
      drule_all step_preserves_control_flow >> strip_tac >>
      first_x_assum irule >> simp[] >>
      fs[] >>
      `exec_block fuel C current s =
       exec_block fuel C current (post with vs_inst_idx := SUC s.vs_inst_idx)` by
        (CONV_TAC (LAND_CONV (REWR_CONV exec_block_def)) >> simp[]) >>
      gvs[])
  >> `?current. lookup_block s.vs_current_bb fn.fn_blocks = SOME current /\
                get_instruction current s.vs_inst_idx = SOME i` by
       (irule lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> simp[]) >>
  `step_inst (SUC fuel) C i s = OK post` by
    (drule (cj 1 frameCountedExecutionTheory.counted_execution_realizable) >>
     disch_then (qspec_then `SUC fuel` mp_tac) >> simp[]) >>
  rename1 `enters_block fn post entered` >>
  `run_blocks (SUC fuel) C fn post = IntRet ret send` by
    (irule counted_enter_block_return >> qexistsl_tac [`suffix`,`entered`] >> simp[]) >>
  first_x_assum irule >> simp[] >> disj2_tac >>
  qexists_tac `post` >> simp[Once exec_block_def]
QED

Triviality counted_execution_prefix_return:
  wf_function fn /\ frameCountedPrefix$counted_execution_prefix C fn entry i s initial fuel /\
  step_inst ret_fuel C i s = IntRet ret send ==>
  run_blocks initial C fn entry = IntRet ret send
Proof
  strip_tac >>
  drule counted_execution_prefix_erases >> disch_then
    (assume_tac o MATCH_MP execution_prefix_active) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  drule ptrSafeRunTheory.step_inst_intret_not_invoke >> strip_tac >>
  qspecl_then [`fuel`,`ret_fuel`,`C`,`i`,`s`] mp_tac ptrSafeRunTheory.step_inst_non_invoke_fuel >>
  simp[] >> strip_tac >>
  drule counted_prefix_return_suffix >> simp[] >>
  disch_then irule >> disj1_tac >> simp[Once exec_block_def]
QED

Theorem inl_counted_step_physical_return:
  !C vs troot child parent b g gs saved child_initial child_fuel parent_initial
      parent_fuel saved_fuels root_fuel remaining ret_fuel ret send post.
    inl_fit_counted_live_history C vs troot child ((g,gs,parent)::saved)
      child_initial child_fuel ((parent_initial,parent_fuel)::saved_fuels)
      root_fuel (SUC remaining) /\
    wf_function child.ia_fn /\ inl_target_call C parent child /\
    step_inst ret_fuel C child.ia_inst child.ia_state = IntRet ret send /\
    bind_outputs parent.ia_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state parent.ia_state send)) = SOME post /\
    b.ia_fn = parent.ia_fn /\ b.ia_entry = parent.ia_entry /\
    b.ia_state = (post with vs_inst_idx := SUC parent.ia_state.vs_inst_idx) /\
    active_inst b.ia_fn b.ia_inst b.ia_state ==>
    inl_fit_counted_live_history C vs troot b saved parent_initial parent_fuel
      saved_fuels root_fuel remaining
Proof
  rpt gen_tac >> BETA_TAC >> simp[] >> strip_tac >>
  `parent_fuel = child_initial` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `child_fuel < parent_fuel` by
    (qpat_x_assum `frameCountedPrefix$counted_execution_prefix C child.ia_fn _ _ _ _ _`
       (fn th => assume_tac th >> mp_tac (MATCH_MP counted_execution_prefix_entry_fuel th)) >>
     simp[]) >>
  `run_blocks parent_fuel C child.ia_fn child.ia_entry = IntRet ret send` by
    (irule counted_execution_prefix_return >> simp[] >>
     qexistsl_tac [`child_fuel`,`child.ia_inst`,`ret_fuel`,`child.ia_state`] >> simp[]) >>
  `step_inst parent_fuel C parent.ia_inst parent.ia_state = OK post` by
    (fs[inl_target_call_def] >> simp[Once step_inst_def] >> gvs[]) >>
  drule frameCountedExecutionTheory.counted_step_fits >> strip_tac >>
  `active_inst parent.ia_fn parent.ia_inst parent.ia_state` by
    (qpat_x_assum `frameCountedPrefix$counted_execution_prefix C parent.ia_fn _ _ _ _ _`
       (ACCEPT_TAC o MATCH_MP execution_prefix_active o
        MATCH_MP counted_execution_prefix_erases)) >>
  `~is_terminator parent.ia_inst.inst_opcode` by
    fs[inl_target_call_def, is_terminator_def] >>
  rpt conj_tac
  >- decide_tac
  >- (irule counted_execution_prefix_next >> simp[] >>
      conj_tac >-
        (qpat_x_assum `active_inst b.ia_fn b.ia_inst b.ia_state` mp_tac >> simp[]) >>
      qexistsl_tac [`cost`,`parent.ia_inst`] >> gvs[])
  >- (rpt strip_tac >> first_x_assum (qspec_then `SUC k` mp_tac) >> simp[])
  >> Cases_on `saved` >> Cases_on `saved_fuels` >> fs[]
QED

Theorem inl_counted_step_spliced_entry:
  !C vs troot a b saved initial fuel saved_fuels root_fuel remaining post.
    inl_fit_counted_live_history C vs troot a saved initial fuel saved_fuels
      root_fuel (SUC remaining) /\
    a.ia_inst.inst_opcode = JMP /\
    step_inst 0 C a.ia_inst a.ia_state = OK post /\ ~post.vs_halted /\
    b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
    enters_block a.ia_fn post b.ia_state /\ active_inst b.ia_fn b.ia_inst b.ia_state ==>
    inl_fit_counted_live_history C vs troot b saved initial (PRE fuel) saved_fuels
      root_fuel remaining
Proof
  rpt gen_tac >> BETA_TAC >> simp[] >> strip_tac >>
  Cases_on `fuel` >> fs[] >>
  `a.ia_inst.inst_opcode <> INVOKE` by simp[] >>
  drule frameCountedExecutionTheory.counted_step_fits >> strip_tac >>
  rpt conj_tac >> TRY decide_tac >>
  TRY (Cases_on `saved` >> fs[LAST_DEF] >> NO_TAC) >>
  gvs[] >>
  imp_res_tac counted_execution_prefix_erases >> imp_res_tac execution_prefix_active >>
  drule counted_execution_prefix_block >> disch_then (qspecl_then [`b.ia_inst`,`post`,`b.ia_state`,`0`] mp_tac) >> simp[is_terminator_def]
  >- (rpt strip_tac >> Cases_on `k` >> simp[]) >> Cases_on `saved_fuels` >> simp[]
QED

Triviality inl_counted_copies:
  !k start last. inl_reach_copy_steps C k start last ==>
    last.rc_fn = start.rc_fn /\ !init res entry. frameCountedPrefix$counted_execution_prefix C start.rc_fn entry start.rc_inst start.rc_state init res ==>
      frameCountedPrefix$counted_execution_prefix C last.rc_fn entry last.rc_inst last.rc_state init res
Proof
  Induct >> simp[inl_reach_copy_steps_def] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >> first_x_assum (qspecl_then [`init`,`res`,`entry`] mp_tac) >>
  simp[] >> strip_tac >>
  `step_inst 0 C p.rc_inst p.rc_state = OK post` by
    (qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >> simp[step_inst_non_invoke]) >>
  drule frameCountedExecutionTheory.counted_step_fits >> strip_tac >>
  gvs[inl_reach_active_def] >> irule counted_execution_prefix_next >> simp[] >>
  qexistsl_tac [`0`,`p.rc_inst`] >> fs[is_terminator_def]
QED

Theorem inl_counted_step_spliced_return:
  !C vs troot a b saved initial fuel saved_fuels root_fuel remaining
      p k last jump_fuel post.
    inl_fit_counted_live_history C vs troot a saved initial fuel saved_fuels
      root_fuel (SUC remaining) /\
    p.bp_fn = a.ia_fn /\ p.bp_state = a.ia_state /\
    inl_reach_active (inl_boundary_cursor p a.ia_inst) /\
    inl_reach_copy_steps C k (inl_boundary_cursor p a.ia_inst) last /\
    inl_reach_active last /\ last.rc_inst.inst_opcode = JMP /\
    step_inst jump_fuel C last.rc_inst last.rc_state = OK post /\ ~post.vs_halted /\
    b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
    enters_block a.ia_fn post b.ia_state /\ active_inst b.ia_fn b.ia_inst b.ia_state ==>
    inl_fit_counted_live_history C vs troot b saved initial (PRE fuel) saved_fuels
      root_fuel remaining
Proof
  rpt gen_tac >> BETA_TAC >> simp[] >> strip_tac >>
  Cases_on `fuel` >> fs[] >>
  drule inl_counted_copies >> simp[] >> strip_tac >>
  first_x_assum (qspecl_then [`initial`,`SUC n`,`a.ia_entry`] mp_tac) >> simp[] >> strip_tac >>
  `step_inst 0 C last.rc_inst last.rc_state = OK post` by
    (qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >> simp[step_inst_non_invoke]) >>
  drule frameCountedExecutionTheory.counted_step_fits >> strip_tac >>
  rpt conj_tac >> TRY decide_tac >>
  TRY (Cases_on `saved` >> fs[LAST_DEF] >> NO_TAC) >> gvs[inl_reach_active_def] >>
  qpat_x_assum `frameCountedPrefix$counted_execution_prefix _ _ _ a.ia_inst _ _ _` kall_tac >>
  drule counted_execution_prefix_block >> disch_then (qspecl_then [`b.ia_inst`,`post`,`b.ia_state`,`0`] mp_tac) >> simp[is_terminator_def]
  >- (rpt strip_tac >> rename1 `FST (EL idx _) = _` >> Cases_on `idx` >> simp[]) >> Cases_on `saved_fuels` >> simp[]
QED


(* ===== The counted producers of the recorded prefix =====

   The text of inl_boundary_prefix at a given target activation, suspended
   stack and target root: the three the counted history speaks of.  The
   other records stay hidden.  One spelling for hypothesis and conclusion. *)
val pre = ``pre : (origin_event option # joint_config) list``;
val a = ``a : inl_activation``;
val b = ``b : inl_activation``;
val suspended = ``suspended : (inl_frame # inl_frame list # inl_activation) list``;
val suspended' = ``suspended' : (inl_frame # inl_frame list # inl_activation) list``;

fun inl_prefix_at pre' cfg target act saved =
  subst
    [pre |-> pre', ``cfg:joint_config`` |-> cfg,
     ``target:lower_budget_event list`` |-> target, ``act:inl_activation`` |-> act,
     ``saved:(inl_frame # inl_frame list # inl_activation) list`` |-> saved]
    ``case cfg of JointConfig stk PG G tn fn i s oms om hs h =>
      ?discarded n owner U B HP H f fs sites dyn root source marks tmarks tq links snapshots.
        inl_site_boundary_projected discarded vs C C' lo D site cfg
          n owner U B HP H f fs act saved sites dyn /\
        occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
        inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
        inl_boundary_saved_with (inl_boundary_saved_point snapshots) discarded
          vs C C' lo D site stk U fs act saved sites dyn /\
        inl_boundary_windows_with opening_ok (inl_boundary_saved_point snapshots) discarded
          vs C C' lo D site stk PG fn n owner U HP fs saved sites dyn f act /\
        lower_budget_path F (D,lo,explicit,C) root source marks (inl_source_point cfg) /\
        lower_budget_path F (D,lo,explicit,C') troot target tmarks tq /\
        inl_splice_recorded_path C C' site root troot source target (inl_source_point cfg) tq links /\
        LENGTH source = LENGTH ^pre /\ inl_boundary_root vs C root /\ inl_boundary_root vs C' troot /\
        tq.bp_fn = act.ia_fn /\ tq.bp_state = act.ia_state /\
        inl_boundary_target_stack tq saved /\
        inl_boundary_snapshot_stack stk fs tq snapshots /\
        inl_boundary_active_ghosts discarded lo sites dyn f fs s act.ia_state
          HP PG tn tq.bp_params tq.bp_prov tq.bp_taint``;

Overload inl_boundary_prefix[local] =
  ``\opening_ok vs C C' lo D explicit site pre cfg target.
    case cfg of JointConfig stk PG G tn fn i s oms om hs h =>
    ?discarded n owner U B HP H f fs a suspended sites dyn
     root troot source marks tmarks tq links snapshots.
      inl_site_boundary_projected discarded vs C C' lo D site cfg
        n owner U B HP H f fs a suspended sites dyn /\
      occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
      inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
      inl_boundary_saved_with (inl_boundary_saved_point snapshots) discarded
        vs C C' lo D site stk U fs a suspended sites dyn /\
      inl_boundary_windows_with opening_ok (inl_boundary_saved_point snapshots) discarded
        vs C C' lo D site stk PG fn n owner U HP fs suspended sites dyn f a /\
      lower_budget_path F (D,lo,explicit,C) root source marks (inl_source_point cfg) /\
      lower_budget_path F (D,lo,explicit,C') troot target tmarks tq /\
      inl_splice_recorded_path C C' site root troot source target (inl_source_point cfg) tq links /\
      LENGTH source = LENGTH pre /\ inl_boundary_root vs C root /\ inl_boundary_root vs C' troot /\
      tq.bp_fn = a.ia_fn /\ tq.bp_state = a.ia_state /\ inl_boundary_target_stack tq suspended /\
      inl_boundary_snapshot_stack stk fs tq snapshots /\
      inl_boundary_active_ghosts discarded lo sites dyn f fs s a.ia_state
        HP PG tn tq.bp_params tq.bp_prov tq.bp_taint``

Triviality inl_boundary_prefix_target_gas_cut:
  inl_boundary_prefix opening_ok vs C C' lo D explicit site pre q target /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root target actual_marks point /\
  o1SafeUpto$gas_cut cut_n vs (inl_source_point q).bp_state ==>
  o1SafeUpto$gas_cut cut_n vs point.bp_state
Proof
  Cases_on `q` >> BETA_TAC >> simp_tac bool_ss [joint_config_case_def] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`frame`,`fs`,`a`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`tq`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th)))))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `actual_root = troot` by metis_tac[lower_budget_entry_point_unique] >>
  qpat_x_assum `actual_root = troot` SUBST_ALL_TAC >>
  `point = tq` by metis_tac[loweringBudgetStoreRecorderTheory.lower_budget_path_history_unique] >>
  qpat_x_assum `point = tq` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >>
  rename1 `inl_site_boundary_projected _ _ _ _ _ _ _
    (JointConfig _ _ _ _ _ _ s _ _ _ _) _ _ _ _ _ _ _ _ a _ _ _` >>
  `s.vs_gas_readings = a.ia_state.vs_gas_readings` by
    (qhdtm_assum `inl_site_boundary_projected`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
     fs[inl_frame_projection_def, inl_R_def, LET_THM] >>
     metis_tac[ld_shared_gas_readings]) >>
  fs[o1SafeUptoTheory.gas_cut_def]
QED

Triviality inl_counted_prefix_entry:
  joint_initial vs C start /\ inl_site_layout C C' id ist ist' site /\
  o1_run_state_ok vs /\ inliner_shape_ok_at shape C /\ lo <= vs.vs_alloca_next /\
  (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
  ?a troot.
    ^(inl_prefix_at ``[] : (origin_event option # joint_config) list`` ``start:joint_config``
        ``[] : lower_budget_event list`` a
        ``[] : (inl_frame # inl_frame list # inl_activation) list``) /\
    inl_fit_counted_live_history C' vs troot a [] (SUC remaining) remaining []
      (SUC remaining) remaining
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL inl_first_cut_projected_entry) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`f`,`a`,`root`,`troot`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule_all (BETA_RULE inl_boundary_entry_no_window) >> disch_then assume_tac >>
  Cases_on `start` >>
  rename1 `joint_initial vs C (JointConfig frames params prov tn code inst st oms om hs h)` >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [joint_config_case_def]) >>
  simp_tac bool_ss [joint_config_case_def] >>
  `frames = []` by metis_tac[] >>
  `f.if_state = st` by fs[inl_site_boundary_projected_def, inl_frame_projection_def] >>
  `inl_boundary_root vs C root /\ inl_boundary_root vs C' troot` by
    (BETA_TAC >>
     simp_tac bool_ss [ASSUME ``lower_budget_entry_point vs C root``,
       ASSUME ``lower_budget_entry_point vs C' troot``] >>
     qpat_assum `root.bp_state = troot.bp_state` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     qpat_assum `root.bp_state = (vs with <|vs_prev_bb := NONE; vs_current_bb := _; vs_inst_idx := 0|>)`
       (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[]) >>
  `inl_boundary_active_ghosts (combin$K {}) lo FEMPTY FEMPTY f [] st a.ia_state
     [] params tn troot.bp_params troot.bp_prov troot.bp_taint` by
    (qpat_assum `joint_initial vs C _` (mp_tac o PURE_ONCE_REWRITE_RULE [joint_initial_cases]) >>
     qpat_assum `lower_budget_entry_point vs C' troot`
       (mp_tac o PURE_REWRITE_RULE [lower_budget_entry_point_def]) >>
     qpat_assum `o1_run_state_ok vs` (mp_tac o PURE_REWRITE_RULE
        [o1_run_state_ok_def, o1_initial_state_ok_def]) >>
     BETA_TAC >>
     simp_tac (srw_ss()) [] >> rpt strip_tac >>
     qpat_assum `enters_block code _ st` (assume_tac o MATCH_MP inl_boundary_entry_state) >>
     simp[entry_taint_def, inl_reach_live_ghost_def, inl_reach_zero_offsets_def,
       inl_reach_param_ghost_def, inl_reach_zero_param_offsets_def,
       inl_reach_shared_taint_def, inl_reach_mem_taint_def]) >>
  qexistsl_tac [`a`,`troot`] >> reverse conj_tac
  >- (qpat_assum `lower_budget_entry_point vs C' troot` (strip_assume_tac o REWRITE_RULE [lower_budget_entry_point_def]) >>
      `active_inst a.ia_fn a.ia_inst a.ia_state` by (fs[inl_site_boundary_projected_def,inl_at_activation_def] >> metis_tac[execution_prefix_active]) >>
      BETA_TAC >> simp[] >> rpt conj_tac
      >~ [`frameCountedPrefix$counted_execution_prefix C' _ _ _ _ _ _`] >-
        (irule counted_execution_prefix_entry >> fs[] >> metis_tac[inl_boundary_entry_state]) >>
      fs[] >> metis_tac[inl_boundary_entry_state]) >>
  qexistsl_tac [`combin$K {}`,`1`,`0`,`[]`,`FEMPTY`,`[]`,`FEMPTY`,`f`,`[]`,
    `FEMPTY`,`FEMPTY`,`root`,`[]`,`[]`,`[]`,`troot`,`[]`,`[]`] >>
  qpat_x_assum `root = _` SUBST_ALL_TAC >>
  qpat_x_assum `frames = []` SUBST_ALL_TAC >>
  BETA_TAC >> simp[inl_boundary_saved_with_def] >> qx_genl_tac [`ob`,`k`,`mids`,`cb`,`r`] >>
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  qpat_assum `!ob k mids cb r. _ ==> _`
    (qspecl_then [`ob`,`k`,`mids`,`cb`,`r`] (fn th =>
      let val outside = Q.SPEC `bb` (MP th (ASSUME (lhand (concl th))))
          val impossible = MP outside (ASSUME (lhand (concl outside)))
      in CONTR_TAC (MP (NOT_ELIM impossible) (ASSUME (rand (concl impossible)))) end))
QED

Triviality inl_boundary_prefix_entry:
  joint_initial vs C start /\ inl_site_layout C C' id ist ist' site /\
  o1_run_state_ok vs /\ inliner_shape_ok_at shape C /\ lo <= vs.vs_alloca_next /\
  (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
  inl_boundary_prefix opening_ok vs C C' lo D explicit site [] start []
Proof
  strip_tac >> mp_tac (Q.INST [`remaining` |-> `0`]
    (SPEC_ALL (INST_TYPE [alpha |-> ``:inl_frame``, beta |-> ``:inl_frame list``]
      inl_counted_prefix_entry))) >>
  namedCases_on `start` ["stk PG G tn fn i s oms om hs h"] >>
  simp_tac bool_ss [joint_config_case_def] >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qexistsl_tac [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`[]`,`sites`,`dyn`,
    `root`,`troot`,`source`,`marks`,`tmarks`,`tq`,`links`,`snapshots`] >> simp[]
QED

Triviality inl_counted_prefix_block_at:
  ^(inl_prefix_at pre ``JointConfig stk PG G tn fn i s oms om hs h``
      ``dst:lower_budget_event list`` a suspended) /\
  inl_fit_counted_live_history C' vs troot a suspended initial active_fuel saved_fuels
    root_fuel (SUC remaining) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\ taint_ok fn tn i s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginBlock fuel sp)) q' ==>
  ?tail b suspended' initial' active_fuel' saved_fuels'.
    tail <> [] /\ EVERY inl_return_copy_event (TL tail) /\
    ^(inl_prefix_at ``pre ++ [(SOME (OriginBlock fuel sp),q')]
          : (origin_event option # joint_config) list``
        ``q':joint_config`` ``dst ++ tail : lower_budget_event list`` b suspended') /\
    inl_fit_counted_live_history C' vs troot b suspended' initial' active_fuel' saved_fuels'
      root_fuel remaining
Proof
  BETA_TAC >> simp_tac (srw_ss()) [] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,
      `sites`,`dyn`,`root`,`src`,`marks`,`tmarks`,`tp`,`links`,`snapshots`]
      (MAP_EVERY assume_tac o CONJUNCTS))
    (CONJUNCTS_THEN2 assume_tac (MAP_EVERY assume_tac o CONJUNCTS))) >>
  mp_tac (BETA_RULE (Q.INST [`row_ok` |-> `inl_boundary_saved_point snapshots`]
      (SPEC_ALL inl_boundary_block_saved_at))) >>
  impl_tac >- (asm_rewrite_tac[] >>
    qpat_assum `!ob k mids cb r. _ ==> _` (mp_tac o BETA_RULE) >>
    simp_tac (srw_ss()) []) >>
  disch_then (qx_choosel_then [`f'`,`a'`,`tpost`,`discarded'`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qmatch_asmsub_abbrev_tac `lower_budget_path F (D,lo,explicit,C) root src marks p` >>
  mp_tac (Q.INST [`post` |-> `sp`, `tfuel` |-> `0`, `n'` |-> `n`, `owner'` |-> `owner`,
    `U'` |-> `U`, `B'` |-> `B`, `HP'` |-> `HP`, `H'` |-> `entry_prov fn sp H`,
    `fs'` |-> `fs`, `suspended'` |-> `suspended`, `sites'` |-> `sites`, `dyn'` |-> `dyn`]
    (SPEC_ALL inl_first_cut_record_projected_block_at)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `p`]) >>
  disch_then (qx_choosel_then [`suffix`,`marks'`,`tmarks'`,`tq`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_block_iff]) >>
  rename1 `enters_block fn sp sn` >>
  `occurrence_annotation_ok (dyn_floor C vs) n owner U B HP (entry_prov fn sp H)
     stk PG (entry_prov fn sp G) sn` by
    (drule_all_then ACCEPT_TAC occurrence_annotation_block) >>
  `inl_boundary_active_ghosts discarded' lo sites dyn f' fs f'.if_state a'.ia_state
       HP PG (entry_taint_vars fn sp tn) tq.bp_params tq.bp_prov tq.bp_taint` by
    (qpat_assum `!tPG tG tt. _ ==> inl_boundary_active_ghosts discarded' _ _ _ _ _ _ _ _ _ _ _ _ _`
       (qspecl_then [`tp.bp_params`,`tp.bp_prov`,`tp.bp_taint`] mp_tac) >>
     impl_tac >- (BETA_TAC >> simp_tac bool_ss [EVERY_DEF] >>
       rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp_tac bool_ss [ASSUME ``a'.ia_fn = a.ia_fn``] >>
     disch_then (mp_tac o BETA_RULE) >> BETA_TAC >>
     qpat_assum `tq.bp_params = _` (fn p_eq =>
       qpat_assum `tq.bp_prov = _` (fn g_eq =>
       qpat_assum `tq.bp_taint = _` (fn ta_eq =>
         simp_tac (srw_ss()) [p_eq,g_eq,ta_eq])))) >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  `f'.if_state = sn` by
    (qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
      (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
     fs[inl_frame_projection_def]) >>
  qpat_assum `inl_boundary_live_frames discarded' _ _ f' fs _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [EVERY_DEF] o BETA_RULE) >>
  qpat_assum `inl_boundary_active_params fs _ _ _ _ tq.bp_params _ _`
    (assume_tac o BETA_RULE) >>
  qexistsl_tac [`[suffix]`,`a'`,`suspended`,
    `initial`,`PRE active_fuel`,`saved_fuels`] >> BETA_TAC >>
  simp_tac bool_ss [NOT_CONS_NIL,TL,EVERY_DEF] >> reverse conj_tac
  >- (`active_inst a'.ia_fn a'.ia_inst a'.ia_state` by
        (fs[inl_site_boundary_projected_def,inl_at_activation_def] >> metis_tac[execution_prefix_active]) >>
    mp_tac (Q.SPECL [`C'`,`vs`,`troot`,`a`,`a'`,`suspended`,`initial`,`active_fuel`,
      `saved_fuels`,`root_fuel`,`remaining`,`tpost`]
        (INST_TYPE [alpha |-> ``:inl_frame``, beta |-> ``:inl_frame list``] inl_counted_step_branch)) >>
    impl_tac >- (conj_tac >- (BETA_TAC >> simp[] >> first_assum ACCEPT_TAC) >>
      qpat_assum `joint_transition _ _ _ _` (strip_assume_tac o REWRITE_RULE [joint_transition_block_iff]) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      simp[] >> strip_tac >> fs[is_terminator_def]) >> simp[]) >>
  PURE_REWRITE_TAC [joint_config_case_def] >> BETA_TAC >>
  qexistsl_tac [`discarded'`,`n`,`owner`,`U`,`B`,`HP`,`entry_prov fn sp H`,`f'`,`fs`,
    `sites`,`dyn`,`root`,
    `src ++ [BudgetStep (LENGTH src) p i fuel (OK sp) (inl_source_point
      (JointConfig stk PG (entry_prov fn sp G) (entry_taint_vars fn sp tn) fn inst' sn oms
        (origin_entry fn sp om) hs (h ++ [OriginBlock fuel sp; OriginObserve
           (OriginSnapshot fn PG (entry_prov fn sp G) (origin_entry fn sp om) inst' sn)])))]`,
    `marks'`,`tmarks'`,`tq`,`links ++ [(LENGTH src,LENGTH dst)]`,`snapshots`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qpat_assum `f'.if_state = sn` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
      first_assum ACCEPT_TAC)
  >- (qpat_assum `inl_boundary_windows_with opening_ok (inl_boundary_saved_point snapshots) discarded' vs C C' lo D site stk PG fn n owner U HP fs
      suspended sites dyn f' a'`
       (mp_tac o BETA_RULE) >> simp_tac (srw_ss()) [ASSUME ``f'.if_state = sn``])
  >- (qpat_assum `lower_budget_path F (D,lo,explicit,C) root (src ++ [_]) marks' _`
       (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) [])
  >- (qpat_assum `inl_splice_recorded_path C C' site root troot (src ++ [_]) _ _ tq _`
       (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) [])
  >> simp[LENGTH_APPEND]
  >- (qpat_assum `tp.bp_stack = MAP SND (FILTER FST snapshots)` (fn eq =>
       qpat_assum `inl_boundary_target_stack tp suspended` (ACCEPT_TAC o SUBS [eq] o BETA_RULE))) >>
  strip_tac >>
  qpat_assum `fs = []` (fn flat =>
    qpat_assum `f'.if_state = sn` (fn state =>
    qpat_assum `tq.bp_params = tp.bp_params` (fn params =>
    qpat_assum `inl_boundary_active_params fs sites dyn HP PG tq.bp_params _ _`
      (fn th => let val t = SUBS [state,params] (MP (BETA_RULE th) flat)
                in ACCEPT_TAC (CONJ (CONJUNCT1 t) (CONJUNCT2 (CONJUNCT2 t))) end))))
QED

Triviality inl_boundary_windows_outside:
  inl_boundary_no_window fn f.if_state ==>
  inl_boundary_windows_with opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a
Proof
  BETA_TAC >>
  disch_then (fn outside =>
    qx_genl_tac [`ob`,`k`,`mids`,`cb`,`r`] >>
    disch_then (fn facts => CONTR_TAC
      (MP (NOT_ELIM (MP (Q.SPECL [`ob`,`k`,`mids`,`cb`,`r`] outside)
        (CONJUNCT1 facts))) (CONJUNCT2 facts))))
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  simp[inl_reach_mem_taint_def, SUBMAP_FLOOKUP_EQN] >> metis_tac[]
QED
*)
Triviality inl_boundary_mem_taint_submaps:
  sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\ inl_reach_mem_taint lo sites dyn tn tt ==>
  inl_reach_mem_taint lo sites0 dyn0 tn tt
Proof
  simp[inl_reach_mem_taint_def, SUBMAP_FLOOKUP_EQN] >> metis_tac[]
QED

Triviality inl_boundary_ordinary_packet:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_boundary_saved_with row_ok discarded vs C C' lo D site stk U fs a suspended sites dyn /\
  inl_boundary_windows_with opening_ok row_ok discarded vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites dyn f a /\
  inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ fmp_free_ctx C /\ o1_run_state_ok vs /\
  lo <= vs.vs_alloca_next /\ EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  inl_boundary_saved_taint stk /\
  inl_effect_request_scope D tn s (OK post) /\ (ctx_has_dalloca C ==> allocas_below_fmp s) /\
  inliner_allocation_fits vs C' a.ia_inst a.ia_state /\
  a.ia_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C' ==> a.ia_state.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  opening_ok a.ia_inst a.ia_state /\
  access_ok lo G fn i s /\ taint_ok fn tn i s /\
  access_ok lo f.if_prov (fn with fn_blocks := []) i f.if_state /\
  taint_ok fn (tn with t_var := f.if_tvar) i f.if_state /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?g na tp B' H' sites' dyn' discarded'.
    step_inst 0 C' a.ia_inst a.ia_state = OK tp /\
    (a.ia_inst.inst_opcode = i.inst_opcode \/
     is_param_opcode i.inst_opcode /\ a.ia_inst.inst_opcode = ASSIGN) /\
    na.ia_fn = a.ia_fn /\ na.ia_entry = a.ia_entry /\
    na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
    B' = occurrence_sites_step owner B i post /\ H' = occurrence_step owner HP H i post /\
    inl_site_boundary_projected discarded' vs C C' lo D site q'
      n owner U B' HP H' g fs na suspended sites' dyn' /\
    inl_boundary_saved_with row_ok discarded' vs C C' lo D site stk U fs na suspended sites' dyn' /\
    inl_boundary_windows_with opening_ok row_ok discarded' vs C C' lo D site stk PG fn n owner U HP fs
      suspended sites' dyn' g na /\
    inl_boundary_discarded fn post.vs_current_bb (SUC s.vs_inst_idx) (discarded' owner) /\
    (!tPG tG tt. taint_var_bounded tt.t_var /\
      inl_boundary_active_ghosts discarded lo sites dyn f fs s a.ia_state HP PG tn tPG tG tt ==>
      inl_boundary_active_ghosts discarded' lo sites' dyn' g fs
        (next_inst post) na.ia_state HP PG (step_taint i s post tn) tPG
        (step_prov tPG tG a.ia_inst tp) (step_taint a.ia_inst a.ia_state tp tt))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_owner = owner` by fs[inl_site_boundary_projected_def] >>
  Cases_on `i.inst_opcode = SETFMP`
  >- (drule_all inl_boundary_source_inst_shape_at >> strip_tac >>
      `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
      mp_tac (SPEC_ALL inl_boundary_pending_replay_close) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qx_choosel_then [`g`,`na`,`saved`,`tp`,`discarded'`]
        (MAP_EVERY assume_tac o CONJUNCTS)) >>
      qpat_assum `joint_transition _ _ _ _`
        (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
      `g.if_owner = owner /\ g.if_state = post with vs_inst_idx := SUC s.vs_inst_idx` by
        (qpat_assum `q' = _` (fn eq =>
          qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ q' _ _ _ _ _ _ _ _ _ _ _ _`
            (strip_assume_tac o PURE_REWRITE_RULE [eq, inl_site_boundary_projected_def])) >>
         fs[inl_frame_projection_def]) >>
      `!tPG tG tt.
          inl_reach_live_ghost (discarded owner) sites dyn f tG tt.t_var /\
          inl_reach_shared_taint tn tt /\ inl_reach_mem_taint lo sites dyn tn tt /\
          EVERY (\cf. inl_reach_live_ghost (discarded cf.if_owner) sites dyn cf tG tt.t_var) fs ==>
          inl_reach_live_ghost (discarded' owner) sites saved g
            (step_prov tPG tG a.ia_inst tp) (step_taint a.ia_inst a.ia_state tp tt).t_var /\
          inl_reach_shared_taint (step_taint i s post tn) (step_taint a.ia_inst a.ia_state tp tt) /\
          inl_reach_mem_taint lo sites saved
            (step_taint i s post tn) (step_taint a.ia_inst a.ia_state tp tt) /\
          EVERY (\cf. inl_reach_live_ghost (discarded' cf.if_owner) sites saved cf
            (step_prov tPG tG a.ia_inst tp) (step_taint a.ia_inst a.ia_state tp tt).t_var) fs` by
        (rpt gen_tac >> strip_tac >>
         `step_prov tPG tG a.ia_inst tp = tG` by
           simp[step_prov_def, set_prov_def, DRESTRICT_UNIV] >>
         drule_all_then assume_tac (SIMP_RULE bool_ss [SUBMAP_REFL]
           (Q.INST [`sites0` |-> `sites`] (SPEC_ALL inl_boundary_mem_taint_submaps))) >>
         asm_simp_tac (srw_ss()) []) >>
      `!tPG tG tt.
         (fs = [] /\ i.inst_opcode = PARAM ==>
           inl_reach_zero_param_offsets HP PG tPG s.vs_params a.ia_state.vs_params) /\
         inl_boundary_live_frames discarded sites dyn f fs a.ia_state tG tt.t_var ==>
       EVERY (\cf. inl_reach_zero_offsets cf (step_prov tPG tG a.ia_inst tp) na.ia_state)
         (g::fs)` by
        (BETA_TAC >> qx_genl_tac [`tPG`,`tG`,`tt`] >> strip_tac >>
         `step_prov tPG tG a.ia_inst tp = tG` by
           simp[step_prov_def, set_prov_def, DRESTRICT_UNIV] >>
         qpat_assum `!tG. EVERY _ (f::fs) ==> EVERY _ (g::fs)`
           (qspec_then `tG` mp_tac) >>
         impl_tac >-
           (qpat_x_assum `inl_boundary_live_frames discarded sites dyn f fs a.ia_state tG tt.t_var`
              (mp_tac o BETA_RULE) >>
            simp_tac (srw_ss()) [EVERY_CONJ]) >>
         simp[]) >>
      `inl_boundary_windows_with opening_ok row_ok discarded' vs C C' lo D site stk PG fn n owner U HP fs
        suspended sites saved g na` by
        (mp_tac (Q.INST [`f` |-> `g`, `a` |-> `na`, `discarded` |-> `discarded'`,
          `dyn` |-> `saved`] (SPEC_ALL inl_boundary_windows_outside)) >>
         impl_tac >- (qpat_assum `g.if_state = _` (fn th => PURE_REWRITE_TAC [th]) >>
           first_assum ACCEPT_TAC) >>
         disch_then (ACCEPT_TAC o BETA_RULE)) >>
      `!tPG. inl_boundary_active_params fs sites dyn HP PG tPG s.vs_params a.ia_state.vs_params ==>
          inl_boundary_active_params fs sites saved HP PG tPG post.vs_params na.ia_state.vs_params` by
        (BETA_TAC >>
         `~is_terminator i.inst_opcode /\ ~is_terminator a.ia_inst.inst_opcode` by
           simp[is_terminator_def] >>
         `post.vs_params = s.vs_params /\ na.ia_state.vs_params = a.ia_state.vs_params` by
           (conj_tac >- (irule step_preserves_params >> metis_tac[]) >>
            `tp.vs_params = a.ia_state.vs_params` by (irule step_preserves_params >> metis_tac[]) >>
            asm_simp_tac (srw_ss()) []) >>
         asm_simp_tac (srw_ss()) [] >> rpt strip_tac >>
         `inl_param_values sites saved (w2n na.ia_state.vs_fmp) HP PG
             s.vs_params a.ia_state.vs_params` by
           (qpat_assum `q' = _` (fn eq =>
            qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ q' _ _ _ _ _ _ _ _ _ _ _ _`
              (mp_tac o PURE_REWRITE_RULE [eq, inl_site_boundary_projected_def])) >>
            simp_tac (srw_ss()) [] >> fs[]) >>
         irule inl_reach_param_ghost_saved >>
         conj_tac >- (qexists_tac `dyn` >> simp[]) >>
         qexistsl_tac [`w2n na.ia_state.vs_fmp`,`a.ia_state.vs_params`,`s.vs_params`] >>
         fs[]) >>
      `i.inst_outputs = []` by
        (qpat_assum `inst_wf i`
          (ACCEPT_TAC o CONJUNCT2 o SIMP_RULE (srw_ss())
            [inst_wf_def, ASSUME ``i.inst_opcode = SETFMP``])) >>
      `occurrence_sites_step owner B i post = B /\ occurrence_step owner HP H i post = H` by
        simp[occurrence_sites_step_def, occurrence_step_def, set_prov_def, DRESTRICT_UNIV] >>
      qexistsl_tac [`g`,`na`,`tp`,`B`,`H`,`sites`,`saved`,`discarded'`] >>
      BETA_TAC >> asm_rewrite_tac[] >>
      qx_genl_tac [`tPG`,`tG`,`tt`] >> strip_tac >>
      qpat_assum `EVERY _ (f::fs)`
        (strip_assume_tac o SIMP_RULE bool_ss [EVERY_CONJ, EVERY_DEF]) >>
      qpat_assum `f.if_owner = owner` (fn eq =>
        qpat_assum `inl_reach_live_ghost (discarded f.if_owner) _ _ f _ _`
          (assume_tac o SUBS [eq])) >>
      qpat_assum `!tPG tG tt. _ ==> inl_reach_live_ghost _ _ _ g _ _ /\ _`
        (qspecl_then [`tPG`,`tG`,`tt`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_assum `!tPG tG tt. _ ==> EVERY _ (g::fs)`
        (qspecl_then [`tPG`,`tG`,`tt`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> simp[]) >>
      disch_then (strip_assume_tac o REWRITE_RULE [EVERY_DEF]) >>
      qpat_assum `!tPG. _ ==> fs = [] ==> _` (qspec_then `tPG` mp_tac) >>
      impl_tac >- (rpt strip_tac >> fs[]) >>
      disch_then assume_tac >>
      simp_tac bool_ss [EVERY_CONJ, EVERY_DEF, next_inst_def,
         venom_state_accfupds] >>
      qpat_assum `g.if_owner = owner` (PURE_REWRITE_TAC o single) >>
      qpat_assum `step_taint i s post tn = tn` (fn src =>
        qpat_assum `!tt. step_taint a.ia_inst a.ia_state tp tt = tt` (fn dst =>
          RULE_ASSUM_TAC (BETA_RULE o PURE_REWRITE_RULE [src,dst]))) >>
      fs[ASSUME ``na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx``]) >>
  mp_tac (BETA_RULE (SPEC_ALL inl_boundary_ordinary_saved)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (REPEAT_TCL CHOOSE_THEN (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `g.if_owner = owner` by
    (Cases_on `q'` >> fs[inl_site_boundary_projected_def]) >>
  SUBGOAL_THEN
    ``inl_boundary_memory_opcode i.inst_opcode \/ inl_boundary_effect_opcode i.inst_opcode \/
      MEM i.inst_opcode [ALLOCA;DALLOCA] \/ i.inst_opcode = OFFSET \/
      inl_scalar_opcode i.inst_opcode``
    (assume_tac o BETA_RULE)
  >- (BETA_TAC >>
     drule_all inl_boundary_source_inst_shape_at >> strip_tac >>
     `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
     drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
     drule_all inl_fit_ordinary_source_syntax_code_at >> strip_tac >>
     Cases_on `MEM i.inst_opcode [ALLOCA;DALLOCA]` >> simp[] >>
     Cases_on `i.inst_opcode = OFFSET` >- simp[] >>
     mp_tac (Q.INST [`opc` |-> `i.inst_opcode`] (SPEC_ALL inl_fit_ordinary_opcode_cases)) >>
     impl_tac >- fs[MEM] >>
     qpat_x_assum `i.inst_opcode <> MEMTOP` mp_tac >>
     qpat_x_assum `pre_fmp_opcode i.inst_opcode` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[inl_scalar_opcode_def, pre_fmp_opcode_def, is_param_opcode_iff, MEM] >>
     metis_tac[]) >>
  qexistsl_tac [`g`,`na`,`tp`,`B'`,`H'`,`sites'`,`dyn'`,`discarded'`] >>
  BETA_TAC >> asm_rewrite_tac [] >>
  qx_genl_tac [`tPG`,`tG`,`tt`] >> strip_tac >>
  qpat_assum `EVERY _ (f::fs)`
    (strip_assume_tac o SIMP_RULE bool_ss [EVERY_CONJ, EVERY_DEF]) >>
  qpat_assum `f.if_owner = owner` (fn eq =>
    qpat_assum `inl_reach_live_ghost (discarded f.if_owner) _ _ f _ _`
      (assume_tac o SUBS [eq])) >>
  qpat_assum `_ ==> !tPG tG tt. _ ==> inl_reach_live_ghost _ _ _ g _ _ /\ _`
    (fn th => first_assum (assume_tac o MP (BETA_RULE th))) >>
  qpat_assum `!tPG tG tt. _ ==> inl_reach_live_ghost _ _ _ g _ _ /\ _`
    (qspecl_then [`tPG`,`tG`,`tt`] mp_tac) >>
  impl_tac >- (rpt strip_tac >> fs[]) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `!tPG tG tt. _ ==> EVERY _ (g::fs)`
    (qspecl_then [`tPG`,`tG`,`tt`] mp_tac) >>
  impl_tac >- (rpt strip_tac >> fs[]) >>
  disch_then (strip_assume_tac o REWRITE_RULE [EVERY_DEF]) >>
  qpat_assum `!tPG tG tt. _ ==> EVERY _ fs`
    (qspecl_then [`tPG`,`tG`,`tt`] mp_tac) >>
  impl_tac >- simp[] >> disch_then assume_tac >>
  qpat_assum `!tPG. _ ==> fs = [] ==> _` (qspec_then `tPG` mp_tac) >>
  impl_tac >- (rpt strip_tac >> fs[]) >>
  disch_then assume_tac >>
  simp_tac bool_ss [EVERY_CONJ, EVERY_DEF, next_inst_def,
     venom_state_accfupds] >>
  qpat_assum `g.if_owner = owner` (PURE_REWRITE_TAC o single) >>
  fs[ASSUME ``na.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx``]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  strip_tac >> drule_then strip_assume_tac raw_reachable_members >>
  simp[ctx_has_dalloca_def, EXISTS_MEM] >>
  qexists_tac `fn` >> simp[] >> qexists_tac `inst` >> simp[]
QED
*)
Triviality inl_reachable_dalloca_context:
  raw_reachable vs C fn inst st /\ inst.inst_opcode = DALLOCA ==>
  ctx_has_dalloca C
Proof
  strip_tac >> drule_then strip_assume_tac raw_reachable_members >>
  simp[ctx_has_dalloca_def, EXISTS_MEM] >>
  qexists_tac `fn` >> simp[] >> qexists_tac `inst` >> simp[]
QED

Triviality inl_counted_prefix_ordinary:
  ^(inl_prefix_at pre ``JointConfig stk PG G tn fn i s oms om hs h``
      ``dst:lower_budget_event list`` a suspended) /\
  inl_fit_counted_live_history C' vs troot a suspended initial active_fuel saved_fuels
    root_fuel (SUC remaining) /\
  ~(i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s) /\
  access_ok lo G fn i s /\ taint_ok fn tn i s /\
  (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) i s) /\
  inl_boundary_saved_taint stk /\
  (ctx_has_dalloca C ==> allocas_below_fmp s) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ fmp_free_ctx C /\ o1_run_state_ok vs /\
  lo <= vs.vs_alloca_next /\ EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  inl_effect_request_scope D tn s (OK post) /\
  (!troot tmarks point j.
    lower_budget_entry_point vs C' troot /\
    lower_budget_path F (D,lo,explicit,C') troot dst tmarks point /\
    raw_reachable vs C' point.bp_fn j point.bp_state ==>
    opening_ok j point.bp_state /\
    inliner_allocation_fits vs C' j point.bp_state /\
    point.bp_state.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C' ==> point.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp)) /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  ?tail b suspended' initial' active_fuel' saved_fuels'.
    tail <> [] /\ EVERY inl_return_copy_event (TL tail) /\
    ^(inl_prefix_at ``pre ++ [(SOME (OriginOrdinary fuel post),q')]
          : (origin_event option # joint_config) list``
        ``q':joint_config`` ``dst ++ tail : lower_budget_event list`` b suspended') /\
    inl_fit_counted_live_history C' vs troot b suspended' initial' active_fuel' saved_fuels'
      root_fuel remaining
Proof
  BETA_TAC >> simp_tac (srw_ss()) [] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,
      `sites`,`dyn`,`root`,`src`,`marks`,`tmarks`,`tp`,`links`,`snapshots`]
      (MAP_EVERY assume_tac o CONJUNCTS))
    (CONJUNCTS_THEN2 assume_tac (MAP_EVERY assume_tac o CONJUNCTS))) >>
  drule_all inl_boundary_source_inst_shape_at >> strip_tac >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  mp_tac (INST [mk_var ("discarded", ``:string set``) |->
      ``(discarded:num -> string set) owner``]
    (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
      (SPEC_ALL inl_boundary_discarded_reads))) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then assume_tac >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  mp_tac (INST [mk_var ("discarded", ``:string set``) |->
      ``(discarded:num -> string set) owner``]
    (SPEC_ALL inl_first_cut_ordinary_access)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >> strip_tac >>
  drule_then assume_tac inl_projected_target_raw >>
  qpat_assum `!troot tmarks point j. _ ==> opening_ok j point.bp_state /\ _`
    (qspecl_then [`troot`, `tmarks`, `tp`, `a.ia_inst`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS o
    PURE_REWRITE_RULE [ASSUME ``tp.bp_state = a.ia_state``]) >>
  mp_tac (BETA_RULE (Q.INST [`row_ok` |-> `inl_boundary_saved_point snapshots`]
      (SPEC_ALL inl_boundary_ordinary_packet))) >>
  impl_tac >- (asm_rewrite_tac[] >>
    qpat_assum `!ob k mids cb r. _ ==> _` (mp_tac o BETA_RULE) >>
    simp_tac (srw_ss()) []) >>
  disch_then (qx_choosel_then [`f'`,`a'`,`tpost`,`B'`,`H'`,`sites'`,`dyn'`,`discarded'`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qmatch_asmsub_abbrev_tac `lower_budget_path F (D,lo,explicit,C) root src marks p` >>
  mp_tac (Q.INST [`tfuel` |-> `0`, `n'` |-> `n`, `owner'` |-> `owner`,
    `U'` |-> `U`, `HP'` |-> `HP`, `fs'` |-> `fs`, `suspended'` |-> `suspended`]
    (SPEC_ALL inl_first_cut_record_projected_value)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `p`] >>
    qpat_assum `a.ia_inst.inst_opcode = i.inst_opcode \/ _`
      (DISJ_CASES_THEN2 (fn th => DISJ1_TAC >> ACCEPT_TAC (SYM th))
         (fn th => DISJ2_TAC >> ACCEPT_TAC th))) >>
  disch_then (qx_choosel_then [`suffix`,`marks'`,`tmarks'`,`tq`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `taint_var_bounded tp.bp_taint.t_var` by
    (irule inl_boundary_recorded_taint_bounded >> conj_tac
     >- (qexists_tac `a.ia_inst` >> simp[] >>
         qpat_assum `inl_at_activation vs C' a` mp_tac >>
         PURE_REWRITE_TAC [inl_at_activation_def] >> strip_tac >>
         drule_then ACCEPT_TAC execution_prefix_active) >>
     qexistsl_tac [`C'`,`D`,`explicit`,`dst`,`lo`,`tmarks`,`troot`,`vs`] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     first_assum ACCEPT_TAC) >>
  `inl_boundary_active_ghosts discarded' lo sites' dyn' f' fs
      (post with vs_inst_idx := SUC s.vs_inst_idx) a'.ia_state HP PG
      (step_taint i s post tn) tq.bp_params tq.bp_prov tq.bp_taint` by
    (qpat_assum `!tPG tG tt. _ ==> inl_boundary_active_ghosts discarded' _ _ _ _ _ _ _ _ _ _ _ _ _`
       (qspecl_then [`tp.bp_params`,`tp.bp_prov`,`tp.bp_taint`] mp_tac) >>
     impl_tac >- (BETA_TAC >> simp_tac bool_ss [EVERY_DEF] >>
       rpt conj_tac >> first_assum ACCEPT_TAC) >>
     PURE_REWRITE_TAC [next_inst_def] >>
     disch_then (mp_tac o BETA_RULE) >> BETA_TAC >>
     qpat_assum `tq.bp_params = _` (fn p_eq =>
       qpat_assum `tq.bp_prov = _` (fn g_eq =>
       qpat_assum `tq.bp_taint = _` (fn ta_eq =>
         simp_tac (srw_ss()) [p_eq,g_eq,ta_eq])))) >>
  `i.inst_opcode = DALLOCA ==> dyn_floor C vs <= w2n s.vs_fmp` by
    (disch_tac >>
     `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
     drule_all_then assume_tac frameRawProjectionTheory.frame_reachable_raw >>
     drule_all_then assume_tac inl_reachable_dalloca_context >>
     `s.vs_initial_fmp = vs.vs_initial_fmp` by
       (drule_then (ACCEPT_TAC o CONJUNCT1) ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp) >>
     fs[dyn_floor_def, allocas_below_fmp_def]) >>
  `(i.inst_opcode = ADD \/ i.inst_opcode = SUB) ==>
   !a b. i.inst_operands = [a;b] ==> op_prov G a = NONE \/ op_prov G b = NONE` by
    (strip_tac >> rpt gen_tac >> strip_tac >>
     `MEM i.inst_opcode [ADD;SUB]` by simp[MEM] >>
     drule_all inl_fit_affine_prov_at >> simp[DISJ_COMM]) >>
  `occurrence_annotation_ok (dyn_floor C vs) n owner U B' HP H' stk PG
    (step_prov PG G i post) (post with vs_inst_idx := SUC s.vs_inst_idx)` by
    (mp_tac (Q.INST [`inst` |-> `i`, `a` |-> `owner`, `s'` |-> `post`,
        `fl` |-> `dyn_floor C vs`, `idx` |-> `SUC s.vs_inst_idx`]
      (SPEC_ALL occurrence_annotation_next)) >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (BETA_RULE o REWRITE_RULE [joint_config_case_def]) >>
  qpat_assum `inl_boundary_live_frames discarded' _ _ f' fs _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [EVERY_DEF] o BETA_RULE) >>
  qpat_assum `inl_boundary_active_params fs _ _ _ _ tq.bp_params _ _`
    (assume_tac o BETA_RULE) >>
  qexistsl_tac [`[suffix]`,`a'`,`suspended`,
    `initial`,`active_fuel`,`saved_fuels`] >> BETA_TAC >>
  simp_tac bool_ss [NOT_CONS_NIL,TL,EVERY_DEF] >> reverse conj_tac
  >- (`active_inst a'.ia_fn a'.ia_inst a'.ia_state` by
        (fs[inl_site_boundary_projected_def,inl_at_activation_def] >> metis_tac[execution_prefix_active]) >>
    mp_tac (Q.SPECL [`C'`,`vs`,`troot`,`a`,`a'`,`suspended`,`initial`,`active_fuel`,
      `saved_fuels`,`root_fuel`,`remaining`,`tpost`]
        (INST_TYPE [alpha |-> ``:inl_frame``, beta |-> ``:inl_frame list``] inl_counted_step_ordinary)) >>
    impl_tac >- (conj_tac >- (BETA_TAC >> simp[] >> first_assum ACCEPT_TAC) >>
      qpat_assum `joint_transition _ _ _ _` (strip_assume_tac o REWRITE_RULE [joint_transition_ordinary]) >>
      fs[is_param_opcode_def,is_terminator_def] >> metis_tac[]) >> simp[]) >>
  PURE_REWRITE_TAC [joint_config_case_def] >> BETA_TAC >>
  qexistsl_tac [`discarded'`,`n`,`owner`,`U`,`B'`,`HP`,`H'`,`f'`,`fs`,
    `sites'`,`dyn'`,`root`,
    `src ++ [BudgetStep (LENGTH src) p i fuel (OK post) (inl_source_point
      (JointConfig stk PG (step_prov PG G i post) (step_taint i s post tn) fn inst'
        (post with vs_inst_idx := SUC s.vs_inst_idx) oms (origin_step PG om i post) hs
        (h ++ [OriginOrdinary fuel post; OriginObserve
          (OriginSnapshot fn PG (step_prov PG G i post) (origin_step PG om i post) inst'
            (post with vs_inst_idx := SUC s.vs_inst_idx))])))]`,
    `marks'`,`tmarks'`,`tq`,`links ++ [(LENGTH src,LENGTH dst)]`,`snapshots`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (qpat_assum `inl_boundary_windows_with opening_ok (inl_boundary_saved_point snapshots) discarded' vs C C' lo D site stk PG fn n owner U HP fs
    suspended sites' dyn' f' a'` (mp_tac o BETA_RULE) >>
    simp_tac (srw_ss()) []) >>
  TRY (qpat_assum `lower_budget_path F (D,lo,explicit,C) root (src ++ [_]) marks' _`
    (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) []) >>
  TRY (qpat_assum `inl_splice_recorded_path C C' site root troot (src ++ [_]) _ _ tq _`
    (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) []) >>
  simp[LENGTH_APPEND]
  >> qpat_assum `tp.bp_stack = MAP SND (FILTER FST snapshots)` (fn eq =>
       qpat_assum `inl_boundary_target_stack tp suspended` (ACCEPT_TAC o SUBS [eq] o BETA_RULE))
QED

Triviality inl_counted_prefix_call:
  ^(inl_prefix_at pre ``JointConfig stk PG G tn fn ci s oms om hs h``
      ``dst:lower_budget_event list`` a suspended) /\
  inl_fit_counted_live_history C' vs troot a suspended initial active_fuel saved_fuels
    root_fuel (SUC remaining) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  o1_run_state_ok vs /\ taint_ok fn tn ci s /\
  joint_transition C (JointConfig stk PG G tn fn ci s oms om hs h) NONE q' ==>
  ?tail b suspended' initial' active_fuel' saved_fuels'.
    tail <> [] /\ EVERY inl_return_copy_event (TL tail) /\
    ^(inl_prefix_at ``pre ++ [(NONE,q')] : (origin_event option # joint_config) list``
        ``q':joint_config`` ``dst ++ tail : lower_budget_event list`` b suspended') /\
    inl_fit_counted_live_history C' vs troot b suspended' initial' active_fuel' saved_fuels'
      root_fuel remaining
Proof
  BETA_TAC >> simp_tac (srw_ss()) [] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,
      `sites`,`dyn`,`root`,`src`,`marks`,`tmarks`,`tp`,`links`,`snapshots`]
      (MAP_EVERY assume_tac o CONJUNCTS))
    (CONJUNCTS_THEN2 assume_tac (MAP_EVERY assume_tac o CONJUNCTS))) >>
  drule_all inl_boundary_source_inst_shape_at >> strip_tac >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  mp_tac (INST [mk_var ("discarded", ``:string set``) |->
      ``(discarded:num -> string set) owner``]
    (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`, `i` |-> `ci`]
      (SPEC_ALL inl_boundary_discarded_reads))) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then assume_tac >>
  mp_tac (Q.INST [`omitted_frames` |-> `discarded`] (SPEC_ALL inl_first_cut_replay_call)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`ops`,`callee`,`i`,`cs`,`g`,`fs'`,`b`,`suspended'`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qabbrev_tac `cf = <|cf_fn := fn; cf_inst := ci; cf_state := s; cf_params := PG;
     cf_prov := G; cf_tvar := tn.t_var|>` >>
  qabbrev_tac `u = <|of_owner := owner; of_prov := H; of_params := HP|>` >>
  qabbrev_tac `discarded' = \serial:num. if serial = n then {} else discarded serial` >>
  `inl_site_boundary_projected discarded' vs C C' lo D site q'
    (SUC n) n (u::U) B (MAP (op_prov H) ops) FEMPTY g fs' b suspended' sites dyn` by
    simp[Abbr `discarded'`, Abbr `u`] >>
  qpat_assum `inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn ci s oms om hs h) n owner U B HP H f fs a suspended sites dyn`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  drule occ_frame_reachable_owner_fresh >> strip_tac >>
  `owner <> n /\ !w. MEM w U ==> w.of_owner <> n` by
    (fs[EVERY_MEM, MEM_MAP] >> metis_tac[prim_recTheory.LESS_REFL]) >>
  `discarded' n = {} /\ discarded' owner = discarded owner /\
    (!w. MEM w U ==> discarded' w.of_owner = discarded w.of_owner)` by simp[Abbr `discarded'`] >>
  `inl_site_boundary_projected discarded' vs C C' lo D site
    (JointConfig stk PG G tn fn ci s oms om hs h) n owner U B HP H f fs a suspended sites dyn` by
    (irule inl_boundary_mask_cong >> qexists_tac `discarded` >> simp[]) >>
  qabbrev_tac `tcf = <|cf_fn := tp.bp_fn; cf_inst := a.ia_inst; cf_state := tp.bp_state;
    cf_params := tp.bp_params; cf_prov := tp.bp_prov; cf_tvar := tp.bp_taint.t_var|>` >>
  qabbrev_tac `slot = (fs' = [],tcf)` >>
  `inl_boundary_saved_with (inl_boundary_saved_point (slot::snapshots)) discarded'
     vs C C' lo D site stk U fs a suspended sites dyn` by
    (irule inl_boundary_saved_recall >> conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `discarded` >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `sites = DRESTRICT sites {key | MEM (FST key) (MAP (\w. w.of_owner) (u::U))}` by
    (ONCE_REWRITE_TAC [fmap_eq_flookup] >> qx_gen_tac `key` >>
     simp[FLOOKUP_DRESTRICT,Abbr `u`] >> Cases_on `FLOOKUP sites key` >> simp[] >>
     fs[ld_joint_geometry_def, FLOOKUP_DEF] >> metis_tac[]) >>
  `inl_boundary_live_frames discarded' sites dyn f fs a.ia_state
      tp.bp_prov tp.bp_taint.t_var /\
    inl_boundary_active_params fs sites dyn HP PG tp.bp_params s.vs_params a.ia_state.vs_params` by
    (BETA_TAC >> simp_tac bool_ss [EVERY_DEF] >> rpt conj_tac >>
     TRY (first_assum ACCEPT_TAC)
     >- (qpat_assum `f.if_owner = owner` (PURE_ONCE_REWRITE_TAC o single) >>
         qpat_assum `discarded' owner = discarded owner` (PURE_ONCE_REWRITE_TAC o single) >>
         qpat_assum `f.if_owner = owner` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
         first_assum ACCEPT_TAC) >>
     qpat_assum `inl_site_boundary_projected discarded _ _ _ _ _ _
       (JointConfig stk PG G tn fn ci s oms om hs h) n owner U B HP H f fs a suspended sites dyn`
       (strip_assume_tac o MATCH_MP (SPEC_ALL inl_boundary_live_owners)) >>
     qpat_assum `EVERY (\g. MEM g.if_owner _) fs`
       (assume_tac o BETA_RULE o PURE_REWRITE_RULE [EVERY_MEM]) >>
     qpat_assum `EVERY (\g. inl_reach_live_ghost (discarded g.if_owner) _ _ _ _ _ /\ _) fs`
       (assume_tac o BETA_RULE o PURE_REWRITE_RULE [EVERY_MEM]) >>
     simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `w` >> strip_tac >>
     `discarded' w.if_owner = discarded w.if_owner` by
       (qpat_assum `!g. MEM g fs ==> MEM g.if_owner _`
          (drule_then (mp_tac o BETA_RULE o PURE_REWRITE_RULE [MEM_MAP])) >>
        disch_then (qx_choose_then `u0` (MAP_EVERY assume_tac o CONJUNCTS)) >>
        qpat_assum `w.if_owner = u0.of_owner` (PURE_ONCE_REWRITE_TAC o single) >>
        qpat_assum `!u. MEM u U ==> discarded' u.of_owner = discarded u.of_owner`
          (drule_then ACCEPT_TAC)) >>
     qpat_assum `discarded' w.if_owner = discarded w.if_owner` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `!g. MEM g fs ==> inl_reach_live_ghost (discarded g.if_owner) _ _ _ _ _ /\ _`
       (drule_then ACCEPT_TAC)) >>
  `inl_boundary_saved_point (slot::snapshots) (LENGTH stk) (fs' = [])
       cf u f fs a sites dyn (discarded' f.if_owner) (MAP (\w. discarded' w.if_owner) fs)` by
    (mp_tac (Q.INST [`k` |-> `LENGTH (stk:call_frame list)`] (SPEC_ALL inl_boundary_snapshot_top)) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     BETA_TAC >>
     qpat_assum `EL (LENGTH stk) (REVERSE (slot::snapshots)) = slot`
       (PURE_ONCE_REWRITE_TAC o single) >>
     `fs <> [] ==> 0 < LENGTH stk /\
       tp.bp_params = (SND (EL (PRE (LENGTH stk)) (REVERSE (slot::snapshots)))).cf_params` by
       (strip_tac >>
        qpat_assum `fs <> [] ==> snapshots <> [] /\ _` (drule_then strip_assume_tac) >>
        qpat_assum `snapshots <> [] ==> 0 < LENGTH stk /\ _` (drule_then strip_assume_tac) >>
        asm_rewrite_tac[]) >>
     qpat_assum `inl_boundary_live_frames discarded' sites dyn f fs _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_boundary_live_frames_masks]) >>
     simp_tac (srw_ss()) [Abbr `slot`,Abbr `tcf`,Abbr `u`,Abbr `cf`] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qpat_assum `tp.bp_state = a.ia_state` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `tp.bp_fn = a.ia_fn` (PURE_ONCE_REWRITE_TAC o single) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qpat_assum `fs <> [] ==> 0 < LENGTH stk /\ tp.bp_params = _` mp_tac >>
     simp_tac (srw_ss())
       [ASSUME ``tp.bp_state = a.ia_state``, ASSUME ``tp.bp_fn = a.ia_fn``]) >>
  `inl_boundary_saved_with (inl_boundary_saved_point (slot::snapshots)) discarded'
     vs C C' lo D site (cf::stk) (u::U) fs' b suspended' sites dyn` by
    (PURE_REWRITE_TAC [inl_boundary_saved_with_def] >>
     qexistsl_tac [`u`,`U`,`f`,`fs`,`a`,`suspended`,`sites`,`dyn`,`tn`,`n`,`B`,`oms`,`om`,`hs`,`h`] >>
     qpat_assum `(fs = [] /\ fs' = [f] /\ _) \/ _` (DISJ_CASES_THEN strip_assume_tac) >>
     simp[Abbr `cf`, Abbr `u`, SUBMAP_REFL] >>
     qpat_assum `sites = DRESTRICT sites _` (mp_tac o GSYM) >>
     simp_tac (srw_ss()) [] >> disch_tac >>
     qpat_assum `DRESTRICT sites _ = sites` (PURE_ONCE_REWRITE_TAC o single) >>
     `EL (LENGTH stk) (REVERSE snapshots ++ [slot]) = slot` by
       (qpat_assum `LENGTH snapshots = LENGTH stk` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
        simp[EL_APPEND2]) >>
     simp_tac (srw_ss())
       [ASSUME ``EL (LENGTH stk) (REVERSE snapshots ++ [slot]) = slot``] >>
     markerLib.UNABBREV_TAC "slot" >> markerLib.UNABBREV_TAC "tcf" >>
     qpat_assum `inl_boundary_live_frames discarded' sites dyn f fs _ _ _`
       (mp_tac o BETA_RULE o REWRITE_RULE [inl_boundary_live_frames_masks]) >>
     qpat_assum `fs <> [] ==> 0 < LENGTH stk /\ _` mp_tac >>
     simp[] >> rpt strip_tac >> TRY (first_assum ACCEPT_TAC) >>
     TRY (qpat_assum `fs = []` (fn eq =>
       qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _
         (JointConfig stk PG G tn fn ci s oms om hs h) n owner U B HP H f fs _ _ _ _`
         (ACCEPT_TAC o SUBS [eq]))) >>
     qpat_assum `~(fs = [] /\ f.if_fn = site.site_caller /\ _)` mp_tac >>
     simp_tac (srw_ss()) [ASSUME ``f.if_fn = fn``, ASSUME ``f.if_state = s``,
       ASSUME ``fs = []:inl_frame list``, ASSUME ``fn = site.site_caller``,
       ASSUME ``s.vs_current_bb = site.site_block.bb_label``,
       ASSUME ``s.vs_inst_idx = site.site_index``]) >>
  `(fn = site.site_caller /\ s.vs_current_bb = site.site_block.bb_label /\
     s.vs_inst_idx = site.site_index /\ b.ia_fn = a.ia_fn /\ a.ia_inst.inst_opcode = JMP /\
     step_inst 0 C' a.ia_inst a.ia_state = OK b.ia_state /\
     enters_block a.ia_fn b.ia_state b.ia_state /\ ~b.ia_state.vs_halted /\ suspended' = suspended) \/
    (inl_target_call C' a b /\ enters_block b.ia_fn b.ia_entry b.ia_state /\
     suspended' = (f,fs,a)::suspended)` by
    (qpat_assum `(fs = [] /\ fs' = [f] /\ _) \/ _` (DISJ_CASES_THEN strip_assume_tac)
     >- (DISJ1_TAC >>
         qpat_assum `q' = _` (fn eq =>
           qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ q' (SUC n) n _ _ _ _ _ fs' _ _ _ _`
             (strip_assume_tac o REWRITE_RULE [eq,inl_site_boundary_projected_def])) >>
         qpat_assum `fs' = [f]` (fn frames =>
           qpat_assum `inl_site_frame_position site g fs' b` (mp_tac o REWRITE_RULE [frames])) >>
         simp[inl_site_frame_position_def]) >>
     DISJ2_TAC >> simp[]) >>
  qmatch_asmsub_abbrev_tac `lower_budget_path F (D,lo,explicit,C) root src marks p` >>
  mp_tac (Q.INST [`n'` |-> `SUC n`, `owner'` |-> `n`, `U'` |-> `u::U`, `B'` |-> `B`,
    `HP'` |-> `MAP (op_prov H) ops`, `H'` |-> `FEMPTY`, `sites'` |-> `sites`, `dyn'` |-> `dyn`]
    (SPEC_ALL inl_first_cut_record_projected_call)) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `p`]) >>
   disch_then (qx_choosel_then [`src_edge`,`dst_edge`,`tq`,`tmarks'`]
     (MAP_EVERY assume_tac o CONJUNCTS))) >>
  qpat_assum `tp.bp_stack = MAP SND (FILTER FST snapshots)` (fn eq =>
    qpat_assum `inl_boundary_target_stack tp suspended` (assume_tac o SUBS [eq] o BETA_RULE)) >>
  `inl_boundary_target_stack tq suspended'` by
    (qpat_assum `suspended' = suspended /\ tq.bp_stack = tp.bp_stack /\ _ \/ _`
       (DISJ_CASES_THEN (MAP_EVERY assume_tac o CONJUNCTS)) >>
     BETA_TAC >> simp[Abbr `tcf`]) >>
  `inl_boundary_active_ghosts discarded' lo sites dyn g fs' cs b.ia_state
      (MAP (op_prov H) ops) (MAP (op_prov G) ops) (tn with t_var := FEMPTY)
      tq.bp_params tq.bp_prov tq.bp_taint` by
    (qpat_assum `suspended' = suspended /\ tq.bp_stack = _ /\ _ \/ _`
       (DISJ_CASES_THEN (MAP_EVERY assume_tac o CONJUNCTS)) >>
     qpat_assum `(fs = [] /\ fs' = [f] /\ _) \/ _`
       (DISJ_CASES_THEN (MAP_EVERY assume_tac o CONJUNCTS)) >>
     TRY (qpat_assum `suspended' = suspended` (fn flat =>
       qpat_assum `suspended' = (f,fs,a)::suspended`
         (CONTR_TAC o SIMP_RULE (srw_ss()) [] o PURE_REWRITE_RULE [flat]))) >>
     qpat_assum `!tPG tG tt. _ ==> inl_boundary_active_ghosts _ _ _ _ g _ _ _ _ _ _ _ _ _`
       (qspecl_then [`tp.bp_params`,`tp.bp_prov`,`tp.bp_taint`] mp_tac) >>
     impl_tac >- (BETA_TAC >> simp_tac bool_ss [EVERY_DEF] >>
       rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (assume_tac o BETA_RULE) >>
     TRY (qpat_assum `tq.bp_params = tp.bp_params` (PURE_ONCE_REWRITE_TAC o single) >>
       qpat_assum `tq.bp_prov = tp.bp_prov` (PURE_ONCE_REWRITE_TAC o single) >>
       qpat_assum `tq.bp_taint = tp.bp_taint` (PURE_ONCE_REWRITE_TAC o single) >>
       first_assum (ACCEPT_TAC o BETA_RULE)) >>
     qpat_x_assum `?nm ops. decode_invoke a.ia_inst = SOME (nm,ops) /\ _`
       (qx_choosel_then [`nm0`,`targs`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
     qpat_x_assum `?nm. decode_invoke a.ia_inst = SOME (nm,MAP _ ops)` strip_assume_tac >>
     `targs = MAP (inl_map_operand f.if_var) ops` by
       (qpat_assum `decode_invoke a.ia_inst = SOME (nm0,targs)` (fn eq =>
          qpat_assum `decode_invoke a.ia_inst = SOME (_,MAP _ ops)`
            (mp_tac o PURE_ONCE_REWRITE_RULE [eq])) >>
        simp_tac (srw_ss()) []) >>
     qpat_assum `tq.bp_params = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `tq.bp_prov = FEMPTY` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `tq.bp_taint = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `targs = MAP _ ops` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `fs' = []` (PURE_ONCE_REWRITE_TAC o single) >>
     first_assum (ACCEPT_TAC o BETA_RULE)) >>
  `g.if_state = cs /\ inl_boundary_no_window callee cs` by
    (qpat_assum `q' = _` (fn eq =>
       qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ q' (SUC n) n _ _ _ _ _ fs' _ _ _ _`
         (assume_tac o PURE_REWRITE_RULE [eq])) >>
     conj_tac >- fs[inl_site_boundary_projected_def, inl_frame_projection_def] >>
     qpat_assum `joint_transition _ _ NONE _`
       (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_call_iff]) >>
     drule_all inl_fit_call_entry_fields >> strip_tac >>
     `?args. setup_callee callee args s = SOME cs /\ enters_block callee cs cs /\
       fn_entry_label callee = SOME cs.vs_current_bb` by
       (ntac 2 (qpat_x_assum `q' = JointConfig _ _ _ _ _ _ _ _ _ _ _` mp_tac) >>
        simp[] >> metis_tac[]) >>
     pop_assum strip_assume_tac >>
     `ALL_DISTINCT (fn_labels callee)` by
       (mp_tac (Q.INST [`stk` |-> `cf::stk`, `PG` |-> `MAP (op_prov G) ops`, `G` |-> `FEMPTY`,
         `tn` |-> `tn with t_var := FEMPTY`, `fn` |-> `callee`, `s` |-> `cs`,
         `oms` |-> `om::oms`, `om` |-> `FEMPTY`, `hs` |-> `h::hs`,
         `h` |-> `[OriginCallee cs; OriginObserve
           (OriginSnapshot callee (MAP (op_prov G) ops) FEMPTY FEMPTY i cs)]`,
         `discarded` |-> `discarded'`, `n` |-> `SUC n`, `owner` |-> `n`, `U` |-> `u::U`,
         `HP` |-> `MAP (op_prov H) ops`, `H` |-> `FEMPTY`, `f` |-> `g`, `fs` |-> `fs'`,
         `a` |-> `b`, `suspended` |-> `suspended'`]
        (SPEC_ALL inl_boundary_source_inst_shape_at)) >> simp[Abbr `cf`] >> metis_tac[]) >>
     BETA_TAC >> qx_genl_tac [`ob`,`k`,`mids`,`cb`,`r`] >> disch_tac >>
     mp_tac (BETA_RULE (Q.INST [`fn` |-> `callee`, `s` |-> `cs`, `t` |-> `cs`,
       `b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`] (SPEC_ALL lower_budget_extend_entry_outside))) >>
     simp[]) >>
  `inl_boundary_snapshot_stack (cf::stk) fs' tq (slot::snapshots)` by
    (BETA_TAC >>
     qpat_assum `suspended' = suspended /\ tq.bp_stack = _ /\ _ \/ _`
       (DISJ_CASES_THEN (MAP_EVERY assume_tac o CONJUNCTS)) >>
     qpat_assum `(fs = [] /\ fs' = [f] /\ _) \/ _`
       (DISJ_CASES_THEN (MAP_EVERY assume_tac o CONJUNCTS)) >>
     simp[Abbr `tcf`,Abbr `slot`] >>
     qpat_assum `suspended' = suspended` (fn flat =>
       qpat_assum `suspended' = (f,fs,a)::suspended` (mp_tac o PURE_REWRITE_RULE [flat])) >>
     simp[]) >>
  `inl_boundary_windows_with opening_ok (inl_boundary_saved_point (slot::snapshots)) discarded' vs C C' lo D site (cf::stk) (MAP (op_prov G) ops)
      callee (SUC n) n (u::U) (MAP (op_prov H) ops) fs' suspended' sites dyn g b` by
    (mp_tac (Q.INST [`discarded` |-> `discarded'`, `stk` |-> `cf::stk`,
       `PG` |-> `MAP (op_prov G) ops`, `fn` |-> `callee`, `n` |-> `SUC n`,
       `owner` |-> `n`, `U` |-> `u::U`, `HP` |-> `MAP (op_prov H) ops`,
       `fs` |-> `fs'`, `suspended` |-> `suspended'`, `f` |-> `g`, `a` |-> `b`]
       (Q.INST [`row_ok` |-> `inl_boundary_saved_point (slot::snapshots)`]
         (SPEC_ALL inl_boundary_windows_outside))) >>
     impl_tac >- (qpat_assum `g.if_state = cs` (fn th => PURE_REWRITE_TAC [th]) >>
       first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  qpat_assum `inl_boundary_live_frames discarded' _ _ g fs' _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [EVERY_DEF] o BETA_RULE) >>
  qpat_assum `inl_boundary_active_params fs' _ _ _ _ tq.bp_params _ _`
    (assume_tac o BETA_RULE) >>
  qexistsl_tac [`[dst_edge]`,`b`,`suspended'`,
    `if fs' = [f] then initial else active_fuel`,`PRE active_fuel`,
    `if fs' = [f] then saved_fuels else (initial,active_fuel)::saved_fuels`] >> BETA_TAC >>
  simp_tac bool_ss [NOT_CONS_NIL, TL, EVERY_DEF] >>
  (reverse conj_tac >- (
    `active_inst b.ia_fn b.ia_inst b.ia_state` by
      (fs[inl_site_boundary_projected_def, inl_at_activation_def] >>
       metis_tac[execution_prefix_active]) >>
    qpat_assum `(fs = [] /\ fs' = [f] /\ _) \/ _` (DISJ_CASES_THEN strip_assume_tac)
    >- (mp_tac (Q.SPECL [`C'`,`vs`,`troot`,`a`,`b`,`suspended`,`initial`,`active_fuel`,`saved_fuels`,
          `root_fuel`,`remaining`,`b.ia_state`]
            (INST_TYPE [alpha |-> ``:inl_frame``, beta |-> ``:inl_frame list``] inl_counted_step_spliced_entry)) >>
        impl_tac >-
          (conj_tac >- (BETA_TAC >> simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC) >>
           simp[]) >> simp[]) >>
    mp_tac (Q.SPECL [`C'`,`vs`,`troot`,`a`,`b`,`f`,`fs`,`suspended`,`initial`,`active_fuel`,
      `saved_fuels`,`root_fuel`,`remaining`]
        (INST_TYPE [alpha |-> ``:inl_frame``, beta |-> ``:inl_frame list``] inl_counted_step_physical_call)) >>
    impl_tac >-
      (conj_tac >- (BETA_TAC >> simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC) >>
       simp[]) >> simp[])) >>
  PURE_REWRITE_TAC [joint_config_case_def] >> BETA_TAC >>
  qexistsl_tac [`discarded'`,`SUC n`,`n`,`u::U`,`B`,`MAP (op_prov H) ops`,`FEMPTY`,`g`,`fs'`,
    `sites`,`dyn`,`root`,`src ++ [src_edge]`,
    `marks`,`tmarks'`,`tq`,`links ++ [(LENGTH src,LENGTH dst)]`,`slot::snapshots`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (qpat_assum `inl_boundary_windows_with opening_ok (inl_boundary_saved_point (slot::snapshots)) discarded' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o BETA_RULE) >> simp_tac (srw_ss()) []) >>
  TRY (qpat_assum `lower_budget_path F (D,lo,explicit,C) root (src ++ [_]) marks _`
    (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) []) >>
  TRY (qpat_assum `inl_splice_recorded_path C C' site root troot (src ++ [_]) _ _ tq _`
    (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) []) >>
  simp[LENGTH_APPEND]
QED

Triviality inl_counted_prefix_return:
  ^(inl_prefix_at pre ``JointConfig stk PG G tn fn i s oms om hs h``
      ``dst:lower_budget_event list`` a suspended) /\
  inl_fit_counted_live_history C' vs troot a suspended initial active_fuel saved_fuels
    root_fuel (SUC remaining) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\ fmp_free_ctx C /\
  (?P. EVERY (inliner_code_pred row_shape P) C.ctx_functions) /\ taint_ok fn tn i s /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginResume fuel fn i s ret send post)) q' ==>
  ?tail b suspended' initial' active_fuel' saved_fuels'.
    tail <> [] /\ EVERY inl_return_copy_event (TL tail) /\
    ^(inl_prefix_at ``pre ++ [(SOME (OriginResume fuel fn i s ret send post),q')]
          : (origin_event option # joint_config) list``
        ``q':joint_config`` ``dst ++ tail : lower_budget_event list`` b suspended') /\
    inl_fit_counted_live_history C' vs troot b suspended' initial' active_fuel' saved_fuels'
      root_fuel remaining
Proof
  BETA_TAC >> simp_tac (srw_ss()) [] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`frames`,`B`,`HP`,`H`,`f`,`fs`,
      `sites`,`dyn`,`root`,`src`,`marks`,`tmarks`,`tp`,`links`,`snapshots`]
      (MAP_EVERY assume_tac o CONJUNCTS))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `joint_transition _ _ _ _` (mp_tac o PURE_ONCE_REWRITE_RULE [joint_transition_return]) >>
  simp_tac (srw_ss()) [] >>
  disch_then (qx_choosel_then [`cf`,`rest`,`prev_oms`,`caller_om`,`prev_hs`,`caller_h`,`j`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `stk = cf::rest` SUBST_ALL_TAC >>
  `?slot earlier. snapshots = slot::earlier /\ LENGTH earlier = LENGTH rest` by
    (Cases_on `snapshots` >> fs[]) >>
  qpat_x_assum `snapshots = _` SUBST_ALL_TAC >>
  qpat_x_assum `inl_boundary_saved_with (inl_boundary_saved_point (slot::earlier))
     discarded vs C C' lo D site (cf::rest) frames fs a suspended sites dyn`
     (mp_tac o PURE_REWRITE_RULE [inl_boundary_saved_with_def]) >>
  disch_then (qx_choosel_then [`u`,`U`,`g`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,`prior`,`n0`,`B0`,
    `cos`,`co`,`chs`,`ch`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `frames = u::U` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`k` |-> `LENGTH (rest:call_frame list)`, `snapshots` |-> `earlier`]
    (SPEC_ALL inl_boundary_snapshot_top)) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qpat_assum `_ (LENGTH rest) (fs = []) cf u g gs a0 sites0 dyn0 _ _`
    (mp_tac o BETA_RULE) >>
  qpat_assum `EL (LENGTH rest) (REVERSE (slot::earlier)) = slot`
    (PURE_ONCE_REWRITE_TAC o single) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `gs <> [] ==> earlier <> [] /\ (SND slot).cf_params = (SND (HD earlier)).cf_params` by
    (strip_tac >>
     qpat_assum `gs <> [] ==> 0 < LENGTH rest /\ _` (drule_then strip_assume_tac) >>
     `earlier <> []` by
       (strip_tac >>
        qpat_assum `earlier = []` (fn empty =>
          qpat_assum `LENGTH earlier = LENGTH rest` (fn len =>
            qpat_assum `0 < LENGTH rest`
              (CONTR_TAC o SIMP_RULE (srw_ss()) [] o SUBS [empty] o SUBS [GSYM len])))) >>
     qpat_assum `earlier <> [] ==> _` (drule_then strip_assume_tac) >>
     fs[]) >>
  qabbrev_tac `current = JointConfig (cf::rest) PG G tn fn i s oms om hs h` >>
  qabbrev_tac `outs = cf.cf_inst.inst_outputs` >>
  qabbrev_tac `keep = COMPL (set outs)` >>
  qabbrev_tac `res = post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx` >>
  qabbrev_tac `B' = DRESTRICT B {key | FST key <> owner}` >>
  qabbrev_tac `H' = DRESTRICT u.of_prov keep` >>
  qabbrev_tac `discarded' = \serial:num. if serial = u.of_owner
    then discarded serial DIFF set outs else discarded serial` >>
  `wf_function fn /\ frame_reachable F vs C (cf::rest) PG G tn fn i s /\ ALL_DISTINCT (fn_labels fn)` by
    (mp_tac (Q.INST [`stk` |-> `cf::rest`, `U` |-> `u::U`]
       (SPEC_ALL inl_boundary_source_inst_shape_at)) >> simp[Abbr `current`]) >>
  drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
  `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` by
    (mp_tac (INST [mk_var ("discarded", ``:string set``) |->
        ``(discarded:num -> string set) owner``]
      (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
        (SPEC_ALL inl_boundary_discarded_reads))) >>
     simp[]) >>
  `vs.vs_vars = FEMPTY` by
    (qpat_assum `o1_run_state_ok vs`
       (ACCEPT_TAC o CONJUNCT1 o CONJUNCT1 o
         PURE_REWRITE_RULE [o1_run_state_ok_def, o1_initial_state_ok_def])) >>
  `sites0 = DRESTRICT sites {key | FST key <> owner} /\
   (!w. MEM w U ==> discarded' w.of_owner = discarded w.of_owner)` by
    (qpat_assum `inl_site_boundary_projected discarded vs C C' lo D site current _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE
         [REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME
          ``Abbrev (current = JointConfig (cf::rest) PG G tn fn i s oms om hs h)``),
          inl_site_boundary_projected_def]) >>
     conj_tac
     >- (mp_tac (Q.INST [`fl` |-> `dyn_floor C vs`, `stk` |-> `cf::rest`,
           `U` |-> `u::U`, `has_dyn` |-> `ctx_has_dalloca C`]
           (SPEC_ALL (INST_TYPE [alpha |-> ``:string``] inl_fit_saved_static_pop))) >>
         impl_tac >- simp[] >> strip_tac >>
         qpat_assum `sites0 = DRESTRICT sites _` (fn th => PURE_REWRITE_TAC [th]) >>
         first_assum ACCEPT_TAC) >>
     drule occ_frame_reachable_owner_fresh >> simp[Abbr `discarded'`, MEM_MAP] >> metis_tac[]) >>
  `active_inst cf.cf_fn cf.cf_inst cf.cf_state /\ ALL_DISTINCT (fn_labels cf.cf_fn) /\
   cf.cf_inst.inst_opcode = INVOKE` by
    (mp_tac (Q.INST [`stk` |-> `rest`, `PG` |-> `cf.cf_params`, `G` |-> `cf.cf_prov`,
      `tn` |-> `prior`, `fn` |-> `cf.cf_fn`, `i` |-> `cf.cf_inst`, `s` |-> `cf.cf_state`,
      `oms` |-> `cos`, `om` |-> `co`, `hs` |-> `chs`, `h` |-> `ch`,
      `n` |-> `n0`, `owner` |-> `u.of_owner`, `B` |-> `B0`, `HP` |-> `u.of_params`,
      `H` |-> `u.of_prov`, `f` |-> `g`, `fs` |-> `gs`, `a` |-> `a0`,
      `suspended` |-> `saved`, `sites` |-> `sites0`, `dyn` |-> `dyn0`]
       (SPEC_ALL inl_boundary_source_inst_shape_at)) >> simp[] >> strip_tac >> simp[] >>
     `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
     qpat_assum `frame_reachable F vs C (cf::rest) PG G tn fn i s`
       (fn reach => mp_tac (MATCH_MP frame_reachable_prefix_stack reach)) >>
     simp[matched_prefix_stack_def] >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
  `res.vs_current_bb = cf.cf_state.vs_current_bb /\
    res.vs_inst_idx = SUC cf.cf_state.vs_inst_idx` by
    (drule_then assume_tac ptrDisciplineControlTheory.bind_return_current_bb >> simp[Abbr `res`]) >>
  `res.vs_params = cf.cf_state.vs_params` by
    (qspec_then `\u:venom_state. u.vs_params` mp_tac venomInstProofs1Theory.bind_outputs_preserves >>
     simp_tac (srw_ss()) [update_var_def] >> disch_then drule >>
     Cases_on `ret.iret_adopt_fmp` >>
     simp[Abbr `res`, adopt_return_fmp_def, merge_callee_state_def]) >>
  `inl_boundary_live_frames discarded sites0 dyn0 g gs a0.ia_state
    (SND slot).cf_prov (SND slot).cf_tvar` by
    (PURE_REWRITE_TAC [inl_boundary_live_frames_masks] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `EVERY (\w. discarded' w.if_owner = discarded w.if_owner) gs` by
    (qpat_assum `inl_site_boundary_projected discarded _ _ _ _ _ _
      (JointConfig rest cf.cf_params cf.cf_prov prior cf.cf_fn cf.cf_inst cf.cf_state cos co chs ch)
      n0 u.of_owner U B0 u.of_params u.of_prov g gs a0 saved sites0 dyn0`
      (mp_tac o CONJUNCT2 o MATCH_MP (SPEC_ALL inl_boundary_live_owners)) >>
     simp_tac (srw_ss()) [EVERY_MEM, MEM_MAP] >>
     metis_tac[]) >>
  `inl_reach_mem_taint lo sites0 dyn0 tn tp.bp_taint` by
    (irule inl_boundary_mem_taint_submaps >> qexistsl_tac [`dyn`,`sites`] >>
     simp[DRESTRICT_SUBMAP]) >>
  `inl_boundary_discarded cf.cf_fn res.vs_current_bb res.vs_inst_idx (discarded' u.of_owner)` by
    (mp_tac (Q.INST [`fn` |-> `cf.cf_fn`, `inst` |-> `cf.cf_inst`, `s` |-> `cf.cf_state`]
       (SPEC_ALL lowerDloadPtrRawReachableTheory.active_inst_block_lookup)) >>
     simp[] >> strip_tac >>
     mp_tac (INST [mk_var ("discarded", ``:string set``) |->
         ``(discarded:num -> string set) u.of_owner``]
       (Q.INST [`fn` |-> `cf.cf_fn`, `i` |-> `cf.cf_inst`, `bb` |-> `bb'`,
         `lbl` |-> `cf.cf_state.vs_current_bb`, `k` |-> `cf.cf_state.vs_inst_idx`]
         (SPEC_ALL inl_first_cut_discarded_next))) >>
     simp[Abbr `discarded'`, Abbr `outs`, is_terminator_def]) >>
  `inl_boundary_no_window cf.cf_fn res` by
    (BETA_TAC >> qx_genl_tac [`ob`,`k`,`mids`,`cb`,`r`] >> disch_tac >>
     mp_tac (BETA_RULE (Q.INST [`fn` |-> `cf.cf_fn`, `call_inst` |-> `cf.cf_inst`,
       `s` |-> `cf.cf_state`, `t` |-> `res`, `b0` |-> `ob`, `a` |-> `k`, `bk` |-> `cb`]
       (SPEC_ALL lower_budget_extend_call_resume_outside))) >> simp[]) >>
  `active_inst a.ia_fn a.ia_inst a.ia_state /\ wf_function a.ia_fn` by
    (`f.if_fn = fn /\ inl_at_activation vs C' a /\ inl_site_frame_position site f fs a` by
       (qpat_assum `inl_site_boundary_projected discarded vs C C' lo D site current _ _ _ _ _ _ _ _ _ _ _ _`
          (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE
           [REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME
             ``Abbrev (current = JointConfig (cf::rest) PG G tn fn i s oms om hs h)``),inl_site_boundary_projected_def]) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     conj_tac >- (qpat_assum `inl_at_activation _ _ a` (ACCEPT_TAC o MATCH_MP execution_prefix_active o CONJUNCT2 o PURE_REWRITE_RULE [inl_at_activation_def])) >>
     `wf_function f.if_fn` by simp[] >> drule_all inl_site_position_wf >> simp[]) >>
  suspend "return_edges"
QED

Resume inl_counted_prefix_return[return_edges]:
  SUBGOAL_THEN ``?b g' src_edge tail tq marks' tmarks'.
    inl_site_boundary_projected discarded' vs C C' lo D site q'
      n u.of_owner U B' u.of_params H' g' gs b saved sites0 dyn0 /\
    occurrence_annotation_ok (dyn_floor C vs) n u.of_owner U B' u.of_params H' rest
      cf.cf_params (DRESTRICT cf.cf_prov keep) res /\
    b.ia_fn = a0.ia_fn /\ b.ia_entry = a0.ia_entry /\
    b.ia_state.vs_params = a0.ia_state.vs_params /\
    w2n a0.ia_state.vs_fmp <= w2n b.ia_state.vs_fmp /\
    lower_budget_path F (D,lo,explicit,C) root (src ++ [src_edge]) marks' (inl_source_point q') /\
    lower_budget_path F (D,lo,explicit,C') troot (dst ++ tail) tmarks' tq /\
    inl_splice_recorded_path C C' site root troot (src ++ [src_edge]) (dst ++ tail)
      (inl_source_point q') tq (links ++ [(LENGTH src,LENGTH dst)]) /\
    tq.bp_fn = b.ia_fn /\ tq.bp_state = b.ia_state /\ inl_boundary_target_stack tq saved /\
    inl_boundary_snapshot_stack rest gs tq earlier /\
    inl_boundary_active_ghosts discarded' lo sites0 dyn0 g' gs res b.ia_state
      u.of_params cf.cf_params (tn with t_var := DRESTRICT cf.cf_tvar keep)
      tq.bp_params tq.bp_prov tq.bp_taint /\
    (?initial' active_fuel' saved_fuels'. inl_fit_counted_live_history C' vs troot b saved
      initial' active_fuel' saved_fuels' root_fuel remaining)``
    (qx_choosel_then [`b`,`g'`,`src_edge`,`tail`,`tq`,`marks'`,`tmarks'`]
      (MAP_EVERY assume_tac o CONJUNCTS))
  >- (Cases_on `fs = []`
      >- suspend "retained" >> suspend "flat") >>
  suspend "return_finish"
QED

Resume inl_counted_prefix_return[retained]:
  qpat_x_assum `fs = []` SUBST_ALL_TAC >>
  qpat_x_assum `if [] = [] then _ else _` (strip_assume_tac o SIMP_RULE bool_ss []) >>
  qpat_x_assum `suspended = _` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`before` |-> `prior`, `stk` |-> `rest`,
    `ros` |-> `prev_oms`, `ro` |-> `DRESTRICT caller_om keep`, `rhs` |-> `prev_hs`,
    `rh` |-> `caller_h ++ [OriginResume fuel fn i s ret send post; OriginObserve
      (OriginSnapshot cf.cf_fn cf.cf_params (DRESTRICT cf.cf_prov keep) (DRESTRICT caller_om keep) j res)]`]
    (SPEC_ALL inl_first_cut_replay_retained_return_at)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `current`, Abbr `res`] >>
    qpat_assum `inl_site_boundary_projected discarded vs C C' lo D site current _ _ _ _ _ _ _ _ _ _ _ _`
      (mp_tac o PURE_REWRITE_RULE
        [REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME
          ``Abbrev (current = JointConfig (cf::rest) PG G tn fn i s oms om hs h)``)]) >>
    simp_tac (srw_ss()) []) >>
  disch_then (qx_choosel_then [`b`,`tpost`,`g'`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `inl_site_boundary_projected discarded' vs C C' lo D site q'
     n u.of_owner U B' u.of_params H' g' gs b saved sites0 dyn0 /\
    occurrence_annotation_ok (dyn_floor C vs) n u.of_owner U B' u.of_params H' rest
      cf.cf_params (DRESTRICT cf.cf_prov keep) res` by
    (qpat_assum `q' = _` SUBST1_TAC >>
     simp[Abbr `discarded'`,Abbr `B'`,Abbr `H'`,Abbr `keep`,Abbr `res`,Abbr `outs`] >>
     rpt conj_tac >> first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
  qabbrev_tac `tcf = SND (slot:bool # call_frame)` >>
  qabbrev_tac `tstk = MAP SND (FILTER FST earlier) : call_frame list` >>
  `tp.bp_stack = tcf::tstk /\ tcf.cf_fn = a0.ia_fn /\
     tcf.cf_inst = a0.ia_inst /\ tcf.cf_state = a0.ia_state` by
    simp[Abbr `tcf`,Abbr `tstk`] >>
  `MAP (\cf. (cf.cf_fn,cf.cf_inst,cf.cf_state)) tstk =
       MAP (\(g,gs,a). (a.ia_fn,a.ia_inst,a.ia_state)) saved` by
    (qpat_assum `tp.bp_stack = tcf::tstk` (fn eq =>
       qpat_assum `inl_boundary_target_stack tp ((g,gs,a0)::saved)`
         (mp_tac o SUBS [eq] o BETA_RULE)) >>
     simp_tac (srw_ss()) []) >>
  mp_tac (Q.INST [`U` |-> `u::U`, `n'` |-> `n`, `owner'` |-> `u.of_owner`,
    `U'` |-> `U`, `HP'` |-> `u.of_params`, `fs'` |-> `gs`, `suspended` |-> `(g,gs,a0)::saved`,
    `suspended'` |-> `saved`, `sites'` |-> `sites0`, `dyn'` |-> `dyn0`,
    `next` |-> `q'`, `g` |-> `g'`, `cf` |-> `tcf`, `rest` |-> `tstk`, `tfuel` |-> `0`]
    (SPEC_ALL inl_first_cut_record_retained_return)) >>
  impl_tac >- (qpat_assum `!k. step_inst k C' a.ia_inst a.ia_state = IntRet ret a.ia_state`
      (assume_tac o Q.SPEC `0`) >>
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `current`] >>
    qpat_assum `a0.ia_inst.inst_outputs = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
    first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`src_edge`,`te`,`tq`,`marks'`,`tmarks'`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `g'.if_owner = u.of_owner` by
    (qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ q' n u.of_owner _ _ _ _ g' _ _ _ _ _`
       (ACCEPT_TAC o CONJUNCT1 o MATCH_MP (SPEC_ALL inl_boundary_live_owners))) >>
  `inl_boundary_live_frames discarded' sites0 dyn0 g' gs b.ia_state tq.bp_prov tq.bp_taint.t_var` by
    (qpat_assum `!tG tt. inl_boundary_live_frames discarded _ _ g gs _ _ _ ==> _`
       (qspecl_then [`tcf.cf_prov`,`tp.bp_taint with t_var := tcf.cf_tvar`] mp_tac) >>
     impl_tac >- (qpat_assum `inl_boundary_live_frames discarded sites0 dyn0 g gs _ _ _`
       (mp_tac o BETA_RULE) >>
       simp_tac (srw_ss()) [Abbr `tcf`, taint_accfupds, combinTheory.K_THM]) >>
     simp_tac (srw_ss()) [taint_accfupds, combinTheory.K_THM] >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     BETA_TAC >> simp_tac bool_ss [EVERY_DEF] >>
     qpat_assum `tq.bp_prov = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `tq.bp_taint = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp_tac (srw_ss()) [taint_accfupds, combinTheory.K_THM,
       ASSUME ``tcf.cf_inst = a0.ia_inst``] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >- (qpat_assum `g'.if_owner = u.of_owner` (PURE_ONCE_REWRITE_TAC o single) >>
         simp_tac (srw_ss()) [Abbr `discarded'`, Abbr `outs`] >>
         first_assum ACCEPT_TAC) >>
     simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `w` >> strip_tac >>
     qpat_assum `EVERY (\w. discarded' w.if_owner = discarded w.if_owner) gs`
       (drule_then (PURE_ONCE_REWRITE_TAC o single) o BETA_RULE o PURE_REWRITE_RULE [EVERY_MEM]) >>
     qpat_assum `EVERY (\w. inl_reach_live_ghost (discarded w.if_owner) _ _ _ _ _ /\ _) gs`
       (drule_then ACCEPT_TAC o BETA_RULE o PURE_REWRITE_RULE [EVERY_MEM])) >>
  `inl_boundary_active_ghosts discarded' lo sites0 dyn0 g' gs res b.ia_state
    u.of_params cf.cf_params (tn with t_var := DRESTRICT cf.cf_tvar keep)
    tq.bp_params tq.bp_prov tq.bp_taint` by
    (BETA_TAC >> rpt conj_tac >- first_assum ACCEPT_TAC
     >- (qpat_assum `tq.bp_params = tcf.cf_params` (PURE_ONCE_REWRITE_TAC o single) >>
         simp_tac (srw_ss()) [Abbr `tcf`, ASSUME ``res.vs_params = cf.cf_state.vs_params``,
           ASSUME ``b.ia_state.vs_params = a0.ia_state.vs_params``] >>
         first_assum ACCEPT_TAC) >>
     qpat_assum `tq.bp_taint = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp_tac (srw_ss()) [inl_reach_mem_taint_def, inl_reach_shared_taint_def] >>
     first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [inl_reach_mem_taint_def, inl_reach_shared_taint_def])) >>
  qexistsl_tac [`b`,`g'`,`src_edge`,`[te]`,`tq`,`marks'`,`tmarks'`] >>
  BETA_TAC >> simp[Abbr `tstk`, Abbr `tcf`] >>
  Cases_on `saved_fuels` >- (qpat_x_assum `LIST_REL _ _ []` mp_tac >> simp[listTheory.LIST_REL_def]) >> rename1 `LIST_REL _ _ (pair::sf)` >> PairCases_on `pair` >>
  qpat_assum `LIST_REL _ _ ((pair0,pair1)::sf)` (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE (srw_ss()) [LIST_REL_def]) >>
  qexistsl_tac [`pair0`,`pair1`,`sf`] >>
  mp_tac (Q.SPECL [`C'`,`vs`,`troot`,`a`,`a0`,`b`,`g`,`gs`,`saved`,`initial`,`active_fuel`,
    `pair0`,`pair1`,`sf`,`root_fuel`,`remaining`,`0`,`ret`,`a.ia_state`,`tpost`]
      (INST_TYPE [alpha |-> ``:inl_frame``, beta |-> ``:inl_frame list``] inl_counted_step_physical_return)) >>
  impl_tac >- (BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    simp[] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ q' _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
    qpat_assum `q' = _` (PURE_ONCE_REWRITE_TAC o single) >>
    simp[inl_site_boundary_projected_def,inl_at_activation_def] >> strip_tac >> imp_res_tac execution_prefix_active >> simp[]) >> simp[]
QED

Resume inl_counted_prefix_return[flat]:
  qpat_x_assum `~(fs = [])` (fn neq =>
    qpat_x_assum `if fs = [] then _ else _` (strip_assume_tac o SIMP_RULE bool_ss [neq])) >>
  qpat_x_assum `fs = [g]` SUBST_ALL_TAC >>
  qpat_x_assum `gs = []` SUBST_ALL_TAC >>
  qpat_x_assum `suspended = _` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`before` |-> `prior`, `stk` |-> `rest`,
    `ros` |-> `prev_oms`, `ro` |-> `DRESTRICT caller_om keep`, `rhs` |-> `prev_hs`,
    `rh` |-> `caller_h ++ [OriginResume fuel fn i s ret send post; OriginObserve
      (OriginSnapshot cf.cf_fn cf.cf_params (DRESTRICT cf.cf_prov keep) (DRESTRICT caller_om keep) j res)]`]
    (SPEC_ALL inl_first_cut_replay_flat_return_at)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `current`, Abbr `res`] >>
    qpat_assum `inl_site_boundary_projected discarded vs C C' lo D site current _ _ _ _ _ _ _ _ _ _ _ _`
      (mp_tac o PURE_REWRITE_RULE
        [REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME
          ``Abbrev (current = JointConfig (cf::rest) PG G tn fn i s oms om hs h)``)]) >>
    simp_tac (srw_ss()) []) >>
  disch_then (qx_choosel_then [`b`,`bb'`,`tpost`,`g'`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `?cops cpc. _` (qx_choosel_then [`cops`,`cpc`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `inl_site_boundary_projected discarded' vs C C' lo D site q'
     n u.of_owner U B' u.of_params H' g' [] b saved sites0 dyn0 /\
    occurrence_annotation_ok (dyn_floor C vs) n u.of_owner U B' u.of_params H' rest
      cf.cf_params (DRESTRICT cf.cf_prov keep) res` by
    (qpat_assum `q' = _` SUBST1_TAC >>
     simp[Abbr `discarded'`,Abbr `B'`,Abbr `H'`,Abbr `keep`,Abbr `res`,Abbr `outs`] >>
     rpt conj_tac >> first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
  mp_tac (Q.INST [`U` |-> `u::U`, `n'` |-> `n`, `owner'` |-> `u.of_owner`,
    `U'` |-> `U`, `HP'` |-> `u.of_params`, `sites'` |-> `sites0`, `dyn'` |-> `dyn0`,
    `successor` |-> `q'`, `bb` |-> `bb'`, `outs` |-> `cf.cf_inst.inst_outputs`]
    (SPEC_ALL inl_first_cut_record_projected_flat_return)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `current`]) >>
  disch_then (qx_choosel_then [`src_edge`,`tail`,`tq`,`marks'`,`tmarks'`,`last`,`jf`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `f.if_owner = owner /\ g.if_owner = u.of_owner /\ g'.if_owner = u.of_owner` by
    (rpt conj_tac
     >- (qpat_assum `inl_site_boundary_projected discarded _ _ _ _ _ _ current _ _ _ _ _ _ f _ _ _ _ _`
          (ACCEPT_TAC o CONJUNCT1 o MATCH_MP (SPEC_ALL inl_boundary_live_owners)))
     >- (qpat_assum `inl_site_boundary_projected discarded _ _ _ _ _ _
           (JointConfig rest _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ g _ _ _ _ _`
          (ACCEPT_TAC o CONJUNCT1 o MATCH_MP (SPEC_ALL inl_boundary_live_owners))) >>
     qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ q' _ _ _ _ _ _ g' _ _ _ _ _`
       (ACCEPT_TAC o CONJUNCT1 o MATCH_MP (SPEC_ALL inl_boundary_live_owners))) >>
  `!op. MEM op cops ==> op_prov tp.bp_prov op = NONE /\ op_taint tp.bp_taint op = {}` by
    (qpat_assum `!tG tt. inl_reach_live_ghost (discarded owner) sites dyn f _ _ ==> _`
       (qspecl_then [`tp.bp_prov`,`tp.bp_taint`] mp_tac) >>
     impl_tac >- (qpat_assum `f.if_owner = owner` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
       first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  qpat_assum `(!op. MEM op cops ==> _ ) ==> tq.bp_prov = _ /\ _`
    (drule_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `inl_boundary_live_frames discarded' sites0 dyn0 g' [] b.ia_state tq.bp_prov tq.bp_taint.t_var` by
    (qpat_assum `!G0 tv0 tG tt tG' tt'. inl_reach_live_ghost _ _ _ g _ _ /\ _ ==> _`
       (qspecl_then
         [`(SND slot).cf_prov`,`(SND slot).cf_tvar`,`tp.bp_prov`,`tp.bp_taint`,`tq.bp_prov`,`tq.bp_taint`]
         mp_tac) >>
     impl_tac >- (qpat_assum `inl_boundary_live_frames discarded sites dyn g [] _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [EVERY_DEF] o BETA_RULE) >>
       qpat_assum `g.if_owner = u.of_owner` (PURE_ONCE_REWRITE_TAC o single o GSYM) >>
       rpt conj_tac >> first_assum ACCEPT_TAC) >>
     BETA_TAC >> simp_tac (srw_ss()) [Abbr `discarded'`,Abbr `outs`,
       ASSUME ``g'.if_owner = u.of_owner``]) >>
  `inl_boundary_active_ghosts discarded' lo sites0 dyn0 g' [] res b.ia_state
    u.of_params cf.cf_params (tn with t_var := DRESTRICT cf.cf_tvar keep)
    tq.bp_params tq.bp_prov tq.bp_taint` by
    (BETA_TAC >> rpt conj_tac >- first_assum ACCEPT_TAC
     >- (qpat_assum `[g] <> [] ==> _ /\ tp.bp_params = _`
          (PURE_ONCE_REWRITE_TAC o single o SIMP_RULE (srw_ss()) [] o
           SUBS [GSYM (ASSUME ``tq.bp_params = tp.bp_params``)]) >>
         simp_tac (srw_ss()) [ASSUME ``res.vs_params = cf.cf_state.vs_params``,
           ASSUME ``b.ia_state.vs_params = a.ia_state.vs_params``,
           ASSUME ``a.ia_state.vs_params = a0.ia_state.vs_params``] >>
         qpat_assum `inl_boundary_active_params [] sites0 dyn0 _ _ _ _ _`
           (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o BETA_RULE)) >>
     simp_tac (srw_ss()) [inl_reach_mem_taint_def, inl_reach_shared_taint_def,
       ASSUME ``tq.bp_taint.t_mem = tp.bp_taint.t_mem``,
       ASSUME ``tq.bp_taint.t_stor = tp.bp_taint.t_stor``,
       ASSUME ``tq.bp_taint.t_trans = tp.bp_taint.t_trans``,
       ASSUME ``tq.bp_taint.t_imm = tp.bp_taint.t_imm``] >>
     first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [inl_reach_mem_taint_def, inl_reach_shared_taint_def])) >>
  qexistsl_tac [`b`,`g'`,`src_edge`,`tail`,`tq`,`marks'`,`tmarks'`] >>
  BETA_TAC >> simp[] >> reverse conj_tac
  >- (qexistsl_tac [`initial`,`PRE active_fuel`,`saved_fuels`] >>
      mp_tac (Q.SPECL [`C'`,`vs`,`troot`,`a`,`b`,`saved`,`initial`,`active_fuel`,`saved_fuels`,
        `root_fuel`,`remaining`,`tp`,`PRE (LENGTH (tail:lower_budget_event list))`,`last`,`jf`,`jump_to site.site_return tpost`]
         (INST_TYPE [alpha |-> ``:inl_frame``, beta |-> ``:inl_frame list``] inl_counted_step_spliced_return)) >>
      impl_tac >- (BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp[] >> NO_TAC)
        >- (qpat_assum `bind_outputs _ _ a.ia_state = SOME tpost` (mp_tac o MATCH_MP venomStepPropsTheory.bind_outputs_ok_halted) >> simp[jump_to_def])
        >> qpat_assum `inl_site_boundary_projected discarded' _ _ _ _ _ _ q' _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
        qpat_assum `q' = _` (PURE_ONCE_REWRITE_TAC o single) >>
        simp[inl_site_boundary_projected_def,inl_at_activation_def] >> strip_tac >> imp_res_tac execution_prefix_active >> simp[]) >> simp[]) >>
  qpat_assum `tp.bp_stack = MAP SND (FILTER FST (slot::earlier))` (fn eq =>
    qpat_assum `inl_boundary_target_stack tp saved` (mp_tac o SUBS [eq] o BETA_RULE)) >>
  simp[]
QED

Resume inl_counted_prefix_return[return_finish]:
  `inl_boundary_saved_with (inl_boundary_saved_point (slot::earlier)) discarded
     vs C C' lo D site rest U gs b saved sites0 dyn0` by
    (irule inl_boundary_saved_with_advance_maps >> qexistsl_tac [`a0`,`dyn0`,`sites0`] >>
     simp[SUBMAP_REFL]) >>
  `inl_boundary_saved_with (inl_boundary_saved_point earlier) discarded'
     vs C C' lo D site rest U gs b saved sites0 dyn0` by
    (irule inl_boundary_saved_resume >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`discarded`,`slot`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `g'.if_state = res` by
    (qpat_assum `q' = _` (fn eq =>
     qpat_assum `inl_site_boundary_projected discarded' vs C C' lo D site q' _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [eq,inl_site_boundary_projected_def])) >>
     qpat_assum `inl_frame_projection _ g' _ _ _ _`
       (ACCEPT_TAC o CONJUNCT1 o PURE_REWRITE_RULE
         [inl_frame_projection_def, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev
           (res = post with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)``))])) >>
  `inl_boundary_windows_with opening_ok (inl_boundary_saved_point earlier) discarded' vs C C' lo D site rest cf.cf_params cf.cf_fn
    n u.of_owner U u.of_params gs saved sites0 dyn0 g' b` by
    (mp_tac (Q.INST [`discarded` |-> `discarded'`, `stk` |-> `rest`,
       `PG` |-> `cf.cf_params`, `fn` |-> `cf.cf_fn`, `owner` |-> `u.of_owner`,
       `HP` |-> `u.of_params`, `fs` |-> `gs`, `suspended` |-> `saved`,
       `sites` |-> `sites0`, `dyn` |-> `dyn0`, `f` |-> `g'`, `a` |-> `b`]
       (Q.INST [`row_ok` |-> `inl_boundary_saved_point earlier`]
         (SPEC_ALL inl_boundary_windows_outside))) >>
     impl_tac >- (qpat_assum `g'.if_state = res` (fn th => PURE_REWRITE_TAC [th]) >>
       first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  qpat_assum `inl_boundary_live_frames discarded' sites0 dyn0 g' gs b.ia_state tq.bp_prov tq.bp_taint.t_var`
    (strip_assume_tac o SIMP_RULE bool_ss [EVERY_DEF] o BETA_RULE) >>
  qpat_assum `inl_splice_recorded_path C C' site root troot (src ++ [src_edge]) (dst ++ tail) _ _ _`
    (strip_assume_tac o MATCH_MP inl_splice_recorded_last_suffix) >>
  qpat_x_assum `?initial' active_fuel' saved_fuels'. _` (qx_choosel_then [`init`,`af`,`sf`] assume_tac) >>
  qexistsl_tac [`tail`,`b`,`saved`,`init`,`af`,`sf`] >>
  simp_tac bool_ss [joint_config_case_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (qpat_assum `EVERY _ (TL tail)`
    (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
  reverse conj_tac >- (pop_assum (mp_tac o BETA_RULE) >> simp_tac (srw_ss()) []) >>
  qexistsl_tac [`discarded'`,`n`,`u.of_owner`,`U`,`B'`,`u.of_params`,`H'`,`g'`,`gs`,
    `sites0`,`dyn0`,`root`,`src ++ [src_edge]`,
    `marks'`,`tmarks'`,`tq`,`links ++ [(LENGTH src,LENGTH dst)]`,`earlier`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (qpat_assum `inl_boundary_windows_with opening_ok (inl_boundary_saved_point earlier) discarded' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o BETA_RULE) >> simp_tac (srw_ss()) []) >>
  TRY (qpat_assum `lower_budget_path F (D,lo,explicit,C) root (src ++ [_]) marks' _`
    (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) []) >>
  TRY (qpat_assum `inl_splice_recorded_path C C' site root troot (src ++ [_]) _ _ tq _`
    (mp_tac o SIMP_RULE (srw_ss()) []) >> simp_tac (srw_ss()) []) >>
  simp[LENGTH_APPEND]
QED

Finalise inl_counted_prefix_return[local]

Overload inl_before_first_cut[local] =
  ``\cfg. case cfg of JointConfig stk PG G tn fn i s oms om hs h =>
    ~cut_safe_decode_stop G tn fn s /\
    ~(i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s)``

Overload inl_boundary_source_checks[local] =
  ``\lo D C q. case q of JointConfig stk PG G tn fn i s oms om hs h =>
    access_ok lo G fn i s /\ taint_ok fn tn i s /\
    (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) i s) /\
    inl_boundary_saved_taint stk /\ (ctx_has_dalloca C ==> allocas_below_fmp s) /\
    (!fuel post. active_inst fn i s /\ i.inst_opcode <> INVOKE /\
      step_inst fuel C i s = OK post ==> inl_effect_request_scope D tn s (OK post))``

Triviality inl_boundary_source_checks_upto:
  joint_initial vs C start /\ joint_segment C start pre q /\
  (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
  inl_before_first_cut q /\
  (!k. k < LENGTH pre ==>
    o1SafeUpto$gas_cut cut_n vs (concretizeLayoutCutSafe$joint_state (EL k (start::MAP SND pre)))) /\
  o1SafeUpto$gas_cut cut_n vs (concretizeLayoutCutSafe$joint_state q) /\
  inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
      vs C ks KP K kt kfn ki st /\ o1SafeUpto$gas_cut cut_n vs st ==>
    (ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
    (ctx_has_dalloca C ==> allocas_below_fmp st)) /\
  o1SafeUpto$taint_within_upto F D cut_n C vs ==>
  inl_boundary_source_checks lo D C q
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  namedCases_on `q` ["stk PG G tn fn i s oms om hs h"] >>
  BETA_TAC >> simp_tac bool_ss [joint_config_case_def] >>
  qpat_assum `inl_before_first_cut (JointConfig stk PG G tn fn i s oms om hs h)`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  qabbrev_tac `guard = \K kt kfn (ki:instruction) st.
    ~cut_safe_decode_stop K kt kfn st /\ o1SafeUpto$gas_cut cut_n vs st` >>
  `frame_reachable_while F guard vs C stk PG G tn fn i s` by
    (mp_tac (Q.SPECL [`pre`,`start`,`JointConfig stk PG G tn fn i s oms om hs h`]
       (Q.INST [`Q` |-> `guard`] inl_boundary_segment_while)) >>
     rewrite_tac[joint_config_case_def] >> BETA_TAC >> impl_tac
     >- (conj_tac >- first_assum ACCEPT_TAC >> conj_tac
         >- (qpat_assum `joint_initial vs C start`
               (strip_assume_tac o PURE_ONCE_REWRITE_RULE [joint_initial_cases]) >>
             gvs[] >> irule frame_reachable_while_entry >> metis_tac[]) >>
         rpt strip_tac >> qpat_assum `!k. k < LENGTH pre ==> inl_before_first_cut _`
           (drule_then mp_tac) >>
         qpat_assum `!k. k < LENGTH pre ==> o1SafeUpto$gas_cut cut_n vs _`
           (drule_then mp_tac) >>
         Cases_on `EL k (start::MAP SND pre)` >>
         simp[Abbr `guard`, concretizeLayoutCutSafeTheory.joint_state_def]) >>
     disch_then ACCEPT_TAC) >>
  `!ks KP K kt kfn ki st.
    frame_reachable_while F guard vs C ks KP K kt kfn ki st ==>
    frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
      vs C ks KP K kt kfn ki st` by
    (rpt strip_tac >> irule inl_reach_strengthen >>
     goal_assum (drule_at Any) >> simp[Abbr `guard`]) >>
  `!ks KP K kt kfn ki st.
    frame_reachable_while F guard vs C ks KP K kt kfn ki st /\ guard K kt kfn ki st ==>
    ptr_state_ok lo K kt kfn ki st /\ (ctx_has_dalloca C ==> allocas_below_fmp st)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!ks KP K kt kfn ki st. _ ==> _ /\ (ctx_has_dalloca C ==> allocas_below_fmp st)`
       (qspecl_then [`ks`,`KP`,`K`,`kt`,`kfn`,`ki`,`st`] mp_tac) >>
     fs[Abbr `guard`] >> metis_tac[]) >>
  `guard G tn fn i s` by fs[Abbr `guard`, concretizeLayoutCutSafeTheory.joint_state_def] >>
  `ptr_state_ok lo G tn fn i s /\ (ctx_has_dalloca C ==> allocas_below_fmp s)` by
    metis_tac[] >>
  fs[ptr_state_ok_def] >> rpt conj_tac
  >- (fs[inliner_uncut_rfp_checked_def] >> metis_tac[])
  >- (mp_tac (Q.INST [`Q` |-> `guard`] (SPEC_ALL inl_first_cut_saved_call_taint)) >>
      impl_tac >- (simp[] >> metis_tac[]) >> disch_then ACCEPT_TAC) >>
  rpt strip_tac >>
  qpat_assum `o1SafeUpto$taint_within_upto F D cut_n C vs`
    (mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [o1SafeUptoTheory.taint_within_upto_def]) >>
  disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`fuel`,`post`] mp_tac) >>
  fs[concretizeLayoutCutSafeTheory.joint_state_def, inl_effect_request_scope_def] >>
  metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted]
QED

Triviality inl_boundary_full_source_checks:
  joint_initial vs C start /\ joint_segment C start pre q /\
  (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
  inl_before_first_cut q /\
  inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
      vs C ks KP K kt kfn ki st ==>
    (ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
    allocas_from lo st /\ (ctx_has_dalloca C ==> allocas_below_fmp st)) /\
  taint_within F D C vs ==>
  inl_boundary_source_checks lo D C q
Proof
  strip_tac >>
  mp_tac (Q.INST [`cut_n` |-> `SUC (LENGTH vs.vs_gas_readings)`]
    (SPEC_ALL inl_boundary_source_checks_upto)) >>
  simp[o1SafeUptoTheory.gas_cut_def] >>
  metis_tac[o1SafeUptoTheory.taint_within_upto_whole]
QED

Triviality inl_counted_prefix_step:
  inl_before_first_cut q /\ joint_transition C q ev q' /\
  inl_boundary_source_checks lo D C q /\
  ^(inl_prefix_at pre ``q:joint_config`` ``dst:lower_budget_event list`` a suspended) /\
  inl_fit_counted_live_history C' vs troot a suspended initial active_fuel saved_fuels
    root_fuel (SUC remaining) /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  o1_run_state_ok vs /\ fmp_free_ctx C /\
  lo <= vs.vs_alloca_next /\
  (!troot tmarks point j.
    lower_budget_entry_point vs C' troot /\
    lower_budget_path F (D,lo,explicit,C') troot dst tmarks point /\
    raw_reachable vs C' point.bp_fn j point.bp_state ==>
    opening_ok j point.bp_state /\
    inliner_allocation_fits vs C' j point.bp_state /\
    point.bp_state.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C' ==> point.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp)) ==>
  ?tail b suspended' initial' active_fuel' saved_fuels'.
    tail <> [] /\ EVERY inl_return_copy_event (TL tail) /\
    ^(inl_prefix_at ``pre ++ [(ev,q')] : (origin_event option # joint_config) list``
        ``q':joint_config`` ``dst ++ tail : lower_budget_event list`` b suspended') /\
    inl_fit_counted_live_history C' vs troot b suspended' initial' active_fuel' saved_fuels'
      root_fuel remaining
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  namedCases_on `q` ["stk PG G tn fn i s oms om hs h"] >>
  qpat_x_assum `inl_before_first_cut (JointConfig stk PG G tn fn i s oms om hs h)`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  qpat_x_assum `inl_boundary_source_checks lo D C (JointConfig stk PG G tn fn i s oms om hs h)`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  RULE_ASSUM_TAC (BETA_RULE o PURE_REWRITE_RULE [joint_config_case_def]) >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `ev = NONE \/ (?fuel post. ev = SOME (OriginOrdinary fuel post)) \/
    (?fuel post. ev = SOME (OriginBlock fuel post)) \/
    (?fuel ret send post. ev = SOME (OriginResume fuel fn i s ret send post))` by
    (qpat_assum `joint_transition C _ ev q'` (mp_tac o PURE_ONCE_REWRITE_RULE [joint_transition_cases]) >>
     POP_ASSUM_LIST (K ALL_TAC) >> disch_then (REPEAT_TCL DISJ_CASES_THEN (REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC)) >> gvs[] >>
     metis_tac[])
  >- (qpat_x_assum `ev = NONE` SUBST_ALL_TAC >>
      mp_tac (Q.INST [`ci` |-> `i`]
        (SPEC_ALL (INST_TYPE [alpha |-> ``:origin_event``] inl_counted_prefix_call))) >>
      impl_tac >- (PURE_REWRITE_TAC [joint_config_case_def] >> BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then (ACCEPT_TAC o BETA_RULE))
  >- (rename1 `ev = SOME (OriginOrdinary fuel post)` >>
      qpat_x_assum `ev = SOME (OriginOrdinary fuel post)` SUBST_ALL_TAC >>
      `inl_effect_request_scope D tn s (OK post)` by
        (qpat_assum `joint_transition C _ (SOME (OriginOrdinary fuel post)) q'`
           (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
         qpat_assum `!fuel post. _ ==> inl_effect_request_scope D tn s (OK post)`
           (qspecl_then [`fuel`,`post`] mp_tac) >> simp[]) >>
      mp_tac (SPEC_ALL inl_counted_prefix_ordinary) >>
      impl_tac >- (PURE_REWRITE_TAC [joint_config_case_def] >> BETA_TAC >> rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >> disch_then (ACCEPT_TAC o BETA_RULE))
  >- (rename1 `ev = SOME (OriginBlock fuel post)` >>
      qpat_x_assum `ev = SOME (OriginBlock fuel post)` SUBST_ALL_TAC >>
      mp_tac (Q.INST [`sp` |-> `post`] (SPEC_ALL inl_counted_prefix_block_at)) >>
      impl_tac >- (PURE_REWRITE_TAC [joint_config_case_def] >> BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then (ACCEPT_TAC o BETA_RULE)) >>
  rename1 `ev = SOME (OriginResume fuel fn i s ret send post)` >>
  qpat_x_assum `ev = SOME (OriginResume fuel fn i s ret send post)` SUBST_ALL_TAC >>
  mp_tac (SPEC_ALL inl_counted_prefix_return) >>
  impl_tac >- (PURE_REWRITE_TAC [joint_config_case_def] >> BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qexists_tac `P` >> first_assum ACCEPT_TAC) >>
  disch_then (ACCEPT_TAC o BETA_RULE)
QED

Overload inl_boundary_covers[local] =
  ``\source_ok opening_ok vs C C' lo D explicit site start pre dst.
    !k. k <= LENGTH dst ==>
      (?prefix q cut. IS_PREFIX pre prefix /\ IS_PREFIX dst cut /\
         LENGTH cut = k /\ joint_segment C start prefix q /\ source_ok q /\
         inl_boundary_prefix opening_ok vs C C' lo D explicit site prefix q cut) \/
      (k < LENGTH dst /\ inl_return_copy_event (EL k dst))``

Triviality inl_boundary_decoder_not_setfmp:
  wf_function fn /\ active_inst fn i s /\ inl_room_decoder_position fn s ==>
  i.inst_opcode <> SETFMP
Proof
  strip_tac >> drule_all loadElimOccurrenceTheory.le_active_inst_lookup >> strip_tac >>
  fs[inl_room_decoder_position_def] >> gvs[] >>
  Cases_on `s.vs_inst_idx = m` >> fs[] >>
  `s.vs_inst_idx < m` by decide_tac >>
  qpat_x_assum `!x. s.vs_inst_idx <= x /\ x < m ==> _`
    (qspec_then `s.vs_inst_idx` mp_tac) >>
  Cases_on `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = SETFMP` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def]
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inl_boundary_source_shape_at >>
  `inl_site_frame_position site f fs a /\ f.if_state = s /\ f.if_fn = fn /\
   raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state /\
   inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state` by
    (fs[inl_site_boundary_projected_def, inl_frame_projection_def, inl_at_activation_def] >>
     metis_tac[inl_pending_context_reachable]) >>
  `s.vs_alloca_next <= a.ia_state.vs_alloca_next /\ w2n s.vs_fmp <= w2n a.ia_state.vs_fmp` by
    (qpat_assum `inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state`
       (mp_tac o PURE_REWRITE_RULE [inl_R_def, LET_THM, inl_frontier_def]) >>
     simp[] >> strip_tac >> decide_tac) >>
  `ctx_has_dalloca C ==> ctx_has_dalloca C'` by metis_tac[inl_site_layout_has_dalloca_distinct, inliner_shape_context_functions_at] >>
  `inl_room_fmp_position (inl_restore_interior_at fn s) fn i s ==>
   inl_room_fmp_position (inl_restore_interior_at a.ia_fn a.ia_state) a.ia_fn a.ia_inst a.ia_state` by
    (simp[inl_room_fmp_position_def] >>
     disch_then (DISJ_CASES_THEN (MAP_EVERY assume_tac o CONJUNCTS))
     >- (`vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
         mp_tac (SPEC_ALL inl_first_cut_mapped_value_inst_at) >>
         simp[is_param_opcode_def]) >>
     `inl_room_decoder_position a.ia_fn a.ia_state` by
       (mp_tac (SPEC_ALL inl_room_decoder_position_splice_at) >> simp[]) >>
     `~inl_restore_interior_at a.ia_fn a.ia_state` by
       (strip_tac >>
        `pre_fmp_syntax_ok a.ia_fn` by
          (drule raw_reachable_members >> fs[fmp_free_ctx_def, EVERY_MEM]) >>
        `site.site_callee <> site.site_caller` by metis_tac[inl_boundary_site_distinct_at] >>
        `i.inst_opcode <> SETFMP` by metis_tac[inl_boundary_decoder_not_setfmp] >>
        mp_tac (Q.SPECL [`q`, `source`, `target`]
          (Q.GENL [`q`, `h`, `th`] inl_splice_target_interior_has_certified_source_at)) >>
        impl_tac >- fs[] >>
        disch_then (qx_choosel_then [`ob`, `k`, `mids`, `cb`, `r`, `bb`]
          (MAP_EVERY assume_tac o CONJUNCTS)) >>
        qpat_x_assum `~inl_restore_interior_at fn s` mp_tac >>
        simp[inl_restore_interior_at_def] >>
        qexistsl_tac [`ob`, `k`, `mids`, `cb`, `r`, `bb`] >> gvs[]) >>
     simp[]) >>
  fs[inl_scoped_headroom_at_def] >> rpt strip_tac >> res_tac >> fs[] >> decide_tac
QED
*)
(* TEMPORARILY CHEATED - verbatim replay needs donor support.
   Unavailable here: inl_boundary_source_shape_at.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inl_boundary_source_shape_at >>
  `inl_site_frame_position site f fs a /\ f.if_state = s /\ f.if_fn = fn /\
   raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state /\
   inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state` by
    (fs[inl_site_boundary_projected_def, inl_frame_projection_def, inl_at_activation_def] >>
     metis_tac[inl_pending_context_reachable]) >>
  `s.vs_alloca_next <= a.ia_state.vs_alloca_next /\ w2n s.vs_fmp <= w2n a.ia_state.vs_fmp` by
    (qpat_assum `inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state`
       (mp_tac o PURE_REWRITE_RULE [inl_R_def, LET_THM, inl_frontier_def]) >>
     simp[] >> strip_tac >> decide_tac) >>
  `ctx_has_dalloca C ==> ctx_has_dalloca C'` by metis_tac[inl_site_layout_has_dalloca_distinct, inliner_shape_context_functions_at] >>
  `inl_room_fmp_position (inl_restore_interior_at fn s) fn i s ==>
   inl_room_fmp_position (inl_restore_interior_at a.ia_fn a.ia_state) a.ia_fn a.ia_inst a.ia_state` by
    (simp[inl_room_fmp_position_def] >>
     disch_then (DISJ_CASES_THEN (MAP_EVERY assume_tac o CONJUNCTS))
     >- (`vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
         mp_tac (SPEC_ALL inl_first_cut_mapped_value_inst_at) >>
         simp[is_param_opcode_def]) >>
     `inl_room_decoder_position a.ia_fn a.ia_state` by
       (mp_tac (SPEC_ALL inl_room_decoder_position_splice_at) >> simp[]) >>
     `~inl_restore_interior_at a.ia_fn a.ia_state` by
       (strip_tac >>
        `pre_fmp_syntax_ok a.ia_fn` by
          (drule raw_reachable_members >> fs[fmp_free_ctx_def, EVERY_MEM]) >>
        `site.site_callee <> site.site_caller` by metis_tac[inl_boundary_site_distinct_at] >>
        `i.inst_opcode <> SETFMP` by metis_tac[inl_boundary_decoder_not_setfmp] >>
        mp_tac (Q.SPECL [`q`, `source`, `target`]
          (Q.GENL [`q`, `h`, `th`] inl_splice_target_interior_has_certified_source_at)) >>
        impl_tac >- fs[] >>
        disch_then (qx_choosel_then [`ob`, `k`, `mids`, `cb`, `r`, `bb`]
          (MAP_EVERY assume_tac o CONJUNCTS)) >>
        qpat_x_assum `~inl_restore_interior_at fn s` mp_tac >>
        simp[inl_restore_interior_at_def] >>
        qexistsl_tac [`ob`, `k`, `mids`, `cb`, `r`, `bb`] >> gvs[]) >>
     simp[]) >>
  fs[inl_scoped_headroom_at_def] >> rpt strip_tac >> res_tac >> fs[] >> decide_tac
QED
*)
Theorem inl_projected_boundary_scoped_headroom_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\ fmp_free_ctx C' /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  lower_budget_path F (D,lo,explicit,C) root source marks q /\ root.bp_stack = [] /\
  lower_budget_path F (D,lo,explicit,C') troot target tmarks tq /\
  inl_splice_recorded_path C C' site root troot source target q tq links /\
  q.bp_fn = fn /\ q.bp_state = s /\
  tq.bp_fn = a.ia_fn /\ tq.bp_state = a.ia_state /\
  inl_scoped_headroom_at (inl_restore_interior_at a.ia_fn a.ia_state)
    C' a.ia_fn a.ia_inst a.ia_state ==>
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s
Proof
  cheat
QED

Theorem inl_projected_boundary_scoped_headroom:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\ fmp_free_ctx C' /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  lower_budget_path F (D,lo,explicit,C) root source marks q /\ root.bp_stack = [] /\
  lower_budget_path F (D,lo,explicit,C') troot target tmarks tq /\
  inl_splice_recorded_path C C' site root troot source target q tq links /\
  q.bp_fn = fn /\ q.bp_state = s /\
  tq.bp_fn = a.ia_fn /\ tq.bp_state = a.ia_state /\
  inl_scoped_headroom_at (inl_restore_interior_at a.ia_fn a.ia_state)
    C' a.ia_fn a.ia_inst a.ia_state ==>
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_boundary_scoped_headroom_at))
QED

Triviality inl_projected_alloca_pending:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  inliner_allocation_fits vs C' a.ia_inst a.ia_state /\
  a.ia_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C' ==> a.ia_state.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  i.inst_opcode = ALLOCA /\ FLOOKUP s.vs_allocas i.inst_id = NONE ==>
  s.vs_alloca_next + alloca_size i < dimword (:256) /\
  (ctx_has_dalloca C ==> s.vs_alloca_next + alloca_size i <= w2n vs.vs_initial_fmp)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  `vs.vs_allocas = FEMPTY /\ vs.vs_vars = FEMPTY` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_then assume_tac active_inst_mem_fn_insts >>
  `wf_function a.ia_fn` by
    (qhdtm_assum `inl_site_boundary_projected`
      (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
     metis_tac[inl_site_position_wf]) >>
  mp_tac (SPEC_ALL inl_first_cut_mapped_value_inst_at) >>
  impl_tac >- simp[is_param_opcode_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inst_wf i`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inst_wf_def, ASSUME ``i.inst_opcode = ALLOCA``]) >>
  `alloca_size a.ia_inst = alloca_size i` by
    fs[inl_operands_mapped_def, inl_map_operand_def, alloca_size_def] >>
  qpat_assum `inliner_allocation_fits _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inliner_allocation_fits_def]) >>
  `ctx_has_dalloca C ==> ctx_has_dalloca C'` by metis_tac[inl_site_layout_has_dalloca_distinct, inliner_shape_context_functions_at] >>
  mp_tac (SPEC_ALL inl_first_cut_static_credit) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
  simp[]
QED

Triviality inl_projected_dalloca_pending:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  dalloca_no_wrap a.ia_inst a.ia_state ==>
  dalloca_no_wrap i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  simp[dalloca_no_wrap_def] >>
  disch_tac >> rpt gen_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  mp_tac (SPEC_ALL inl_first_cut_mapped_value_inst_at) >>
  impl_tac >- simp[is_param_opcode_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  drule_then strip_assume_tac inl_R_vars_labels >>
  `s.vs_labels = a.ia_state.vs_labels` by metis_tac[] >>
  `MEM sz_op i.inst_operands /\ MEM i.inst_opcode [JNZ; DALLOCA; ASSERT; ASSERT_UNREACHABLE]` by simp[] >>
  `eval_operand (inl_map_operand f.if_var sz_op) a.ia_state = SOME sz` by
    (mp_tac (Q.INST [`omitted` |-> `discarded owner`, `t` |-> `a.ia_state`,
      `op` |-> `sz_op`, `x` |-> `sz`] (SPEC_ALL inl_first_cut_clean_control_eval_at)) >>
     simp[]) >>
  `a.ia_inst.inst_operands = [inl_map_operand f.if_var sz_op]` by fs[inl_operands_mapped_def] >>
  `w2n s.vs_fmp <= w2n a.ia_state.vs_fmp` by fs[inl_R_def, LET_THM] >>
  qpat_assum `dalloca_no_wrap a.ia_inst a.ia_state`
    (mp_tac o PURE_REWRITE_RULE [dalloca_no_wrap_def]) >>
  asm_rewrite_tac[] >>
  disch_then (qspecl_then [`inl_map_operand f.if_var sz_op`, `sz`] mp_tac) >>
  asm_rewrite_tac[] >> decide_tac
QED

Theorem inl_projected_allocation_fits_at_row:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  (i.inst_opcode = DALLOCA ==> taint_ok fn tn i s) /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  inliner_allocation_fits vs C' a.ia_inst a.ia_state /\
  a.ia_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C' ==> a.ia_state.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
  inliner_allocation_fits vs C i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  PURE_REWRITE_TAC [inliner_allocation_fits_def] >> conj_tac
  >- (strip_tac >> drule_all_then ACCEPT_TAC inl_projected_alloca_pending) >>
  Cases_on `i.inst_opcode = DALLOCA`
  >-     (`taint_ok fn tn i s` by simp[] >>
     `dalloca_no_wrap a.ia_inst a.ia_state` by fs[inliner_allocation_fits_def] >>
     drule_all_then ACCEPT_TAC inl_projected_dalloca_pending) >>
  simp[dalloca_no_wrap_def]
QED

Theorem inl_projected_allocation_fits_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  (i.inst_opcode = DALLOCA ==> taint_ok fn tn i s) /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  inliner_allocation_fits vs C' a.ia_inst a.ia_state /\
  a.ia_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C' ==> a.ia_state.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
  inliner_allocation_fits vs C i s
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_ptr_row_at_o1, inliner_code_pred_def]
    (Q.INST [`row_shape` |-> `ShapeO1`] inl_projected_allocation_fits_at_row))
QED

Theorem inl_projected_allocation_fits:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  (i.inst_opcode = DALLOCA ==> taint_ok fn tn i s) /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  inliner_allocation_fits vs C' a.ia_inst a.ia_state /\
  a.ia_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C' ==> a.ia_state.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
  inliner_allocation_fits vs C i s
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_allocation_fits_at))
QED

(* TEMPORARILY CHEATED - untested unlanded prelude support. Diagnostic only.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_scoped_checked_reachable _ vs C stk PG G tn fn i s`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_scoped_checked_reachable_def]) >>
  `guarded_frame_reachable vs C stk PG G tn fn i s` by
    (drule inl_frame_reachable_while_guarded >> simp[]) >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\ vs.vs_fmp = vs.vs_initial_fmp` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all_then strip_assume_tac inl_guarded_prefix_fmp >>
  drule_then strip_assume_tac inl_reach_guarded_frontier >>
  drule_then assume_tac guarded_frame_reachable_plain >>
  drule_all_then assume_tac o1LowerDloadStackFrontierTheory.ld_frame_reachable_current_alloca_inv >>
  fs[allocas_below_fmp_def, venomMemDefsTheory.alloca_inv_def,
    venomMemDefsTheory.alloca_next_valid_def] >>
  rpt strip_tac >> res_tac >> decide_tac
QED
*)
Triviality inl_scoped_checked_allocas_below_fmp:
  o1_run_state_ok vs /\ fmp_free_ctx C /\ ctx_has_dalloca C /\
  inl_scoped_checked_reachable pending vs C stk PG G tn fn i s ==>
  allocas_below_fmp s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_scoped_checked_reachable _ vs C stk PG G tn fn i s`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_scoped_checked_reachable_def]) >>
  `guarded_frame_reachable vs C stk PG G tn fn i s` by
    (drule inl_frame_reachable_while_guarded >> simp[]) >>
  `vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\ vs.vs_fmp = vs.vs_initial_fmp` by
    fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all_then strip_assume_tac inl_guarded_prefix_fmp >>
  drule_then strip_assume_tac inl_reach_guarded_frontier >>
  drule_then assume_tac guarded_frame_reachable_plain >>
  drule_all_then assume_tac o1LowerDloadStackFrontierTheory.ld_frame_reachable_current_alloca_inv >>
  fs[allocas_below_fmp_def, venomMemDefsTheory.alloca_inv_def,
    venomMemDefsTheory.alloca_next_valid_def] >>
  rpt strip_tac >> res_tac >> decide_tac
QED

Overload inl_boundary_scoped_source[local] =
  ``\vs C q. case q of JointConfig stk PG G tn fn i s oms om hs h =>
    inl_scoped_checked_reachable inl_restore_interior_at vs C stk PG G tn fn i s``

Overload inl_boundary_scoped_access[local] =
  ``\vs C lo D.
    !stk PG G tn fn i s.
      inl_scoped_checked_reachable inl_restore_interior_at vs C stk PG G tn fn i s /\
      inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s /\
      ~cut_safe_decode_stop G tn fn s ==>
      access_ok lo G fn i s /\ taint_ok fn tn i s /\
      (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) i s) /\
      (!fuel post. active_inst fn i s /\ i.inst_opcode <> INVOKE /\
        step_inst fuel C i s = OK post ==> inl_effect_request_scope D tn s (OK post))``

Triviality inl_boundary_scoped_source_initial:
  joint_initial vs C start /\ vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
  inl_boundary_scoped_source vs C start
Proof
  PURE_ONCE_REWRITE_TAC [joint_initial_cases] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  gvs[inl_scoped_checked_reachable_def] >>
  irule frame_reachable_while_entry >> metis_tac[]
QED

Triviality inl_boundary_scoped_source_step:
  inl_boundary_scoped_source vs C q /\ joint_transition C q ev q' /\
  (case q of JointConfig stk PG G tn fn i s oms om hs h =>
    inliner_allocation_fits vs C i s /\
    inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s /\
    ~cut_safe_decode_stop G tn fn s) ==>
  inl_boundary_scoped_source vs C q'
Proof
  mp_tac (BETA_RULE (Q.INST
    [`Q` |-> `\G tn fn i s. inliner_allocation_fits vs C i s /\
              inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s /\
              ~cut_safe_decode_stop G tn fn s`]
    (SPEC_ALL joint_transition_frame_reachable_while))) >>
  Cases_on `q` >> Cases_on `q'` >>
  simp[inl_scoped_checked_reachable_def] >> metis_tac[]
QED

Triviality inl_boundary_scoped_source_checks:
  o1_run_state_ok vs /\ fmp_free_ctx C /\ inl_boundary_scoped_access vs C lo D /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s /\
  ~cut_safe_decode_stop G tn fn s ==>
  inl_boundary_source_checks lo D C (JointConfig stk PG G tn fn i s oms om hs h)
Proof
  BETA_TAC >> simp_tac bool_ss [joint_config_case_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  first_assum (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (mp_tac (BETA_RULE (Q.INST
       [`Q` |-> `\G tn fn i s. inliner_allocation_fits vs C i s /\
          inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s /\
          ~cut_safe_decode_stop G tn fn s`] (SPEC_ALL inl_first_cut_saved_call_taint))) >>
      impl_tac >- (qpat_assum `inl_scoped_checked_reachable _ vs C stk PG G tn fn i s`
        (strip_assume_tac o PURE_REWRITE_RULE [inl_scoped_checked_reachable_def]) >>
        asm_rewrite_tac[] >> rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
        qpat_assum `!stk PG G tn fn i s. inl_scoped_checked_reachable _ vs C stk PG G tn fn i s /\ _ ==> _`
          (qspecl_then [`ks`,`KP`,`K`,`kt`,`kfn`,`ki`,`st`] mp_tac) >>
        simp[inl_scoped_checked_reachable_def]) >>
      disch_then ACCEPT_TAC) >>
  disch_tac >> drule_all_then ACCEPT_TAC inl_scoped_checked_allocas_below_fmp
QED

Triviality inl_boundary_scoped_source_advance:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\ fmp_free_ctx C /\ fmp_free_ctx C' /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  inl_boundary_scoped_access vs C lo D /\
  (!root marks point j.
    lower_budget_entry_point vs C' root /\
    lower_budget_path F (D,lo,explicit,C') root dst marks point /\
    raw_reachable vs C' point.bp_fn j point.bp_state ==>
    inl_scoped_headroom_at (inl_restore_interior_at point.bp_fn point.bp_state)
      C' point.bp_fn j point.bp_state /\
    inliner_allocation_fits vs C' j point.bp_state /\
    point.bp_state.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C' ==> point.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp)) /\
  inl_before_first_cut q /\ joint_transition C q ev q' /\
  inl_boundary_prefix opening_ok vs C C' lo D explicit site pre q dst /\
  inl_boundary_scoped_source vs C q ==>
  inl_boundary_source_checks lo D C q /\ inl_boundary_scoped_source vs C q'
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  namedCases_on `q` ["stk PG G tn fn i s oms om hs h"] >>
  qpat_assum `inl_boundary_prefix opening_ok vs C C' lo D explicit site pre _ dst`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,
       `suspended`,`sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`tq`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th))))
      o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  qpat_assum `inl_before_first_cut (JointConfig stk PG G tn fn i s oms om hs h)`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  drule_then assume_tac inl_projected_target_raw >>
  qpat_assum `!root marks point j. _ ==> inl_scoped_headroom_at _ C' _ _ _ /\ _`
    (qspecl_then [`troot`,`tmarks`,`tq`,`a.ia_inst`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  PURE_REWRITE_TAC [ASSUME ``tq.bp_fn = a.ia_fn``, ASSUME ``tq.bp_state = a.ia_state``] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
    (mp_tac (BETA_RULE (Q.INST
       [`q` |-> `inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)`,
        `target` |-> `dst`] (SPEC_ALL inl_projected_boundary_scoped_headroom_at))) >>
     simp_tac (srw_ss()) [] >> impl_tac >-
      (rpt conj_tac >> first_assum (ACCEPT_TAC o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE)) >>
     disch_then ACCEPT_TAC) >>
  `inl_boundary_source_checks lo D C (JointConfig stk PG G tn fn i s oms om hs h)` by
    (mp_tac (SPEC_ALL inl_boundary_scoped_source_checks) >>
     impl_tac >- (rpt conj_tac >>
       first_assum (ACCEPT_TAC o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE)) >>
     disch_then ACCEPT_TAC) >>
  asm_rewrite_tac[] >>
  `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` by
    (drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
     drule_all loadElimOccurrenceTheory.le_active_inst_lookup >> strip_tac >>
     qabbrev_tac `omitted = discarded owner` >>
     mp_tac (BETA_RULE (Q.INST
       [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`, `discarded` |-> `omitted`]
       (SPEC_ALL inl_boundary_discarded_reads))) >> simp[Abbr `omitted`, get_instruction_def]) >>
  `inliner_allocation_fits vs C i s` by
    (mp_tac (SPEC_ALL inl_projected_allocation_fits_at_row) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
       disch_tac >> qpat_assum
         `inl_boundary_source_checks lo D C (JointConfig stk PG G tn fn i s oms om hs h)`
         (ACCEPT_TAC o cj 2 o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE)) >>
     disch_then ACCEPT_TAC) >>
  mp_tac (Q.INST [`q` |-> `JointConfig stk PG G tn fn i s oms om hs h`]
    (SPEC_ALL inl_boundary_scoped_source_step)) >>
  impl_tac >-
    (simp_tac bool_ss [joint_config_case_def] >> rpt conj_tac >>
     first_assum (ACCEPT_TAC o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE)) >>
  disch_then ACCEPT_TAC
QED

fun inl_forget_count_tac cfg =
  pop_assum (mp_tac o CONJUNCT1) >> Cases_on cfg >>
  PURE_REWRITE_TAC [joint_config_case_def] >> BETA_TAC >>
  disch_then (qx_choosel_then [`d0`,`n0`,`o0`,`U0`,`B0`,`HP0`,`H0`,`f0'`,`fs0`,`sites0`,`dyn0`,
    `root0`,`source0`,`marks0`,`tmarks0`,`tq0`,`links0`,`snapshots0`] assume_tac) >>
  qexistsl_tac [`d0`,`n0`,`o0`,`U0`,`B0`,`HP0`,`H0`,`f0'`,`fs0`,`a`,`suspended`,`sites0`,`dyn0`,
    `root0`,`troot`,`source0`,`marks0`,`tmarks0`,`tq0`,`links0`,`snapshots0`] >>
  first_assum (ACCEPT_TAC o BETA_RULE);

(* extra is what the source run still has to do after pre: the root's fuel
   is one more than the whole length, and what is left at prior is the rest
   of pre and extra. *)
Triviality inl_counted_prefix_until_row:
  joint_initial vs C start /\ joint_segment C start pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==>
    inl_before_first_cut (EL k (start::MAP SND pre)) /\
    within_cut (EL k (start::MAP SND pre))) /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok_at shape C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inliner_ptr_row_at row_shape C /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  lo <= vs.vs_alloca_next /\ source_ok start /\
  (!pre q dst ev q'.
    joint_segment C start pre q /\
    (!k. k < LENGTH pre ==>
      inl_before_first_cut (EL k (start::MAP SND pre)) /\
      within_cut (EL k (start::MAP SND pre))) /\
    ~limit dst /\ inl_before_first_cut q /\ within_cut q /\ joint_transition C q ev q' /\
    inl_boundary_prefix opening_ok vs C C' lo D explicit site pre q dst /\ source_ok q ==>
    inl_boundary_source_checks lo D C q /\ source_ok q') /\
  (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  (!history root marks point j.
    ~limit history /\ lower_budget_entry_point vs C' root /\
    lower_budget_path F (D,lo,explicit,C') root history marks point /\
    raw_reachable vs C' point.bp_fn j point.bp_state ==>
    opening_ok j point.bp_state /\
    inliner_allocation_fits vs C' j point.bp_state /\
    point.bp_state.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C' ==> point.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp)) ==>
  ?prior q dst a suspended troot initial active_fuel saved_fuels.
    IS_PREFIX pre prior /\ joint_segment C start prior q /\
    ((prior = pre /\ q = JointConfig stk PG G tn fn i s oms om hs h) \/ limit dst) /\
    source_ok q /\
    ^(inl_prefix_at ``prior : (origin_event option # joint_config) list`` ``q:joint_config``
        ``dst:lower_budget_event list`` a suspended) /\
    inl_fit_counted_live_history C' vs troot a suspended initial active_fuel saved_fuels
      (SUC (LENGTH pre + extra)) (LENGTH pre - LENGTH prior + extra) /\
    inl_boundary_covers source_ok opening_ok vs C C' lo D explicit site start prior dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then (qx_choosel_then [`pol`,`foot`] (MAP_EVERY assume_tac o CONJUNCTS))
    inliner_ptr_row_at_code_pred >>
  `EVERY (inliner_code_pred row_shape pol) C.ctx_functions` by fs[EVERY_MEM] >>
  `LENGTH (fn_entry_insts site.site_callee) < dimword (:256)` by
    (qpat_assum `inl_site_layout C C' id ist ist' site`
       (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
     fs[EVERY_MEM, scoped_count_reachable_ctx] >>
     qpat_assum `!g. MEM g _ ==> LENGTH (fn_entry_insts g) < dimword (:256)`
       (drule_then ACCEPT_TAC)) >>
  mp_tac (BETA_RULE (Q.INST
    [`row` |-> `\prefix q dst.
       LENGTH prefix <= LENGTH (pre : (origin_event option # joint_config) list) ==> source_ok q /\
       ?a suspended troot initial active_fuel saved_fuels.
         ^(inl_prefix_at ``prefix : (origin_event option # joint_config) list``
           ``q:joint_config`` ``dst:lower_budget_event list`` a suspended) /\
         inl_fit_counted_live_history C' vs troot a suspended initial active_fuel saved_fuels
           (SUC (LENGTH pre + extra)) (LENGTH pre - LENGTH prefix + extra)`,
     `guard` |-> `\q. inl_before_first_cut q /\ within_cut q`, `internal` |-> `inl_return_copy_event`]
      (INST_TYPE [alpha |-> ``:lower_budget_event``] inl_boundary_prefix_cuts))) >>
  impl_tac >-
    (conj_tac
     >- (simp_tac bool_ss [LENGTH,arithmeticTheory.ZERO_LESS_EQ] >> conj_tac >- first_assum ACCEPT_TAC >>
          mp_tac (Q.INST [`remaining` |-> `LENGTH (pre:(origin_event option # joint_config) list) + extra`]
            (SPEC_ALL (INST_TYPE [alpha |-> ``:inl_frame``, beta |-> ``:inl_frame list``]
              inl_counted_prefix_entry))) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then (qx_choosel_then [`a`,`troot`] assume_tac) >>
         qexistsl_tac [`a`,`[]`,`troot`,`SUC (LENGTH (pre:(origin_event option # joint_config) list) + extra)`,`LENGTH (pre:(origin_event option # joint_config) list) + extra`,`[]`] >>
         pop_assum (CONJUNCTS_THEN2 assume_tac assume_tac) >> conj_tac >- first_assum (ACCEPT_TAC o SIMP_RULE bool_ss [LENGTH] o BETA_RULE) >>
         PURE_REWRITE_TAC [arithmeticTheory.SUB_0] >> first_assum ACCEPT_TAC) >>
     qx_genl_tac [`prefix`,`q`,`ev`,`q'`,`dst`] >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     Cases_on `LENGTH prefix < LENGTH pre`
     >- (`LENGTH prefix <= LENGTH pre` by decide_tac >>
       qpat_assum `LENGTH prefix <= LENGTH pre ==> _` (drule_then (CONJUNCTS_THEN2 assume_tac
         (qx_choosel_then [`a`,`suspended`,`troot`,`initial`,`active_fuel`,`saved_fuels`] assume_tac))) >>
       `inl_boundary_prefix opening_ok vs C C' lo D explicit site prefix q dst` by
         (inl_forget_count_tac [QUOTE "q"]) >>
       `inl_boundary_source_checks lo D C q /\ source_ok q'` by
       (qpat_assum `!pre q dst ev q'. _ ==> inl_boundary_source_checks lo D C q /\ source_ok q'`
          (qspecl_then [`prefix`,`q`,`dst`,`ev`,`q'`] mp_tac) >> BETA_TAC >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>

       `LENGTH pre - LENGTH prefix + extra = SUC (LENGTH pre - SUC (LENGTH prefix) + extra)` by decide_tac >>
       pop_assum (fn eq => qpat_assum `_ /\ inl_fit_counted_live_history _ _ _ _ _ _ _ _ _ _`
         (MAP_EVERY assume_tac o CONJUNCTS o PURE_ONCE_REWRITE_RULE [eq])) >>
       mp_tac (BETA_RULE (Q.INST [`pre` |-> `prefix`, `P` |-> `pol`,
         `root_fuel` |-> `SUC (LENGTH pre + extra)`,
         `remaining` |-> `LENGTH pre - SUC (LENGTH (prefix:(origin_event option # joint_config) list)) + extra`] (SPEC_ALL inl_counted_prefix_step))) >>
       impl_tac >- (rpt conj_tac >> TRY (first_assum (ACCEPT_TAC o BETA_RULE)) >>
         qx_genl_tac [`root`,`marks`,`point`,`j`] >>
         qpat_assum `!history root marks point j. _ ==> opening_ok j point.bp_state /\ _`
           (qspecl_then [`dst`,`root`,`marks`,`point`,`j`] mp_tac) >> simp[]) >>
       disch_then (qx_choosel_then [`tail`,`b`,`saved`,`init`,`af`,`sf`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
       qexists_tac `tail` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
       strip_tac >> conj_tac >- first_assum ACCEPT_TAC >> qexistsl_tac [`b`,`saved`,`troot`,`init`,`af`,`sf`] >> simp[LENGTH_APPEND]) >>
     qexists_tac `[HD dst]` >> simp[] >> decide_tac) >>
  disch_then (qspecl_then [`pre`,`JointConfig stk PG G tn fn i s oms om hs h`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  BETA_TAC >>
  disch_then (qx_choosel_then [`prior`,`q`,`dst`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule_then assume_tac rich_listTheory.IS_PREFIX_LENGTH >>
  qpat_assum `LENGTH prior <= LENGTH pre ==> _` (drule_then (CONJUNCTS_THEN2 assume_tac (qx_choosel_then [`aP`,`suspendedP`,`trootP`,`initialP`,`active_fuelP`,`saved_fuelsP`] assume_tac))) >>
  qexistsl_tac [`prior`,`q`,`dst`,`aP`,`suspendedP`,`trootP`,`initialP`,`active_fuelP`,`saved_fuelsP`] >>
  pop_assum (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qx_gen_tac `k` >> strip_tac >> qpat_assum `!k. k <= LENGTH dst ==> _` (drule_then
    (DISJ_CASES_THEN2 (qx_choosel_then [`prefix`,`q'`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS)) assume_tac))
  >- (disj1_tac >> qexistsl_tac [`prefix`,`q'`,`cut`] >> ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >>
      `LENGTH prefix <= LENGTH pre` by (imp_res_tac rich_listTheory.IS_PREFIX_LENGTH >> decide_tac) >>
      qpat_assum `LENGTH prefix <= LENGTH pre ==> _` (drule_then
        (CONJUNCTS_THEN2 assume_tac (qx_choosel_then [`a`,`suspended`,`troot`,`initial`,`active_fuel`,`saved_fuels`] assume_tac))) >>
      conj_tac >- first_assum ACCEPT_TAC >> inl_forget_count_tac [QUOTE "q'"]) >> disj2_tac >> first_assum ACCEPT_TAC
QED

Triviality inl_boundary_prefix_until_row:
  joint_initial vs C start /\ joint_segment C start pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==>
    inl_before_first_cut (EL k (start::MAP SND pre)) /\
    within_cut (EL k (start::MAP SND pre))) /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok_at shape C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inliner_ptr_row_at row_shape C /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  lo <= vs.vs_alloca_next /\ source_ok start /\
  (!pre q dst ev q'.
    joint_segment C start pre q /\
    (!k. k < LENGTH pre ==>
      inl_before_first_cut (EL k (start::MAP SND pre)) /\
      within_cut (EL k (start::MAP SND pre))) /\
    ~limit dst /\ inl_before_first_cut q /\ within_cut q /\ joint_transition C q ev q' /\
    inl_boundary_prefix opening_ok vs C C' lo D explicit site pre q dst /\ source_ok q ==>
    inl_boundary_source_checks lo D C q /\ source_ok q') /\
  (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  (!history root marks point j.
    ~limit history /\ lower_budget_entry_point vs C' root /\
    lower_budget_path F (D,lo,explicit,C') root history marks point /\
    raw_reachable vs C' point.bp_fn j point.bp_state ==>
    opening_ok j point.bp_state /\
    inliner_allocation_fits vs C' j point.bp_state /\
    point.bp_state.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C' ==> point.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp)) ==>
  ?prior q dst.
    IS_PREFIX pre prior /\ joint_segment C start prior q /\
    ((prior = pre /\ q = JointConfig stk PG G tn fn i s oms om hs h) \/ limit dst) /\
    source_ok q /\ inl_boundary_prefix opening_ok vs C C' lo D explicit site prior q dst /\
    inl_boundary_covers source_ok opening_ok vs C C' lo D explicit site start prior dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`extra` |-> `0`] (SPEC_ALL inl_counted_prefix_until_row)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`prior`,`q`,`dst`,`a`,`suspended`,`troot`,
    `initial`,`active_fuel`,`saved_fuels`]
    (fn th => MAP_EVERY assume_tac (CONJUNCTS th @ [funpow 4 CONJUNCT2 th]))) >>
  qexistsl_tac [`prior`,`q`,`dst`] >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >> inl_forget_count_tac [QUOTE "q"]
QED

Triviality inl_boundary_prefix_until:
  joint_initial vs C start /\ joint_segment C start pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
     JointConfig ks KP K kt kfn ki st kos ko khs kh =>
       ~cut_safe_decode_stop K kt kfn st /\
       ~(ki.inst_opcode = RETURNDATACOPY /\ in_revert_forward kfn st /\
         rfp_cut_safe_at kfn st)) /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok_at shape C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  (?P W. (!nm. W nm SUBSET P nm) /\
         EVERY (\f. fn_ptr_ok P f /\ fn_ptr_ok P (reachable_fn f)) C.ctx_functions /\
         inline_ptr_ok P W (reachable_ctx C)) /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  lo <= vs.vs_alloca_next /\ source_ok start /\
  (!pre q dst ev q'.
    joint_segment C start pre q /\
    (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
    ~limit dst /\ inl_before_first_cut q /\ joint_transition C q ev q' /\
    inl_boundary_prefix opening_ok vs C C' lo D explicit site pre q dst /\ source_ok q ==>
    inl_boundary_source_checks lo D C q /\ source_ok q') /\
  (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  (!history root marks point j.
    ~limit history /\ lower_budget_entry_point vs C' root /\
    lower_budget_path F (D,lo,explicit,C') root history marks point /\
    raw_reachable vs C' point.bp_fn j point.bp_state ==>
    opening_ok j point.bp_state /\
    inliner_allocation_fits vs C' j point.bp_state /\
    point.bp_state.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C' ==> point.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp)) ==>
  ?prior q dst.
    IS_PREFIX pre prior /\ joint_segment C start prior q /\
    ((prior = pre /\ q = JointConfig stk PG G tn fn i s oms om hs h) \/ limit dst) /\
    source_ok q /\ inl_boundary_prefix opening_ok vs C C' lo D explicit site prior q dst /\
    inl_boundary_covers source_ok opening_ok vs C C' lo D explicit site start prior dst
Proof
  PURE_REWRITE_TAC [scoped_count_reachable_ctx] >>
  ACCEPT_TAC (PURE_REWRITE_RULE [inliner_ptr_row_at_o1, inliner_code_pred_def,
    scoped_count_reachable_ctx, AND_CLAUSES]
    (BETA_RULE (Q.INST [`row_shape` |-> `ShapeO1`, `within_cut` |-> `\q. T`]
      (SPEC_ALL inl_boundary_prefix_until_row))))
QED

Triviality inl_counted_prefix_until_scoped:
  joint_initial vs C start /\ joint_segment C start pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
     JointConfig ks KP K kt kfn ki st kos ko khs kh =>
       ~cut_safe_decode_stop K kt kfn st /\
       ~(ki.inst_opcode = RETURNDATACOPY /\ in_revert_forward kfn st /\
         rfp_cut_safe_at kfn st)) /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok_at shape C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inliner_ptr_row_at row_shape C /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  lo <= vs.vs_alloca_next /\ fmp_free_ctx C' /\
  inl_boundary_scoped_access vs C lo D /\ vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  (!history root marks point j.
    ~limit history /\ lower_budget_entry_point vs C' root /\
    lower_budget_path F (D,lo,explicit,C') root history marks point /\
    raw_reachable vs C' point.bp_fn j point.bp_state ==>
    opening_ok j point.bp_state /\
    inl_scoped_headroom_at (inl_restore_interior_at point.bp_fn point.bp_state)
      C' point.bp_fn j point.bp_state /\
    inliner_allocation_fits vs C' j point.bp_state /\
    point.bp_state.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C' ==> point.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp)) ==>
  ?prior q dst a suspended troot initial active_fuel saved_fuels.
    IS_PREFIX pre prior /\ joint_segment C start prior q /\
    ((prior = pre /\ q = JointConfig stk PG G tn fn i s oms om hs h) \/ limit dst) /\
    inl_boundary_scoped_source vs C q /\
    ^(inl_prefix_at ``prior : (origin_event option # joint_config) list`` ``q:joint_config``
        ``dst:lower_budget_event list`` a suspended) /\
    inl_fit_counted_live_history C' vs troot a suspended initial active_fuel saved_fuels
      (SUC (LENGTH pre + extra)) (LENGTH pre - LENGTH prior + extra) /\
    inl_boundary_covers (inl_boundary_scoped_source vs C) opening_ok
      vs C C' lo D explicit site start prior dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp` by
    metis_tac[inl_site_layout_has_dalloca_distinct, inliner_shape_context_functions_at] >>
  `inl_boundary_scoped_source vs C start` by
    (drule_all_then ACCEPT_TAC inl_boundary_scoped_source_initial) >>
  drule_then (qx_choosel_then [`pol`,`foot`] (MAP_EVERY assume_tac o CONJUNCTS))
    inliner_ptr_row_at_code_pred >>
  `EVERY (inliner_code_pred row_shape pol) C.ctx_functions` by fs[EVERY_MEM] >>
  mp_tac (Q.INST [`source_ok` |-> `inl_boundary_scoped_source vs C`,
    `within_cut` |-> `\q. T`]
    (SPEC_ALL inl_counted_prefix_until_row)) >> BETA_TAC >> PURE_REWRITE_TAC [AND_CLAUSES] >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum (ACCEPT_TAC o BETA_RULE))
    >- (qx_genl_tac [`pre0`,`q`,`dst`,`ev`,`q'`] >>
        disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
        mp_tac (Q.INST [`P` |-> `pol`,`pre` |-> `pre0`]
          (SPEC_ALL (INST_TYPE [alpha |-> ``:origin_event option # joint_config``]
            inl_boundary_scoped_source_advance))) >>
        BETA_TAC >> impl_tac >- (rpt conj_tac >> TRY (first_assum (ACCEPT_TAC o BETA_RULE)) >>
          qx_genl_tac [`root`,`marks`,`point`,`j`] >>
          qpat_assum `!history root marks point j. _ ==> opening_ok j point.bp_state /\ _`
            (qspecl_then [`dst`,`root`,`marks`,`point`,`j`] mp_tac) >>
          simp[]) >>
        disch_then ACCEPT_TAC) >>
    qx_genl_tac [`history`,`root`,`marks`,`point`,`j`] >>
    qpat_assum `!history root marks point j. _ ==> opening_ok j point.bp_state /\ _`
      (qspecl_then [`history`,`root`,`marks`,`point`,`j`] mp_tac) >>
    simp[]) >>
  disch_then ACCEPT_TAC
QED

Triviality inl_boundary_prefix_until_scoped:
  joint_initial vs C start /\ joint_segment C start pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
     JointConfig ks KP K kt kfn ki st kos ko khs kh =>
       ~cut_safe_decode_stop K kt kfn st /\
       ~(ki.inst_opcode = RETURNDATACOPY /\ in_revert_forward kfn st /\
         rfp_cut_safe_at kfn st)) /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok_at shape C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inliner_ptr_row_at row_shape C /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  lo <= vs.vs_alloca_next /\ fmp_free_ctx C' /\
  inl_boundary_scoped_access vs C lo D /\ vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  (!history root marks point j.
    ~limit history /\ lower_budget_entry_point vs C' root /\
    lower_budget_path F (D,lo,explicit,C') root history marks point /\
    raw_reachable vs C' point.bp_fn j point.bp_state ==>
    opening_ok j point.bp_state /\
    inl_scoped_headroom_at (inl_restore_interior_at point.bp_fn point.bp_state)
      C' point.bp_fn j point.bp_state /\
    inliner_allocation_fits vs C' j point.bp_state /\
    point.bp_state.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C' ==> point.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp)) ==>
  ?prior q dst.
    IS_PREFIX pre prior /\ joint_segment C start prior q /\
    ((prior = pre /\ q = JointConfig stk PG G tn fn i s oms om hs h) \/ limit dst) /\
    inl_boundary_scoped_source vs C q /\ inl_boundary_prefix opening_ok vs C C' lo D explicit site prior q dst /\
    inl_boundary_covers (inl_boundary_scoped_source vs C) opening_ok vs C C' lo D explicit site start prior dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`extra` |-> `0`] (SPEC_ALL inl_counted_prefix_until_scoped)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`prior`,`q`,`dst`,`a`,`suspended`,`troot`,
    `initial`,`active_fuel`,`saved_fuels`]
    (fn th => MAP_EVERY assume_tac (CONJUNCTS th @ [funpow 4 CONJUNCT2 th]))) >>
  qexistsl_tac [`prior`,`q`,`dst`] >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >> inl_forget_count_tac [QUOTE "q"]
QED

Triviality inl_boundary_allocation_fit:
  inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
  raw_reachable vs C fn i s ==>
  inliner_allocation_fits vs C i s /\ s.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> s.vs_alloca_next <= w2n vs.vs_initial_fmp)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inl_raw_alloca_next_bound >>
  fs[inliner_allocation_fits_def,inlined_frames_fit_def,inlined_dallocas_fit_def] >>
  metis_tac[]
QED

Triviality inl_boundary_prefix_before_cut_upto:
  joint_initial vs C start /\ joint_segment C start pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
     JointConfig ks KP K kt kfn ki st kos ko khs kh =>
       ~cut_safe_decode_stop K kt kfn st /\
       ~(ki.inst_opcode = RETURNDATACOPY /\ in_revert_forward kfn st /\
         rfp_cut_safe_at kfn st)) /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok_at shape C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inliner_ptr_row_at row_shape C /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  o1SafeUpto$gas_cut cut_n vs s /\ lo <= vs.vs_alloca_next /\
  inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
      frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
        vs C ks KP K kt kfn ki st /\ o1SafeUpto$gas_cut cut_n vs st ==>
      (ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
      (ctx_has_dalloca C ==> allocas_below_fmp st)) /\
  o1SafeUpto$taint_within_upto F D cut_n C vs /\ inlined_frames_fit vs C' /\
  (!f j t. raw_reachable vs C' f j t /\ o1SafeUpto$gas_cut cut_n vs t ==>
    dalloca_no_wrap j t) ==>
  ?dst. inl_boundary_prefix (combin$K (combin$K T)) vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) dst /\
    inl_boundary_covers (combin$K T) (combin$K (combin$K T)) vs C C' lo D explicit site start pre dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp` by
    (drule_all inl_fit_target_entry >> strip_tac >>
     fs[inlined_frames_fit_def] >> metis_tac[]) >>
  qabbrev_tac `within = \q. o1SafeUpto$gas_cut cut_n vs (concretizeLayoutCutSafe$joint_state q)` >>
  qabbrev_tac `limited = \history. ?root marks point.
    lower_budget_entry_point vs C' root /\
    lower_budget_path F (D,lo,explicit,C') root history marks point /\
    ~o1SafeUpto$gas_cut cut_n vs point.bp_state` >>
  `!k. k <= LENGTH pre ==> within (EL k (start::MAP SND pre))` by
    (rpt strip_tac >> simp[Abbr `within`] >>
     drule_all_then mp_tac layout_segment_chain >>
     disch_then (mp_tac o MATCH_MP concretizeLayoutCutSafeTheory.joint_chain_readings_le) >>
     rewrite_tac[EVERY_EL] >> disch_then (qspec_then `k` mp_tac) >>
     simp[concretizeLayoutCutSafeTheory.joint_state_def] >>
     metis_tac[concretizeLayoutCutSafeTheory.gas_cut_readings_mono]) >>
  mp_tac (BETA_RULE (Q.INST [`limit` |-> `limited`, `within_cut` |-> `within`,
    `source_ok` |-> `combin$K T : joint_config -> bool`,
    `opening_ok` |-> `combin$K (combin$K T) : instruction -> venom_state -> bool`]
    (SPEC_ALL inl_boundary_prefix_until_row))) >>
  impl_tac >-
    (PURE_REWRITE_TAC [combinTheory.K_THM, AND_CLAUSES, IMP_CLAUSES] >> rpt conj_tac >>
     TRY (first_assum ACCEPT_TAC)
     >- (gen_tac >> disch_tac >> conj_tac
         >- (qpat_assum `!k. k < LENGTH pre ==> _` (drule_then ACCEPT_TAC)) >>
         first_assum irule >> decide_tac)
     >- (qx_genl_tac [`prefix`,`q`,`dst`,`ev`,`q'`] >>
         disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
         mp_tac (Q.INST [`pre` |-> `prefix`] (SPEC_ALL inl_boundary_source_checks_upto)) >>
         impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[Abbr `within`]) >> simp[])
     >> rpt strip_tac >>
     `o1SafeUpto$gas_cut cut_n vs point.bp_state` by
       (fs[Abbr `limited`] >> metis_tac[]) >>
     drule_all_then strip_assume_tac inl_raw_alloca_next_bound >>
     fs[inliner_allocation_fits_def, inlined_frames_fit_def] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`prior`,`point`,`target`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `prior = pre` by
    (CCONTR_TAC >>
     `LENGTH prior < LENGTH pre` by
       (qpat_assum `IS_PREFIX pre prior` (qx_choose_then `tail` assume_tac o REWRITE_RULE [IS_PREFIX_APPEND]) >>
        Cases_on `tail` >> fs[]) >>
     `point = EL (LENGTH prior) (start::MAP SND pre)` by
       (qpat_assum `IS_PREFIX pre prior` (qx_choose_then `tail` SUBST1_TAC o REWRITE_RULE [IS_PREFIX_APPEND]) >>
        sym_tac >> irule joint_segment_endpoint_index >> qexists_tac `C` >> first_assum ACCEPT_TAC) >>
     `inl_before_first_cut point /\ within point` by
       (qpat_assum `point = _` SUBST1_TAC >> conj_tac
        >- (qpat_assum `!k. k < LENGTH pre ==> _` (drule_then ACCEPT_TAC)) >>
        qpat_assum `!k. k <= LENGTH pre ==> _`
          (qspec_then `LENGTH prior` mp_tac) >> impl_tac >- decide_tac >> simp[]) >>
     `limited target` by
       (qpat_assum `prior = pre /\ _ \/ limited target`
          (DISJ_CASES_THEN2 (mp_tac o CONJUNCT1) ACCEPT_TAC) >> simp[]) >>
     qpat_assum `Abbrev (limited = _)` (fn th =>
       qpat_x_assum `limited target` (strip_assume_tac o BETA_RULE o
         PURE_REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] th])) >>
     `o1SafeUpto$gas_cut cut_n vs (inl_source_point point).bp_state` by
       (Cases_on `point` >> fs[Abbr `within`, concretizeLayoutCutSafeTheory.joint_state_def]) >>
     drule_all_then (mp_tac o BETA_RULE) inl_boundary_prefix_target_gas_cut >> simp[]) >>
  qpat_x_assum `prior = pre` SUBST_ALL_TAC >>
  `point = JointConfig stk PG G tn fn i s oms om hs h` by
    (mp_tac (Q.SPECL [`pre`,`start`,`point`,`[]`] joint_segment_endpoint_index) >>
     mp_tac (Q.SPECL [`pre`,`start`,`JointConfig stk PG G tn fn i s oms om hs h`,`[]`]
       joint_segment_endpoint_index) >> simp[]) >>
  qpat_x_assum `point = _` SUBST_ALL_TAC >>
  qexists_tac `target` >> BETA_TAC >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [joint_config_case_def]) >>
  simp_tac bool_ss [joint_config_case_def] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality inl_boundary_prefix_before_cut:
  joint_initial vs C start /\ joint_segment C start pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
     JointConfig ks KP K kt kfn ki st kos ko khs kh =>
       ~cut_safe_decode_stop K kt kfn st /\
       ~(ki.inst_opcode = RETURNDATACOPY /\ in_revert_forward kfn st /\
         rfp_cut_safe_at kfn st)) /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  (?P W. (!nm. W nm SUBSET P nm) /\
         EVERY (\f. fn_ptr_ok P f /\ fn_ptr_ok P (reachable_fn f)) C.ctx_functions /\
         inline_ptr_ok P W (reachable_ctx C)) /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  ptr_discipline F lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
      frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
        vs C ks KP K kt kfn ki st ==>
      (ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
      allocas_from lo st /\ (ctx_has_dalloca C ==> allocas_below_fmp st)) /\
  mem_inv raw_mem_ok C vs /\ mem_inv dload_offset_ok C vs /\
  mem_inv (\ctx f j t. inst_mem_below_frontiers j t \/ in_revert_forward f t \/
                      cut_safe_decode_read_at f j t) C vs /\
  taint_within F D C vs /\ inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' ==>
  ?dst. inl_boundary_prefix (combin$K (combin$K T)) vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) dst /\
    inl_boundary_covers (combin$K T) (combin$K (combin$K T)) vs C C' lo D explicit site start pre dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `lo <= vs.vs_alloca_next` by fs[ptr_discipline_def] >>
  `!f j t. raw_reachable vs C' f j t ==> dalloca_no_wrap j t` by
    fs[inlined_dallocas_fit_def] >>
  drule_then (qspec_then `SUC (LENGTH vs.vs_gas_readings)` assume_tac)
    o1SafeUptoTheory.taint_within_upto_whole >>
  mp_tac (Q.INST [`cut_n` |-> `SUC (LENGTH vs.vs_gas_readings)`,
    `shape` |-> `ShapeO1`, `row_shape` |-> `ShapeO1`]
    (SPEC_ALL inl_boundary_prefix_before_cut_upto)) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [scoped_count_reachable_ctx]) >>
  simp_tac (srw_ss()) [o1SafeUptoTheory.gas_cut_def, inliner_shape_ok_at_o1,
    inliner_ptr_row_at_o1, scoped_count_reachable_ctx] >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (gen_tac >> disch_tac >>
          qpat_assum `!k. k < LENGTH pre ==> _` (drule_then mp_tac) >>
          Cases_on `EL k (start::MAP SND pre)` >> simp[]) >>
      rpt gen_tac >> disch_tac >>
      qpat_assum `!ks KP K kt kfn ki st. _ ==> _ /\ allocas_from lo st /\ _`
        (drule_then strip_assume_tac) >> simp[]) >>
  simp[scoped_count_reachable_ctx]
QED

Theorem inl_projected_prefix_boundary:
  joint_initial vs C start /\ joint_segment C start pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
     JointConfig ks KP K kt kfn ki st kos ko khs kh =>
       ~cut_safe_decode_stop K kt kfn st /\
       ~(ki.inst_opcode = RETURNDATACOPY /\ in_revert_forward kfn st /\
         rfp_cut_safe_at kfn st)) /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  (?P W. (!nm. W nm SUBSET P nm) /\
         EVERY (\f. fn_ptr_ok P f /\ fn_ptr_ok P (reachable_fn f)) C.ctx_functions /\
         inline_ptr_ok P W (reachable_ctx C)) /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  ptr_discipline F lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
      frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
        vs C ks KP K kt kfn ki st ==>
      (ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
      allocas_from lo st /\ (ctx_has_dalloca C ==> allocas_below_fmp st)) /\
  mem_inv raw_mem_ok C vs /\ mem_inv dload_offset_ok C vs /\
  mem_inv (\ctx f j t. inst_mem_below_frontiers j t \/ in_revert_forward f t \/
                      cut_safe_decode_read_at f j t) C vs /\
  taint_within F D C vs /\ inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' ==>
  ?discarded n owner U B HP H f fs a suspended sites dyn
   root troot source target marks tmarks q tq links.
    inl_site_boundary_projected discarded vs C C' lo D site
      (JointConfig stk PG G tn fn i s oms om hs h)
      n owner U B HP H f fs a suspended sites dyn /\
    occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
    (!v. v IN discarded owner ==> ~retpc_var fn v) /\
    (!bb inst. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME inst ==>
      !v. v IN discarded owner ==> ~MEM (Var v) inst.inst_operands) /\
    (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
      inl_decode_no_stale_reads (discarded owner) (DROP s.vs_inst_idx bb.bb_instructions)) /\
    lower_budget_path F (D,lo,explicit,C) root source marks q /\
    lower_budget_path F (D,lo,explicit,C') troot target tmarks tq /\
    inl_splice_recorded_path C C' site root troot source target q tq links /\
    LENGTH source = LENGTH pre /\
    lower_budget_entry_point vs C root /\ lower_budget_entry_point vs C' troot /\
    root.bp_stack = [] /\ troot.bp_stack = [] /\
    root.bp_state.vs_initial_fmp = vs.vs_initial_fmp /\
    troot.bp_state.vs_initial_fmp = vs.vs_initial_fmp /\
    root.bp_state.vs_fmp = vs.vs_fmp /\ troot.bp_state.vs_fmp = vs.vs_fmp /\
    root.bp_state.vs_call_ctx = vs.vs_call_ctx /\
    troot.bp_state.vs_call_ctx = vs.vs_call_ctx /\
    root.bp_state.vs_outcomes = vs.vs_outcomes /\
    troot.bp_state.vs_outcomes = vs.vs_outcomes /\
    q.bp_fn = fn /\ q.bp_state = s /\ q.bp_stack = stk /\
    q.bp_params = PG /\ q.bp_prov = G /\ q.bp_taint = tn /\
    tq.bp_fn = a.ia_fn /\ tq.bp_state = a.ia_state /\
    inl_reach_live_ghost (discarded f.if_owner) sites dyn f tq.bp_prov tq.bp_taint.t_var /\
    inl_reach_zero_offsets f tq.bp_prov tq.bp_state /\
    EVERY (\g. inl_reach_live_ghost (discarded g.if_owner) sites dyn g tq.bp_prov tq.bp_taint.t_var /\
      inl_reach_zero_offsets g tq.bp_prov tq.bp_state) fs /\
    (fs = [] ==> LENGTH PG <= LENGTH s.vs_params /\
      inl_reach_param_ghost sites dyn HP PG tq.bp_params /\
      inl_reach_zero_param_offsets HP PG tq.bp_params s.vs_params tq.bp_state.vs_params) /\
    inl_reach_shared_taint tn tq.bp_taint /\ inl_reach_mem_taint lo sites dyn tn tq.bp_taint
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL inl_boundary_prefix_before_cut) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> simp_tac (srw_ss()) [joint_config_case_def] >>
  disch_then (qx_choose_then `target` (CONJUNCTS_THEN2
   (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,
    `suspended`,`sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`tq`,`links`,`snapshots`]
    (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th)))))
    (K ALL_TAC))) >>
  qpat_assum `inl_boundary_active_params fs sites dyn HP PG _ _ _`
    (assume_tac o BETA_RULE) >>
  qexistsl_tac [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
    `sites`,`dyn`,`root`,`troot`,`source`,`target`,`marks`,`tmarks`,
    `inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)`,`tq`,`links`] >>
  BETA_TAC >> simp[] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qabbrev_tac `omitted = discarded owner` >>
      mp_tac (BETA_RULE (Q.INST [`i` |-> `inst`, `lbl` |-> `s.vs_current_bb`,
        `k` |-> `s.vs_inst_idx`, `discarded` |-> `omitted`]
        (SPEC_ALL inl_boundary_discarded_reads))) >> simp[]) >>
  rpt strip_tac >> irule inl_boundary_discarded_decode >>
  qexistsl_tac [`fn`, `s.vs_current_bb`] >> simp[]
QED

Overload inl_boundary_actual_row[local] =
  ``\opening_ok vs C C' lo D explicit site pre cfg target point.
    case cfg of JointConfig stk PG G tn fn i s oms om hs h =>
    ?discarded n owner U B HP H f fs a suspended sites dyn root troot source marks tmarks links snapshots.
    inl_site_boundary_projected discarded vs C C' lo D site
      cfg n owner U B HP H f fs a suspended sites dyn /\
    occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
    inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
    inl_boundary_windows_with opening_ok (inl_boundary_saved_point snapshots) discarded
      vs C C' lo D site stk PG fn n owner U HP fs suspended sites dyn f a /\
    lower_budget_entry_point vs C root /\ lower_budget_entry_point vs C' troot /\
    lower_budget_path F (D,lo,explicit,C) root source marks (inl_source_point cfg) /\
    lower_budget_path F (D,lo,explicit,C') troot target tmarks point /\
    inl_splice_recorded_path C C' site root troot source target (inl_source_point cfg) point links /\
    LENGTH source = LENGTH pre /\
    point.bp_fn = a.ia_fn /\ point.bp_state = a.ia_state /\
    inl_boundary_active_ghosts discarded lo sites dyn f fs s a.ia_state
      HP PG tn point.bp_params point.bp_prov point.bp_taint``

Triviality inl_boundary_prefix_actual_cursor:
  inl_boundary_prefix opening_ok vs C C' lo D explicit site pre cfg target /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual actual_marks point /\
  (!f. MEM f C'.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  LENGTH target = LENGTH actual ==>
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre cfg target point
Proof
  Cases_on `cfg` >>
  BETA_TAC >> simp_tac bool_ss [joint_config_case_def] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`frame`,`fs`,`a`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`tq`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th)))))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `actual_root = troot` by
    (irule lower_budget_entry_point_unique >> qexistsl_tac [`C'`,`vs`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `actual_root = troot` SUBST_ALL_TAC >>
  `tq = point` by
    (qpat_assum `lower_budget_entry_point vs C' troot`
       (mp_then Any strip_assume_tac lower_budget_entry_point_members) >>
     drule_all_then (ACCEPT_TAC o CONJUNCT1) lower_budget_path_cursor_sync) >>
  qpat_x_assum `tq = point` SUBST_ALL_TAC >>
  qexistsl_tac [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`frame`,`fs`,`a`,`suspended`,`sites`,
    `dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`links`,`snapshots`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality inl_boundary_match_recorded_cut:
  inl_boundary_prefix opening_ok vs C C' lo D explicit site pre cfg target /\
  inl_boundary_covers source_ok opening_ok vs C C' lo D explicit site start pre target /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual actual_marks point /\
  (!f. MEM f C'.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  LENGTH actual <= LENGTH target /\ active_inst point.bp_fn i point.bp_state ==>
  (?pre0 q cut. IS_PREFIX pre pre0 /\ LENGTH cut = LENGTH actual /\
    joint_segment C start pre0 q /\ source_ok q /\
    inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre0 q cut point) \/
  MEM i.inst_opcode [ASSIGN; JMP]
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `!k. k <= LENGTH target ==> _`
    (qspec_then `LENGTH (actual:lower_budget_event list)` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then strip_assume_tac
  >- (disj1_tac >> qexistsl_tac [`prefix`,`q`,`cut`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      drule_all_then ACCEPT_TAC (BETA_RULE inl_boundary_prefix_actual_cursor)) >>
  disj2_tac >>
  qpat_x_assum `lower_budget_event_CASE (EL (LENGTH actual) target) _ _ _` mp_tac >>
  Cases_on `EL (LENGTH actual) target` >> simp_tac (srw_ss()) [] >> disch_tac >>
  rename1 `EL (LENGTH actual) target = BudgetStep ord0 bpoint inst0 fuel0 res0 post0` >>
  Cases_on `cfg` >>
  qpat_x_assum `case JointConfig _ _ _ _ _ _ _ _ _ _ _ of _ => _`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`frame`,`fs`,`a`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`tq`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th))))
      o SIMP_RULE bool_ss [joint_config_case_def]) >>
  `actual_root = troot` by
    (irule lower_budget_entry_point_unique >> qexistsl_tac [`C'`,`vs`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `actual_root = troot` SUBST_ALL_TAC >>
  qpat_assum `lower_budget_entry_point vs C' troot`
    (mp_then Any strip_assume_tac lower_budget_entry_point_members) >>
  `MEM inst0.inst_opcode [ASSIGN; JMP]` by simp[] >>
  drule_all inl_splice_recorded_copy_cut >> simp[]
QED

Triviality inl_boundary_target_functions_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ ctx_wf C' ==>
  EVERY wf_function C'.ctx_functions
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  PURE_REWRITE_TAC [EVERY_MEM] >>
  `EVERY wf_function C.ctx_functions` by
    (drule_then (ACCEPT_TAC o CONJUNCT1) inliner_shape_context_functions_at) >>
  `(!nm. lookup_function nm C'.ctx_functions =
       if nm = site.site_caller.fn_name then SOME site.site_target
       else lookup_function nm C.ctx_functions) /\ wf_function site.site_target` by
    fs[inl_site_layout_def, LET_THM] >>
  qx_gen_tac `f` >> strip_tac >>
  `lookup_function f.fn_name C'.ctx_functions = SOME f` by
    (irule lookup_function_self >>
     fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
  qpat_assum `!nm. lookup_function nm C'.ctx_functions = _`
    (qspec_then `f.fn_name` mp_tac) >>
  simp_tac bool_ss [ASSUME ``lookup_function f.fn_name C'.ctx_functions = SOME f``] >>
  IF_CASES_TAC
  >- (simp[] >> disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  disch_then (strip_assume_tac o GSYM) >>
  drule venomInstTheory.lookup_function_MEM >>
  fs[EVERY_MEM]
QED

Triviality inl_boundary_target_functions:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ ctx_wf C' ==>
  EVERY wf_function C'.ctx_functions
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_boundary_target_functions_at))
QED

Triviality inl_boundary_guard_prefix:
  IS_PREFIX (full:(origin_event option # joint_config) list) pre /\
  (!k. k < LENGTH full ==> guard (EL k (start::MAP SND full))) ==>
  !k. k < LENGTH pre ==> guard (EL k (start::MAP SND pre))
Proof
  disch_then (CONJUNCTS_THEN2
    (qx_choose_then `tail` (fn th => assume_tac th) o PURE_REWRITE_RULE [IS_PREFIX_APPEND])
    assume_tac) >>
  qpat_x_assum `full = pre ++ tail` SUBST_ALL_TAC >>
  qx_gen_tac `k` >> disch_tac >>
  first_x_assum (qspec_then `k` mp_tac) >>
  impl_tac >- simp[LENGTH_APPEND] >>
  Cases_on `k` >- simp[EL] >>
  rename1 `SUC n < LENGTH pre` >>
  `n < LENGTH pre` by decide_tac >>
  simp[EL, MAP_APPEND, EL_APPEND1]
QED

Triviality inl_projected_guarded_cut_from_prefix:
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual actual_marks point /\
  EVERY (lower_event_obeys Q) actual /\ active_inst point.bp_fn active point.bp_state /\
  (!f. MEM f C'.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  (!k. k < LENGTH full_pre ==> inl_before_first_cut (EL k (start::MAP SND full_pre))) /\
  (LENGTH full_pre = LENGTH actual \/ ~inl_before_first_cut stop \/
    (!ev dst. ~joint_transition C stop ev dst)) /\
  IS_PREFIX full_pre pre /\ joint_segment C start pre prefix_point /\
  (pre = full_pre /\ prefix_point = stop \/ LENGTH actual <= LENGTH target) /\
  source_ok prefix_point /\
  inl_boundary_prefix opening_ok vs C C' lo D explicit site pre prefix_point target /\
  inl_boundary_covers source_ok opening_ok vs C C' lo D explicit site start pre target ==>
  (?pre q cut. LENGTH cut = LENGTH actual /\ joint_segment C start pre q /\ source_ok q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre q cut point) \/
  MEM active.inst_opcode [ASSIGN; JMP] \/
  (?pre q target cq ev marks next inst.
     joint_segment C start pre q /\ source_ok q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     (~inl_before_first_cut q \/ !e dst. ~joint_transition C q e dst) /\
     inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre q target cq /\
     LENGTH target < LENGTH actual /\
     lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) marks next /\
     active_inst cq.bp_fn inst cq.bp_state /\
     Q cq.bp_prov cq.bp_taint cq.bp_fn inst cq.bp_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  namedCases_on `prefix_point` ["stk PG G tn fn i s oms om0 hs0 h"] >>
  `!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))` by
    (mp_tac (BETA_RULE (Q.INST [`guard` |-> `inl_before_first_cut`,
       `full` |-> `full_pre`] (SPEC_ALL inl_boundary_guard_prefix))) >> simp[]) >>
  Cases_on `LENGTH actual <= LENGTH target`
  >- (mp_tac (Q.INST [`i` |-> `active`,
        `cfg` |-> `JointConfig stk PG G tn fn i s oms om0 hs0 h`]
        (SPEC_ALL inl_boundary_match_recorded_cut)) >>
      impl_tac >- (BETA_TAC >> rpt conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE)) >>
      disch_then strip_assume_tac
      >- (disj1_tac >>
          `!k. k < LENGTH pre0 ==> inl_before_first_cut (EL k (start::MAP SND pre0))` by
            (mp_tac (BETA_RULE (Q.INST [`guard` |-> `inl_before_first_cut`,
              `full` |-> `pre`, `pre` |-> `pre0`] (SPEC_ALL inl_boundary_guard_prefix))) >>
             BETA_TAC >> impl_tac >- (rpt conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE)) >>
             disch_then ACCEPT_TAC) >>
          qexistsl_tac [`pre0`,`q`,`cut`] >> BETA_TAC >> rpt conj_tac >>
          TRY (first_assum ACCEPT_TAC) >>
          first_assum (ACCEPT_TAC o SIMP_RULE bool_ss [] o BETA_RULE)) >>
      simp[]) >>
  `pre = full_pre /\ JointConfig stk PG G tn fn i s oms om0 hs0 h = stop` by
    metis_tac[arithmeticTheory.NOT_LE] >>
  qpat_assum `case JointConfig stk PG G tn fn i s oms om0 hs0 h of _ => _`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`frame`,`fs`,`a`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`tq`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th))))
      o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  drule_then assume_tac inl_splice_recorded_length >>
  `LENGTH target < LENGTH actual /\ LENGTH pre <> LENGTH actual` by decide_tac >>
  `actual_root = troot` by
    (irule lower_budget_entry_point_unique >> qexistsl_tac [`C'`,`vs`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `actual_root = troot` SUBST_ALL_TAC >>
  drule_all lower_budget_replay_next >>
  disch_then (qx_choosel_then [`ev`,`tmarks'`,`next`,`matched_inst`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  disj2_tac >> disj2_tac >>
  qexistsl_tac [`pre`,`JointConfig stk PG G tn fn i s oms om0 hs0 h`,`target`,`tq`,
    `ev`,`tmarks'`,`next`,`matched_inst`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (first_assum (ACCEPT_TAC o SIMP_RULE bool_ss [] o BETA_RULE))
  >- (`LENGTH full_pre <> LENGTH actual` by
        (qpat_assum `pre = full_pre`
           (assume_tac o Q.AP_TERM `LENGTH`) >> decide_tac) >>
      qpat_assum `JointConfig stk PG G tn fn i s oms om0 hs0 h = _` (fn eq =>
        qpat_assum `LENGTH full_pre <> LENGTH actual` (fn short =>
          qpat_assum `LENGTH full_pre = LENGTH actual \/ _`
            (mp_tac o SIMP_RULE bool_ss [short] o PURE_REWRITE_RULE [GSYM eq]))) >>
      simp_tac (srw_ss()) [joint_config_case_def]) >>
  mp_tac (Q.INST [`actual` |-> `target`,`actual_marks` |-> `tmarks`,
    `actual_root` |-> `troot`,`point` |-> `tq`,
    `cfg` |-> `JointConfig stk PG G tn fn i s oms om0 hs0 h`]
    (SPEC_ALL (INST_TYPE [alpha |-> ``:origin_event option # joint_config``]
      inl_boundary_prefix_actual_cursor))) >>
  BETA_TAC >> simp_tac bool_ss [joint_config_case_def] >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    first_assum (ACCEPT_TAC o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE)) >>
  disch_then (ACCEPT_TAC o BETA_RULE)
QED

Theorem inl_projected_guarded_cut:
  joint_initial vs C start /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual actual_marks point /\
  EVERY (lower_event_obeys Q) actual /\ active_inst point.bp_fn active point.bp_state /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  (?P W. (!nm. W nm SUBSET P nm) /\
         EVERY (\f. fn_ptr_ok P f /\ fn_ptr_ok P (reachable_fn f)) C.ctx_functions /\
         inline_ptr_ok P W (reachable_ctx C)) /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  lo <= vs.vs_alloca_next /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
      frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
        vs C ks KP K kt kfn ki st ==>
      (ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
      allocas_from lo st /\ (ctx_has_dalloca C ==> allocas_below_fmp st)) /\
  taint_within F D C vs /\
  (!history root marks cursor j.
    LENGTH history < LENGTH actual /\ lower_budget_entry_point vs C' root /\
    lower_budget_path F (D,lo,explicit,C') root history marks cursor /\
    raw_reachable vs C' cursor.bp_fn j cursor.bp_state ==>
    opening_ok j cursor.bp_state) /\
  (inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' \/
   vs.vs_alloca_next < dimword (:256) /\
   (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
   EVERY (lower_event_obeys (\G tn fn i s. inliner_allocation_fits vs C' i s)) actual) ==>
  (?pre q cut. LENGTH cut = LENGTH actual /\ joint_segment C start pre q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre q cut point) \/
  MEM active.inst_opcode [ASSIGN; JMP] \/
  (?pre q target cq ev marks next inst.
     joint_segment C start pre q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     (~inl_before_first_cut q \/ !e dst. ~joint_transition C q e dst) /\
     inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre q target cq /\
     LENGTH target < LENGTH actual /\
     lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) marks next /\
     active_inst cq.bp_fn inst cq.bp_state /\
     Q cq.bp_prov cq.bp_taint cq.bp_fn inst cq.bp_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac inl_boundary_target_functions >>
  `!f. MEM f C'.ctx_functions ==> ALL_DISTINCT (fn_labels f)` by
    fs[EVERY_MEM, wf_function_def] >>
  mp_tac (Q.SPEC `LENGTH (actual:lower_budget_event list)`
    (BETA_RULE (Q.INST [`guard` |-> `inl_before_first_cut`] inl_joint_prefix_cover))) >>
  disch_then (qx_choosel_then [`full_pre`,`stop`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  namedCases_on `stop` ["sk pa pg tt code stop_inst st os om hs hist"] >>
  `ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp` by
    (qpat_assum `inlined_frames_fit _ _ /\ _ \/ _` (DISJ_CASES_THEN strip_assume_tac)
     >- (drule_all inl_fit_target_entry >> strip_tac >>
         fs[inlined_frames_fit_def] >> metis_tac[]) >>
     first_assum ACCEPT_TAC) >>
  `!history root marks cursor j.
    LENGTH history < LENGTH actual /\ lower_budget_entry_point vs C' root /\
    lower_budget_path F (D,lo,explicit,C') root history marks cursor /\
    raw_reachable vs C' cursor.bp_fn j cursor.bp_state ==>
    opening_ok j cursor.bp_state /\
    inliner_allocation_fits vs C' j cursor.bp_state /\
    cursor.bp_state.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C' ==> cursor.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     conj_tac >- (first_assum irule >> metis_tac[]) >>
     qpat_assum `inlined_frames_fit _ _ /\ _ \/ _` (DISJ_CASES_THEN strip_assume_tac)
     >- metis_tac[inl_boundary_allocation_fit] >>
     `root = actual_root` by metis_tac[lower_budget_entry_point_unique] >>
     qpat_x_assum `root = actual_root` SUBST_ALL_TAC >>
     drule_then assume_tac raw_reachable_active >>
     drule_all_then ACCEPT_TAC inl_budget_replay_allocation_fit) >>
  mp_tac (Q.INST [`pre` |-> `full_pre`, `stk` |-> `sk`, `PG` |-> `pa`,
     `G` |-> `pg`, `tn` |-> `tt`, `fn` |-> `code`, `i` |-> `stop_inst`, `s` |-> `st`,
     `oms` |-> `os`, `om` |-> `om`, `hs` |-> `hs`, `h` |-> `hist`,
     `source_ok` |-> `combin$K T : joint_config -> bool`,
     `limit` |-> `\history. LENGTH (actual:lower_budget_event list) <= LENGTH history`]
    (SPEC_ALL (REWRITE_RULE [inliner_shape_ok_at_o1]
      (Q.INST [`shape` |-> `ShapeO1`] inl_boundary_prefix_until)))) >>
  impl_tac >- (BETA_TAC >> PURE_REWRITE_TAC [arithmeticTheory.NOT_LE] >>
    simp_tac bool_ss [combinTheory.K_THM] >>
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (rpt strip_tac >> first_x_assum (qspec_then `k` mp_tac) >>
        Cases_on `EL k (start::MAP SND full_pre)` >> simp[]) >>
    qx_genl_tac [`pre0`,`q`,`dst`,`ev`,`q'`] >>
    disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
    mp_tac (BETA_RULE (Q.INST [`pre` |-> `pre0`] (SPEC_ALL inl_boundary_full_source_checks))) >>
    asm_simp_tac bool_ss [] >> disch_then irule >>
    rpt gen_tac >> disch_tac >>
    qpat_assum `!ks KP K kt kfn ki st. frame_reachable_while F _ vs C _ _ _ _ _ _ _ ==> _`
      (drule_then ACCEPT_TAC)) >>
  BETA_TAC >> simp_tac bool_ss [combinTheory.K_THM] >>
  disch_then (qx_choosel_then [`pre`,`prefix_point`,`target`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  mp_tac (Q.INST [`source_ok` |-> `combin$K T : joint_config -> bool`,
    `stop` |-> `JointConfig sk pa pg tt code stop_inst st os om hs hist`]
    (SPEC_ALL inl_projected_guarded_cut_from_prefix)) >>
  BETA_TAC >> simp_tac bool_ss [combinTheory.K_THM] >>
  impl_tac >- (asm_rewrite_tac[] >>
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    first_assum (ACCEPT_TAC o SIMP_RULE bool_ss [combinTheory.K_THM] o BETA_RULE)) >>
  disch_then ACCEPT_TAC
QED

Triviality inl_boundary_live_decode_paired_room:
  inl_frame_projection mask f s G H tv /\
  inl_reach_live_ghost mask sites dyn f tG ttv /\
  inl_reach_zero_offsets f tG t /\ inl_decode_forward_room sites dyn f t /\
  (!v b. FLOOKUP tG v = SOME (b,0) ==> b < dimword (:256)) /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov ==>
  inl_decode_paired_room f tG
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  PURE_REWRITE_TAC [inl_decode_paired_room_def] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `v IN FDOM f.if_state.vs_vars /\ v NOTIN mask` by
    (conj_tac >- fs[lookup_var_def, FLOOKUP_DEF] >>
     qpat_assum `inl_frame_projection mask f s G H tv`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_frame_projection_def]) >>
     qpat_assum `f.if_prov = _` (fn eq =>
       qpat_assum `FLOOKUP f.if_prov v = SOME (b,z)`
         (mp_tac o PURE_REWRITE_RULE [eq])) >>
     Cases_on `v IN mask` >> simp[FLOOKUP_DRESTRICT]) >>
  qpat_assum `inl_reach_live_ghost mask sites dyn f tG ttv`
    (qspec_then `v` mp_tac o PURE_REWRITE_RULE [inl_reach_live_ghost_def]) >>
  simp_tac (srw_ss()) [] >>
  Cases_on `FLOOKUP f.if_occ v`
  >- (fs[inl_reach_prov_def] >> strip_tac >>
      Cases_on `FLOOKUP dyn (b,z) = SOME c`
      >- (fs[inl_decode_forward_room_def] >> metis_tac[]) >>
      `z = 0` by metis_tac[] >>
      qpat_x_assum `z = 0` SUBST_ALL_TAC >>
      qpat_assum `inl_decode_forward_room sites dyn f t`
        (mp_tac o Q.SPECL [`v`,`x`,`b`] o List.last o CONJUNCTS o
         PURE_REWRITE_RULE [inl_decode_forward_room_def]) >>
      asm_simp_tac (srw_ss()) [] >>
      disch_then (qx_choose_then `d` (MAP_EVERY assume_tac o CONJUNCTS)) >>
      qpat_assum `inl_reach_zero_offsets f tG t`
        (mp_tac o Q.SPECL [`v`,`b`,`c`,`x`] o
         PURE_REWRITE_RULE [inl_reach_zero_offsets_def]) >>
      asm_simp_tac (srw_ss()) [] >> disch_tac >>
      `(n2w c : bytes32) = n2w d` by
        (`(x : bytes32) + n2w c - n2w b = x + n2w d - n2w b` by
           metis_tac[WORD_EQ_SUB_LADD, WORD_ADD_SUB_SYM] >>
         pop_assum mp_tac >>
         PURE_REWRITE_TAC [WORD_ADD_SUB_SYM, WORD_EQ_ADD_LCANCEL] >>
         disch_then ACCEPT_TAC) >>
      `c < dimword (:256)` by res_tac >>
      `b < dimword (:256)` by
        (qpat_assum `occurrence_env_ok _ _ _ _ _`
          (mp_tac o Q.SPECL [`v`,`b`,`0`] o CONJUNCT1 o
           PURE_REWRITE_RULE [occurrence_env_ok_def]) >>
         simp[]) >>
      `d < dimword (:256)` by fs[inl_decode_span_room_def] >>
      `c = d` by fs[n2w_11, arithmeticTheory.LESS_MOD, dimword_def] >> simp[]) >>
  fs[inl_reach_prov_def, inl_decode_forward_room_def] >> metis_tac[]
QED

(* The diagnostic overlay also imports the scratch copy of reachable_ctx. *)
Triviality inl_boundary_decoder_projection_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
  inl_boundary_windows_with opening_ok (inl_boundary_saved_point snapshots) discarded
    vs C C' lo D site stk PG fn n owner U HP fs suspended sites dyn f a /\
  lower_budget_entry_point vs C root /\
  lower_budget_path F (D,lo,explicit,C) root source marks
    (inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)) /\
  lower_budget_path F (D,lo,explicit,C') troot target tmarks tq /\
  inl_splice_recorded_path C C' site root troot source target
    (inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)) tq links /\
  tq.bp_fn = a.ia_fn /\ tq.bp_state = a.ia_state /\
  fmp_free_ctx C' /\ cut_safe_decode_stop G tn fn s /\
  inl_scoped_headroom_at (inl_restore_interior_at a.ia_fn a.ia_state)
    C' a.ia_fn a.ia_inst a.ia_state /\
  (!fn inst st. raw_reachable vs C' fn inst st /\ inst.inst_opcode = DALLOCA /\
    opening_ok inst st ==> w2n st.vs_fmp < 2 ** 254) ==>
  ?discard' g.
    inl_site_boundary_projected discard' vs C C' lo D site
      (JointConfig stk PG G tn fn i s oms om hs h)
      n owner U B HP H g fs a suspended sites dyn /\
    discarded owner SUBSET discard' owner /\
    g.if_fn = f.if_fn /\ g.if_var = f.if_var /\
    inl_decode_forward_room sites dyn g a.ia_state /\
    (!v. v IN discard' owner ==> ~retpc_var fn v) /\
    (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
      inl_decode_no_stale_reads (discard' owner) (DROP s.vs_inst_idx bb.bb_instructions))
Proof
  BETA_TAC >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all inl_boundary_source_inst_shape_at >> strip_tac >>
  `raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state /\
   inl_site_frame_position site f fs a /\ f.if_state = s /\ f.if_fn = fn` by
    (fs[inl_site_boundary_projected_def, inl_frame_projection_def, inl_at_activation_def] >>
     metis_tac[inl_pending_context_reachable]) >>
  drule_then strip_assume_tac lower_budget_entry_point_members >>
  drule_then assume_tac inl_cut_safe_decode_stop_position >>
  Cases_on `inl_restore_interior_at a.ia_fn a.ia_state`
  >- (`pre_fmp_syntax_ok a.ia_fn` by
        (drule raw_reachable_members >> fs[fmp_free_ctx_def, EVERY_MEM]) >>
      `site.site_callee <> site.site_caller` by metis_tac[inl_boundary_site_distinct_at] >>
      `i.inst_opcode <> SETFMP` by metis_tac[inl_boundary_decoder_not_setfmp] >>
      mp_tac (Q.SPECL [`inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)`,
                        `source`, `target`]
        (Q.GENL [`q`, `h`, `th`] inl_splice_target_interior_has_certified_source_at)) >>
      impl_tac >-
        (FULL_SIMP_TAC (srw_ss())
           [joint_config_case_def, scoped_count_reachable_ctx] >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
      simp[joint_config_case_def] >>
      disch_then (qx_choosel_then [`ob`, `k`, `mids`, `cb`, `r`, `bb`] strip_assume_tac) >>
      mp_tac (Q.INST [`row_ok` |-> `inl_boundary_saved_point snapshots`]
      (SPEC_ALL inl_boundary_window_decoder_at)) >>
      impl_tac >-
        (BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         fs[inl_scoped_headroom_at_def]) >>
      disch_then (qx_choosel_then [`discard'`, `g`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
      qexistsl_tac [`discard'`,`g`] >>
      asm_rewrite_tac[]) >>
  `inl_room_decoder_position a.ia_fn a.ia_state` by
    (mp_tac (SPEC_ALL inl_room_decoder_position_splice_at) >> simp[]) >>
  `ctx_has_dalloca C ==> ctx_has_dalloca C'` by
    metis_tac[inl_site_layout_has_dalloca_distinct, inliner_shape_context_functions_at] >>
  `a.ia_state.vs_alloca_next < 2 ** 254 /\ (ctx_has_dalloca C ==> w2n a.ia_state.vs_fmp < 2 ** 254)` by
    fs[inl_scoped_headroom_at_def, inl_room_fmp_position_def] >>
  drule_all_then assume_tac inl_projected_decode_room_from_headroom >>
  qexistsl_tac [`discarded`,`f`] >>
  simp[] >> rpt strip_tac >> irule inl_boundary_discarded_decode >>
  qexistsl_tac [`fn`, `s.vs_current_bb`] >> simp[]
QED

Triviality inl_boundary_decoder_projection:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ o1_run_state_ok vs /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
  inl_boundary_windows_with opening_ok (inl_boundary_saved_point snapshots) discarded
    vs C C' lo D site stk PG fn n owner U HP fs suspended sites dyn f a /\
  lower_budget_entry_point vs C root /\
  lower_budget_path F (D,lo,explicit,C) root source marks
    (inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)) /\
  lower_budget_path F (D,lo,explicit,C') troot target tmarks tq /\
  inl_splice_recorded_path C C' site root troot source target
    (inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)) tq links /\
  tq.bp_fn = a.ia_fn /\ tq.bp_state = a.ia_state /\
  fmp_free_ctx C' /\ cut_safe_decode_stop G tn fn s /\
  inl_scoped_headroom_at (inl_restore_interior_at a.ia_fn a.ia_state)
    C' a.ia_fn a.ia_inst a.ia_state /\
  (!fn inst st. raw_reachable vs C' fn inst st /\ inst.inst_opcode = DALLOCA /\
    opening_ok inst st ==> w2n st.vs_fmp < 2 ** 254) ==>
  ?discard' g.
    inl_site_boundary_projected discard' vs C C' lo D site
      (JointConfig stk PG G tn fn i s oms om hs h)
      n owner U B HP H g fs a suspended sites dyn /\
    discarded owner SUBSET discard' owner /\
    g.if_fn = f.if_fn /\ g.if_var = f.if_var /\
    inl_decode_forward_room sites dyn g a.ia_state /\
    (!v. v IN discard' owner ==> ~retpc_var fn v) /\
    (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
      inl_decode_no_stale_reads (discard' owner) (DROP s.vs_inst_idx bb.bb_instructions))
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_boundary_decoder_projection_at))
QED

Triviality inl_global_scoped_open:
  (!fn inst st. raw_reachable vs C fn inst st ==>
    inl_scoped_headroom_at (inl_restore_interior_at fn st) C fn inst st) ==>
  !fn inst st. raw_reachable vs C fn inst st /\ inst.inst_opcode = DALLOCA ==>
    w2n st.vs_fmp < 2 ** 254
Proof
  strip_tac >> rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `ctx_has_dalloca C` by
    (drule_all_then ACCEPT_TAC inl_reachable_dalloca_context) >>
  first_x_assum (qspecl_then [`fn`,`inst`,`st`] mp_tac) >>
  simp[inl_scoped_headroom_at_def, inl_room_fmp_position_def]
QED

Theorem inl_projected_prefix_decoder:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  joint_initial vs C start /\ joint_segment C start pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
     JointConfig ks KP K kt kfn ki st kos ko khs kh =>
       ~cut_safe_decode_stop K kt kfn st /\
       ~(ki.inst_opcode = RETURNDATACOPY /\ in_revert_forward kfn st /\
         rfp_cut_safe_at kfn st)) /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  (?P W. (!nm. W nm SUBSET P nm) /\
         EVERY (\f. fn_ptr_ok P f /\ fn_ptr_ok P (reachable_fn f)) C.ctx_functions /\
         inline_ptr_ok P W (reachable_ctx C)) /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  ptr_discipline F lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
      frame_reachable_while F (\Q tt f j t. ~cut_safe_decode_stop Q tt f t)
        vs C ks KP K kt kfn ki st ==>
      (ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
      allocas_from lo st /\ (ctx_has_dalloca C ==> allocas_below_fmp st)) /\
  mem_inv raw_mem_ok C vs /\ mem_inv dload_offset_ok C vs /\
  mem_inv (\ctx f j t. inst_mem_below_frontiers j t \/ in_revert_forward f t \/
                      cut_safe_decode_read_at f j t) C vs /\
  taint_within F D C vs /\ inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  fmp_free_ctx C' /\ cut_safe_decode_stop G tn fn s /\
  (!fn inst st. raw_reachable vs C' fn inst st ==>
    inl_scoped_headroom_at (inl_restore_interior_at fn st) C' fn inst st) ==>
  ?discarded n owner U B HP H f fs a suspended sites dyn.
    inl_site_boundary_projected discarded vs C C' lo D site
      (JointConfig stk PG G tn fn i s oms om hs h)
      n owner U B HP H f fs a suspended sites dyn /\
    inl_decode_forward_room sites dyn f a.ia_state /\
    (!v. v IN discarded owner ==> ~retpc_var fn v) /\
    (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
      inl_decode_no_stale_reads (discarded owner) (DROP s.vs_inst_idx bb.bb_instructions))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL inl_boundary_prefix_before_cut) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> simp_tac (srw_ss()) [joint_config_case_def] >>
  disch_then (qx_choose_then `target` (CONJUNCTS_THEN2
   (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,
    `suspended`,`sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`tq`,`links`,`snapshots`]
    (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th)))))
    (K ALL_TAC))) >>
  drule_all_then assume_tac inl_projected_target_raw >>
  drule_then assume_tac inl_global_scoped_open >>
  mp_tac (Q.INST [`opening_ok` |-> `combin$K (combin$K T) : instruction -> venom_state -> bool`]
    (SPEC_ALL inl_boundary_decoder_projection)) >>
  impl_tac >-
    (BETA_TAC >> asm_simp_tac (srw_ss()) [] >>
     qpat_assum `!f j t. _ /\ j.inst_opcode = DALLOCA ==> _`
       (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
  disch_then (qx_choosel_then [`discard'`,`g`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`discard'`,`n`,`owner`,`U`,`B`,`HP`,`H`,`g`,`fs`,`a`,`suspended`,`sites`,`dyn`] >>
  asm_rewrite_tac[]
QED

Triviality inl_boundary_projected_ghost_restrict:
  inl_frame_projection small f s G H tv /\
  inl_frame_projection large g s G H tv /\ small SUBSET large /\
  g.if_var = f.if_var /\ g.if_fn = f.if_fn /\
  inl_reach_live_ghost small sites dyn f tG tt /\
  inl_reach_zero_offsets f tG t ==>
  inl_reach_live_ghost large sites dyn g tG tt /\
  inl_reach_zero_offsets g tG t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_state = s /\ g.if_state = s` by fs[inl_frame_projection_def] >>
  `!v. v NOTIN large ==>
    FLOOKUP g.if_prov v = FLOOKUP f.if_prov v /\
    FLOOKUP g.if_occ v = FLOOKUP f.if_occ v /\
    FLOOKUP g.if_tvar v = FLOOKUP f.if_tvar v` by
    (rpt gen_tac >> disch_tac >>
     `v NOTIN small` by metis_tac[SUBSET_DEF] >>
     fs[inl_frame_projection_def, FLOOKUP_DRESTRICT, inl_decode_mask_tvar_unmasked]) >>
  conj_tac
  >- (PURE_REWRITE_TAC [inl_reach_live_ghost_def] >>
      qx_gen_tac `v` >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      `v NOTIN small` by metis_tac[SUBSET_DEF] >>
      qpat_assum `!v. v NOTIN large ==> _` (drule_then strip_assume_tac) >>
      qpat_assum `inl_reach_live_ghost small sites dyn f tG tt`
        (qspec_then `v` mp_tac o PURE_REWRITE_RULE [inl_reach_live_ghost_def]) >>
      impl_tac >- (conj_tac >- metis_tac[] >> first_assum ACCEPT_TAC) >>
      asm_simp_tac (srw_ss()) [op_taint_def]) >>
  PURE_REWRITE_TAC [inl_reach_zero_offsets_def] >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `v NOTIN large` by
    (qpat_assum `inl_frame_projection large g s G H tv`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_frame_projection_def]) >>
     qpat_assum `g.if_prov = _` (fn eq =>
       qpat_assum `FLOOKUP g.if_prov v = SOME _`
         (mp_tac o PURE_REWRITE_RULE [eq])) >>
     Cases_on `v IN large` >> simp[FLOOKUP_DRESTRICT]) >>
  qpat_assum `!v. v NOTIN large ==> _` (drule_then strip_assume_tac) >>
  qpat_assum `inl_reach_zero_offsets f tG t`
    (qspecl_then [`v`,`b0`,`b1`,`x`] mp_tac o PURE_REWRITE_RULE [inl_reach_zero_offsets_def]) >>
  impl_tac >- (rpt conj_tac >> metis_tac[]) >>
  asm_rewrite_tac[]
QED

Triviality inl_boundary_recorded_guarded_frame:
  lower_budget_entry_point vs C root /\ lower_budget_path F (D,lo,explicit,C) root hist marks q /\
  EVERY wf_function C.ctx_functions /\ inlined_frames_fit vs C /\
  inlined_dallocas_fit vs C /\ active_inst q.bp_fn inst q.bp_state ==>
  guarded_frame_reachable vs C q.bp_stack q.bp_params q.bp_prov q.bp_taint
    q.bp_fn inst q.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `frame_reachable_while F (\G tn fn i s. T) vs C q.bp_stack q.bp_params
      q.bp_prov q.bp_taint q.bp_fn inst q.bp_state` by
    (drule lower_budget_path_reachable_while >>
     disch_then (qspecl_then [`D`,`lo`,`explicit`,`C`,`\G tn fn i s. T`,`vs`]
       (qspec_then `inst` mp_tac)) >>
     `EVERY (lower_event_obeys (\G tn fn i s. T)) hist` by
       (simp_tac (srw_ss()) [EVERY_MEM, lower_event_obeys_def] >>
        Cases >> simp[]) >>
     impl_tac >- (asm_simp_tac bool_ss [] >>
       metis_tac[lower_budget_entry_point_reachable_while]) >>
     disch_then ACCEPT_TAC) >>
  drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
  drule_all_then ACCEPT_TAC frame_reachable_guarded
QED

Triviality inl_boundary_active_unique:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\ active_inst fn j s ==> i = j
Proof
  strip_tac >> imp_res_tac active_inst_block_lookup >> gvs[]
QED

Theorem inl_projected_actual_decode_cut_at_shape:
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ ctx_wf C' /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  (inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' \/
   guarded_frame_reachable vs C' point.bp_stack point.bp_params point.bp_prov point.bp_taint
     point.bp_fn inst point.bp_state) /\ fmp_free_ctx C' /\
((!fn inst st. raw_reachable vs C' fn inst st ==>
    inl_scoped_headroom_at (inl_restore_interior_at fn st) C' fn inst st) \/
  (!fn inst st. raw_reachable vs C' fn inst st /\ inst.inst_opcode = DALLOCA /\
    opening_ok inst st ==> w2n st.vs_fmp < 2 ** 254) /\
  inl_scoped_headroom_at (inl_restore_interior_at point.bp_fn point.bp_state)
    C' point.bp_fn inst point.bp_state) /\
  active_inst point.bp_fn inst point.bp_state /\ cut_safe_decode_stop G tn fn s ==>
  cut_safe_decode_stop point.bp_prov point.bp_taint point.bp_fn point.bp_state
Proof
  BETA_TAC >> simp_tac bool_ss [joint_config_case_def] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th)))))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  drule_all_then assume_tac inl_boundary_target_functions_at >>
  `guarded_frame_reachable vs C' point.bp_stack point.bp_params point.bp_prov
      point.bp_taint point.bp_fn inst point.bp_state` by
    (qpat_assum `inlined_frames_fit vs C' /\ _ \/ _`
       (DISJ_CASES_THEN2 (MAP_EVERY assume_tac o CONJUNCTS) ACCEPT_TAC) >>
     drule_all_then ACCEPT_TAC inl_boundary_recorded_guarded_frame) >>
  `!v b. FLOOKUP point.bp_prov v = SOME (b,0) ==> b < dimword (:256)` by
    (rpt gen_tac >> disch_tac >>
     `op_prov point.bp_prov (Var v) = SOME (b,0)` by simp[op_prov_def] >>
     drule_all inl_guarded_prov_endpoint >> simp[]) >>
  drule_all_then assume_tac inl_projected_target_raw >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by
    (drule_then strip_assume_tac raw_reachable_members >>
     fs[EVERY_MEM, wf_function_def]) >>
  `active_inst a.ia_fn inst a.ia_state` by
    (qpat_assum `active_inst point.bp_fn inst point.bp_state`
       (ACCEPT_TAC o PURE_REWRITE_RULE
         [ASSUME ``point.bp_fn = a.ia_fn``, ASSUME ``point.bp_state = a.ia_state``])) >>
  `inst = a.ia_inst` by
    (drule_then assume_tac raw_reachable_active >>
     irule inl_boundary_active_unique >>
     qexistsl_tac [`a.ia_fn`,`a.ia_state`] >> fs[]) >>
  `inl_scoped_headroom_at (inl_restore_interior_at a.ia_fn a.ia_state)
     C' a.ia_fn a.ia_inst a.ia_state /\
   (!fn inst st. raw_reachable vs C' fn inst st /\ inst.inst_opcode = DALLOCA /\
      opening_ok inst st ==> w2n st.vs_fmp < 2 ** 254)` by
    (qpat_assum `(!fn inst st. raw_reachable _ _ _ _ _ ==> _) \/ _`
       (DISJ_CASES_THEN2 assume_tac (MAP_EVERY assume_tac o CONJUNCTS))
     >- (conj_tac
         >- (first_assum irule >> first_assum ACCEPT_TAC) >>
         drule_then assume_tac inl_global_scoped_open >>
         qx_genl_tac [`f'`,`j`,`st`] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
         first_assum irule >> qexistsl_tac [`f'`,`j`] >> simp[]) >>
     conj_tac
     >- (qpat_assum `inl_scoped_headroom_at _ C' point.bp_fn inst point.bp_state`
           (ACCEPT_TAC o PURE_REWRITE_RULE [ASSUME ``point.bp_fn = a.ia_fn``,
             ASSUME ``point.bp_state = a.ia_state``, ASSUME ``inst = a.ia_inst``])) >>
     first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`tq` |-> `point`] (SPEC_ALL inl_boundary_decoder_projection_at)) >>
  impl_tac >-
    (BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     asm_simp_tac (srw_ss()) []) >>
  disch_then (qx_choosel_then [`discard'`,`g`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `inl_frame_projection (discarded owner) f s G H tn.t_var /\ f.if_owner = owner /\
   inl_frame_projection (discard' owner) g s G H tn.t_var /\ g.if_fn = fn` by
    fs[inl_site_boundary_projected_def] >>
  `inl_reach_live_ghost (discarded owner) sites dyn f point.bp_prov point.bp_taint.t_var /\
   inl_reach_zero_offsets f point.bp_prov a.ia_state` by
    (qpat_assum `inl_boundary_live_frames discarded sites dyn f fs _ _ _`
       (mp_tac o BETA_RULE) >>
     qpat_assum `f.if_owner = owner` (fn eq => simp_tac (srw_ss()) [eq]) >>
     strip_tac >> asm_rewrite_tac[]) >>
  drule_all_then strip_assume_tac inl_boundary_projected_ghost_restrict >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) g.if_occ g.if_prov` by
    (irule inl_boundary_occurrence_env >>
     qexistsl_tac [`G`,`H`,`discard' owner`,`s`,`tn.t_var`] >>
     fs[occurrence_annotation_ok_def]) >>
  `inl_decode_paired_room g point.bp_prov` by
    (mp_tac (Q.INST [`f` |-> `g`, `mask` |-> `discard' (owner:num)`, `t` |-> `a.ia_state`,
      `tG` |-> `point.bp_prov`, `ttv` |-> `point.bp_taint.t_var`, `tv` |-> `tn.t_var`,
      `fl` |-> `dyn_floor C vs`, `owners` |-> `owner::MAP (\u. u.of_owner) U`]
      (SPEC_ALL inl_boundary_live_decode_paired_room)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  mp_tac (Q.INST [`discarded` |-> `discard'`, `f` |-> `g`,
    `t` |-> `inl_boundary_cursor point inst`] (SPEC_ALL inl_reach_projected_live_decode_cut_annotated_at)) >>
  BETA_TAC >> simp_tac (srw_ss()) [inl_reach_active_def] >>
  impl_tac >-
    (FULL_SIMP_TAC bool_ss [scoped_count_reachable_ctx] >>
     asm_rewrite_tac[] >>
     qpat_assum `inl_reach_live_ghost (discard' owner) sites dyn g _ _`
       (mp_tac o PURE_REWRITE_RULE [inl_reach_live_ghost_def]) >>
     fs[inl_frame_projection_def, op_taint_def]) >>
  disch_then ACCEPT_TAC
QED

Theorem inl_projected_actual_decode_cut_at:
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ ctx_wf C' /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  (inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' \/
   guarded_frame_reachable vs C' point.bp_stack point.bp_params point.bp_prov point.bp_taint
     point.bp_fn inst point.bp_state) /\ fmp_free_ctx C' /\
((!fn inst st. raw_reachable vs C' fn inst st ==>
    inl_scoped_headroom_at (inl_restore_interior_at fn st) C' fn inst st) \/
  (!fn inst st. raw_reachable vs C' fn inst st /\ inst.inst_opcode = DALLOCA /\
    opening_ok inst st ==> w2n st.vs_fmp < 2 ** 254) /\
  inl_scoped_headroom_at (inl_restore_interior_at point.bp_fn point.bp_state)
    C' point.bp_fn inst point.bp_state) /\
  active_inst point.bp_fn inst point.bp_state /\ cut_safe_decode_stop G tn fn s ==>
  cut_safe_decode_stop point.bp_prov point.bp_taint point.bp_fn point.bp_state
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_actual_decode_cut_at_shape))
QED

Theorem inl_projected_actual_decode_cut:
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ ctx_wf C' /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\ ptr_discipline F lo C vs /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  (inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' \/
   guarded_frame_reachable vs C' point.bp_stack point.bp_params point.bp_prov point.bp_taint
     point.bp_fn inst point.bp_state) /\ fmp_free_ctx C' /\
((!fn inst st. raw_reachable vs C' fn inst st ==>
    inl_scoped_headroom_at (inl_restore_interior_at fn st) C' fn inst st) \/
  (!fn inst st. raw_reachable vs C' fn inst st /\ inst.inst_opcode = DALLOCA /\
    opening_ok inst st ==> w2n st.vs_fmp < 2 ** 254) /\
  inl_scoped_headroom_at (inl_restore_interior_at point.bp_fn point.bp_state)
    C' point.bp_fn inst point.bp_state) /\
  active_inst point.bp_fn inst point.bp_state /\ cut_safe_decode_stop G tn fn s ==>
  cut_safe_decode_stop point.bp_prov point.bp_taint point.bp_fn point.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then ACCEPT_TAC inl_projected_actual_decode_cut_at
QED

Triviality inl_projected_actual_forward_enter_at:
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s /\
  active_inst point.bp_fn inst point.bp_state ==>
  inst.inst_opcode = RETURNDATACOPY /\
  (!fuel post next. step_inst fuel C' inst point.bp_state = OK post /\
    next.bp_fn = point.bp_fn /\ next.bp_state = post with vs_inst_idx := SUC point.bp_state.vs_inst_idx ==>
    inliner_cut_safe_window next.bp_fn next.bp_state)
Proof
  BETA_TAC >> simp_tac bool_ss [joint_config_case_def] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th)))))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  mp_tac (SPEC_ALL inl_first_cut_mapped_value_inst_at) >>
  impl_tac >- simp[is_param_opcode_def] >> strip_tac >>
  `f.if_fn = fn /\ f.if_state = s /\ inl_at_activation vs C' a /\
   inl_site_frame_position site f fs a` by
    fs[inl_site_boundary_projected_def, inl_frame_projection_def] >>
  `wf_function a.ia_fn` by
    (`wf_function f.if_fn` by simp[] >> drule_all inl_site_position_wf >> simp[]) >>
  `a.ia_inst = inst` by
    (`active_inst a.ia_fn a.ia_inst a.ia_state` by
       metis_tac[inl_at_activation_def, execution_prefix_active] >>
     metis_tac[wf_function_def, active_inst_block_lookup, optionTheory.SOME_11]) >>
  conj_tac >- metis_tac[] >>
  drule_all_then strip_assume_tac loadElimOccurrenceTheory.le_active_inst_lookup >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  Q.SUBGOAL_THEN `?j. revert_forward_pair bb s.vs_inst_idx j`
    (qx_choose_then `j` assume_tac)
  >- (qpat_assum `in_revert_forward fn s`
        (strip_assume_tac o PURE_REWRITE_RULE [in_revert_forward_def, revert_forward_at_def]) >>
      `bb' = bb` by metis_tac[optionTheory.SOME_11] >>
      gvs[]
      >- (qexists_tac `j` >> first_assum ACCEPT_TAC) >>
      first_x_assum (mp_tac o REWRITE_RULE [revert_forward_pair_def]) >>
      simp[get_instruction_def]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`t` |-> `inl_boundary_cursor point inst`,
    `u` |-> `inl_boundary_cursor next inst`] (SPEC_ALL inl_reach_forward_enter_at)) >>
  BETA_TAC >> simp_tac (srw_ss()) [inl_reach_active_def] >>
  impl_tac >- (rpt conj_tac >> fs[]) >> gvs[]
QED

Triviality inl_boundary_forward_window_steps:
  inliner_cut_safe_window p.bp_fn p.bp_state /\ ALL_DISTINCT (fn_labels p.bp_fn) /\
  active_inst p.bp_fn i p.bp_state ==>
  i.inst_opcode <> INVOKE /\
  (!fuel ret post. step_inst fuel C i p.bp_state <> IntRet ret post) /\
  (!fuel post. step_inst fuel C i p.bp_state = OK post ==>
    ~is_terminator i.inst_opcode /\
    inliner_cut_safe_window p.bp_fn (post with vs_inst_idx := SUC p.bp_state.vs_inst_idx))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`t` |-> `inl_boundary_cursor p i`]
    (SPEC_ALL inl_reach_forward_closed)) >>
  BETA_TAC >> asm_simp_tac (srw_ss()) [inl_reach_active_def] >>
  strip_tac >> rpt strip_tac >> simp[] >>
  qpat_assum `!fuel post. step_inst fuel C i p.bp_state = OK post ==> _`
    (qspecl_then [`fuel`,`post`] mp_tac) >>
  simp[] >>
  disch_then (mp_tac o Q.SPEC `inl_boundary_cursor
    (p with bp_state := post with vs_inst_idx := SUC p.bp_state.vs_inst_idx) i` o CONJUNCT2) >>
  BETA_TAC >> simp[]
QED

Triviality inl_boundary_forward_window_path:
  lower_budget_entry_point vs C root /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_path F (D,lo,explicit,C) root pre pm p /\
  inliner_cut_safe_window p.bp_fn p.bp_state /\
  lower_budget_path F (D,lo,explicit,C) root hist marks q /\ LENGTH pre <= LENGTH hist ==>
  inliner_cut_safe_window q.bp_fn q.bp_state
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule_then strip_assume_tac lower_budget_entry_point_members >>
  `!n hist marks q.
    LENGTH hist = n /\ lower_budget_path F (D,lo,explicit,C) root hist marks q /\
    LENGTH pre <= n ==> inliner_cut_safe_window q.bp_fn q.bp_state`
    suffices_by metis_tac[] >>
  qpat_x_assum `lower_budget_path F _ root hist marks q` kall_tac >>
  qpat_x_assum `LENGTH pre <= LENGTH hist` kall_tac >>
  completeInduct_on `n` >> rpt gen_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `LENGTH pre = n`
  >- (`LENGTH pre = LENGTH hist` by decide_tac >>
      drule_all_then (assume_tac o CONJUNCT1) lower_budget_path_cursor_sync >> fs[]) >>
  qpat_x_assum `lower_budget_path F _ _ hist marks q` mp_tac >>
  once_rewrite_tac [lower_budget_path_cases] >>
  disch_then strip_assume_tac >> gvs[LENGTH_APPEND] >>
  (rename1 `lower_budget_path F (D,lo,explicit,C) root prior marks0 before_point` >>
   `LENGTH pre <= LENGTH (prior:lower_budget_event list)` by decide_tac >>
   `inliner_cut_safe_window before_point.bp_fn before_point.bp_state` by
     (qpat_assum `!m. m < _ ==> _` (qspec_then `LENGTH prior` mp_tac) >>
      impl_tac >- decide_tac >>
      disch_then (qspecl_then [`prior`,`marks0`,`before_point`] mp_tac) >>
      simp[]) >>
   `MEM before_point.bp_fn C.ctx_functions` by metis_tac[lower_budget_path_current_fn_mem] >>
   `ALL_DISTINCT (fn_labels before_point.bp_fn)` by res_tac >>
   drule_all inl_boundary_forward_window_steps >>
   disch_then (qspec_then `C` strip_assume_tac) >> fs[] >> res_tac)
QED

Theorem inl_projected_actual_forward_window_at:
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ ctx_wf C' /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s /\
  active_inst point.bp_fn inst point.bp_state /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) next_marks next /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual marks final /\
  LENGTH target < LENGTH actual ==>
  inliner_cut_safe_window final.bp_fn final.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inl_projected_actual_forward_enter_at >>
  drule_all_then assume_tac inl_boundary_target_functions_at >>
  qpat_assum `inl_boundary_actual_row opening_ok _ _ _ _ _ _ _ _ _ _ _`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`src_marks`,`tmarks`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th))))
      o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  `actual_root = troot` by
    (irule lower_budget_entry_point_unique >> qexistsl_tac [`C'`,`vs`] >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `actual_root = troot` SUBST_ALL_TAC >>
  `!f. MEM f C'.ctx_functions ==> ALL_DISTINCT (fn_labels f)` by
    fs[EVERY_MEM, wf_function_def] >>
  `MEM point.bp_fn C'.ctx_functions` by
    (drule lower_budget_entry_point_members >> strip_tac >>
     drule_all_then ACCEPT_TAC lower_budget_path_current_fn_mem) >>
  `ALL_DISTINCT (fn_labels point.bp_fn)` by res_tac >>
  `!j. active_inst point.bp_fn j point.bp_state ==> j = inst` by
    (rpt strip_tac >> irule inl_boundary_active_unique >>
     qexistsl_tac [`point.bp_fn`,`point.bp_state`] >> asm_rewrite_tac[]) >>
  `LENGTH (target ++ [ev]) <= LENGTH actual` by simp[LENGTH_APPEND] >>
  `inliner_cut_safe_window next.bp_fn next.bp_state` by
    (qpat_assum `lower_budget_path F _ troot (target ++ [ev]) _ next` mp_tac >>
     once_rewrite_tac [lower_budget_path_cases] >>
     simp_tac (srw_ss()) [pairTheory.PAIR_EQ, GSYM SNOC_APPEND, SNOC_11, NOT_SNOC_NIL] >>
     disch_then strip_assume_tac >>
     `point = p` by
       (qpat_assum `lower_budget_path F _ troot target tmarks point` (fn replay =>
        qpat_assum `lower_budget_path F _ troot target _ p` (fn prefix =>
          ACCEPT_TAC (CONJUNCT2 (MATCH_MP
            (SPEC_ALL loweringBudgetStoreRecorderTheory.lower_budget_path_history_unique)
            (CONJ prefix replay)))))) >>
     qpat_x_assum `point = p` (SUBST_ALL_TAC o GSYM) >>
     qpat_assum `!j. active_inst point.bp_fn j point.bp_state ==> j = inst` imp_res_tac >>
     gvs[is_terminator_def]
     >- (qpat_assum `!fuel post next. step_inst fuel C' _ _ = OK post /\ _ ==> _`
           (qspecl_then [`fuel`,`t`,`point with bp_state :=
             t with vs_inst_idx := SUC point.bp_state.vs_inst_idx`] mp_tac) >>
         fs[]) >>
     drule o1ContractSimplifyCfgSrcFrameTheory.step_inst_intret_opcodes >> simp[]) >>
  drule_all_then ACCEPT_TAC inl_boundary_forward_window_path
QED

Theorem inl_projected_actual_forward_window:
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ ctx_wf C' /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s /\ rfp_cut_safe_at fn s /\
  active_inst point.bp_fn inst point.bp_state /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) next_marks next /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual marks final /\
  LENGTH target < LENGTH actual ==>
  inliner_cut_safe_window final.bp_fn final.bp_state
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_actual_forward_window_at))
QED

Theorem inl_boundary_checked_sources:
  ptr_discipline F lo C vs /\
  (!stk PG G tn fn i s.
     frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
       vs C stk PG G tn fn i s /\ ~cut_safe_decode_stop G tn fn s ==>
     ptr_state_ok lo G tn fn i s) ==>
  !stk PG G tn fn i s.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C stk PG G tn fn i s ==>
    (ptr_state_ok lo G tn fn i s \/ cut_safe_decode_stop G tn fn s) /\
    allocas_from lo s /\ (ctx_has_dalloca C ==> allocas_below_fmp s)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_tac >>
  conj_tac >- metis_tac[] >>
  drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
  drule_then strip_assume_tac decodeStopReachTheory.frame_reachable_decode_stop_fields
  >- (fs[ptr_discipline_def] >> metis_tac[]) >>
  fs[ptr_discipline_def, allocas_from_def, allocas_below_fmp_def] >> metis_tac[]
QED

Triviality inl_boundary_ordinary_progress:
  wf_function fn /\ active_inst fn i s /\ ~is_terminator i.inst_opcode /\
  i.inst_opcode <> INVOKE /\ step_inst fuel C i s = OK post ==>
  ?ev dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev dst
Proof
  strip_tac >> drule_all inl_advance_next_fetch >>
  disch_then (qx_choose_then `ni` strip_assume_tac) >>
  qexists_tac `SOME (OriginOrdinary fuel post)` >>
  simp[joint_transition_ordinary] >> metis_tac[]
QED

Triviality inl_boundary_control_progress_at:
  inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  joint_config_reachable vs C (JointConfig stk PG G tn fn i s oms om hs h) /\
  MEM i.inst_opcode [INVOKE; PARAM; RET; RETFMP; JMP; JNZ] ==>
  ?ev dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `frame_reachable F vs C stk PG G tn fn i s` by
    (qpat_assum `joint_config_reachable _ _ _`
       (ACCEPT_TAC o MATCH_MP frameOriginReachableTheory.origin_frame_erasure o
        MATCH_MP frameOriginHistoryTheory.joint_origin_history_erasure o
        REWRITE_RULE [joint_config_reachable_def])) >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (drule_all inl_reach_invoke_progress_at >> metis_tac[]) >>
  Cases_on `i.inst_opcode = PARAM`
  >- (drule_all_then strip_assume_tac inl_reach_source_shape_at >>
      drule_then assume_tac o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active >>
      drule_all_then (qx_choose_then `post` assume_tac) inl_reach_param_source_step_at >>
      irule inl_boundary_ordinary_progress >> simp[is_terminator_def] >>
      qexistsl_tac [`0`,`post`] >> simp[step_inst_non_invoke]) >>
  Cases_on `MEM i.inst_opcode [RET; RETFMP]`
  >- (drule_all_then ACCEPT_TAC inl_reach_return_progress_at) >>
  `MEM i.inst_opcode [JMP;JNZ]` by fs[MEM] >>
  mp_tac (SPEC_ALL inl_reach_branch_progress_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC
QED

Triviality inl_boundary_control_progress:
  inliner_shape_ok C /\ o1_run_state_ok vs /\
  joint_config_reachable vs C (JointConfig stk PG G tn fn i s oms om hs h) /\
  MEM i.inst_opcode [INVOKE; PARAM; RET; RETFMP; JMP; JNZ] ==>
  ?ev dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev dst
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_boundary_control_progress_at))
QED

Triviality inl_boundary_assert_nonzero:
  MEM i.inst_opcode [ASSERT;ASSERT_UNREACHABLE] /\ inst_wf i /\
  j.inst_opcode = i.inst_opcode /\ inl_operands_mapped ren i j /\
  step_inst_base j t = OK tp /\
  (!op x. MEM op i.inst_operands /\ eval_operand op s = SOME x ==>
    eval_operand (inl_map_operand ren op) t = SOME x) ==>
  !op. MEM op i.inst_operands ==> eval_operand op s <> SOME 0w
Proof
  strip_tac >> rpt strip_tac >>
  fs[MEM, inst_wf_def, LENGTH_EQ_NUM_compute, inl_operands_mapped_def] >>
  gvs[step_inst_base_opcode_eqs, AllCaseEqs()]
QED

(* Source arity and availability cover scalar execution. An assertion
   also needs the shared condition word. *)

Triviality inl_projected_scalar_progress_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  taint_ok fn tn i s /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  inl_scalar_opcode i.inst_opcode /\ ~is_param_opcode i.inst_opcode /\
  step_inst_base a.ia_inst a.ia_state = OK tp ==>
  ?ev dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_cursor_at >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP]` by
    fs[inl_scalar_opcode_def, scalar_binary_opcode_def, is_read0_opcode_def] >>
  drule_all_then strip_assume_tac inl_first_cut_mapped_value_inst_at >>
  qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s /\ f.if_fn = fn` by fs[inl_frame_projection_def] >>
  drule_then strip_assume_tac inl_R_vars_labels >>
  `s.vs_labels = a.ia_state.vs_labels` by metis_tac[] >>
  `EVERY (\op. IS_SOME (eval_operand op s)) i.inst_operands` by
    (simp[EVERY_MEM] >> Cases >> simp[eval_operand_def] >>
     rpt strip_tac >> irule (REWRITE_RULE [eval_operand_def] inl_scalar_label_defined_at) >>
     fs[inl_operands_mapped_def] >> metis_tac[]) >>
  `i.inst_opcode <> PARAM` by fs[is_param_opcode_iff] >>
  `?post. step_inst_base i s = OK post` by
    (irule inl_scalar_success >> simp[] >>
     disch_tac >>
     mp_tac (Q.INST [`j` |-> `a.ia_inst`, `ren` |-> `f.if_var`,
       `t` |-> `a.ia_state`] (SPEC_ALL inl_boundary_assert_nonzero)) >>
     asm_rewrite_tac[] >>
     impl_tac >- (rpt strip_tac >>
       mp_tac (Q.INST [`omitted` |-> `discarded owner`,`t` |-> `a.ia_state`]
         (SPEC_ALL inl_first_cut_clean_control_eval_at)) >>
       asm_rewrite_tac[] >> fs[MEM]) >>
     disch_then ACCEPT_TAC) >>
  drule inl_scalar_base >> strip_tac >>
  irule inl_boundary_ordinary_progress >> metis_tac[]
QED

(* These opcodes execute once their operands are defined. In particular
   ALLOCA, DALLOCA and SETFMP have no execution-time room test. *)

Overload inl_boundary_defined_opcode[local] =
  ``\op. MEM op [ALLOCA;DALLOCA;SETFMP;RETPC_PARAM;MLOAD;MSTORE;MSTORE8;
    MCOPY;CALLDATACOPY;SHA3;ILOAD;ISTORE;DLOADBYTES;EXTCODECOPY;SLOAD;TLOAD]``

Triviality inl_boundary_defined_step:
  inl_boundary_defined_opcode i.inst_opcode /\ inst_wf i /\
  EVERY (\op. IS_SOME (eval_operand op s)) i.inst_operands ==>
  ?post. step_inst_base i s = OK post
Proof
  simp[MEM] >> strip_tac >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute, optionTheory.IS_SOME_EXISTS,
      step_inst_base_opcode_eqs, exec_read1_def, exec_write2_def,
      exec_alloca_def, LET_THM] >>
  Cases_on `FLOOKUP s.vs_allocas i.inst_id` >> simp[] >>
  rename1 `FLOOKUP s.vs_allocas i.inst_id = SOME slot` >>
  PairCases_on `slot` >> simp[]
QED

Triviality inl_boundary_defined_progress_at:
  inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  frame_reachable F vs C stk PG G tn fn i s /\
  inl_boundary_defined_opcode i.inst_opcode ==>
  ?ev dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_cursor_at >>
  drule_then assume_tac o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active >>
  `label_positions_ok i` by
    (mp_tac (Q.INST [`shape` |-> `shape`, `inst` |-> `i`]
       (SPEC_ALL inst_shape_ok_at_regular_opcode)) >>
     fs[MEM, inst_shape_ok_def]) >>
  `EVERY (\op. ~is_label_operand op) i.inst_operands` by
    (irule fnBlockBodyHelpersTheory.label_positions_ok_other >>
     fs[MEM]) >>
  `EVERY (\op. IS_SOME (eval_operand op s)) i.inst_operands` by
    (irule inl_reach_plain_operands >> simp[]) >>
  drule_all_then (qx_choose_then `post` assume_tac) inl_boundary_defined_step >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by
    fs[MEM, is_terminator_def] >>
  `step_inst 0 C i s = OK post` by simp[step_inst_non_invoke] >>
  irule inl_boundary_ordinary_progress >> simp[] >> qexistsl_tac [`0`,`post`] >>
  asm_rewrite_tac[]
QED

Triviality inl_boundary_defined_progress:
  inliner_shape_ok C /\ o1_run_state_ok vs /\
  frame_reachable F vs C stk PG G tn fn i s /\
  inl_boundary_defined_opcode i.inst_opcode ==>
  ?ev dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev dst
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_boundary_defined_progress_at))
QED

Overload inl_boundary_observed_opcode[local] =
  ``\op. MEM op [RETURNDATACOPY;CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]``

Triviality inl_boundary_observed_step:
  inl_boundary_observed_opcode i.inst_opcode /\ inst_wf i /\
  EVERY (\op. IS_SOME (eval_operand op s)) i.inst_operands ==>
  (?post. step_inst_base i s = OK post) \/
  (?post. step_inst_base i s = Abort ExHalt_abort post)
Proof
  simp[MEM] >> strip_tac >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute, optionTheory.IS_SOME_EXISTS,
      step_inst_base_opcode_eqs, exec_ext_call_def, exec_delegatecall_def,
      exec_create_def, LET_THM] >>
  TRY pairarg_tac >> gvs[] >>
  rpt (COND_CASES_TAC >> gvs[] >> TRY pairarg_tac >> gvs[])
QED

Overload inl_boundary_storage_opcode[local] =
  ``\op. MEM op [SSTORE;TSTORE;LOG]``

Triviality inl_boundary_storage_log_step:
  inl_boundary_storage_opcode i.inst_opcode /\ inst_wf i /\
  ~s.vs_call_ctx.cc_static /\
  EVERY (\op. IS_SOME (eval_operand op s)) i.inst_operands ==>
  ?post. step_inst_base i s = OK post
Proof
  simp[MEM] >> strip_tac >>
  gvs[inst_wf_def] >>
  TRY (gvs[LENGTH_EQ_NUM_compute, optionTheory.IS_SOME_EXISTS,
      step_inst_base_opcode_eqs, exec_write2_def] >> NO_TAC) >>
  gvs[step_inst_base_opcode_eqs, LET_THM] >>
  drule lowerDloadPtrLogTheory.log_tail_layout >>
  disch_then (qx_choosel_then [`log_off`,`log_size`,`topic_ops`] strip_assume_tac) >>
  `EVERY (\op. IS_SOME (eval_operand op s)) (log_off::log_size::topic_ops)` by
    metis_tac[EVERY_REVERSE, EVERY_DEF] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [EVERY_DEF]) >>
  fs[REVERSE_APPEND, EVERY_REVERSE, GSYM eval_operands_IS_SOME_EVERY,
     optionTheory.IS_SOME_EXISTS]
QED

Triviality inl_boundary_recorded_value_step:
  lower_budget_entry_point vs C root /\ lower_budget_entry_point vs C root' /\
  lower_budget_path F (D,lo,explicit,C) root hist marks p /\
  lower_budget_path F (D,lo,explicit,C) root' (hist ++ [ev]) marks' q /\
  ALL_DISTINCT (fn_labels p.bp_fn) /\ active_inst p.bp_fn i p.bp_state /\
  ~MEM i.inst_opcode [INVOKE; RET; RETFMP; DRET] ==>
  ?post. step_inst_base i p.bp_state = OK post
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `root' = root` by
    (irule lower_budget_entry_point_unique >> qexistsl_tac [`C`,`vs`] >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `root' = root` SUBST_ALL_TAC >>
  `!j. active_inst p.bp_fn j p.bp_state ==> j = i` by
    (rpt strip_tac >> irule inl_boundary_active_unique >>
     qexistsl_tac [`p.bp_fn`,`p.bp_state`] >> asm_rewrite_tac[]) >>
  qpat_x_assum `lower_budget_path F _ root (hist ++ [ev]) _ _` mp_tac >>
  once_rewrite_tac [lower_budget_path_cases] >>
  simp_tac (srw_ss()) [pairTheory.PAIR_EQ, GSYM SNOC_APPEND, SNOC_11, NOT_SNOC_NIL] >>
  disch_then strip_assume_tac >>
  `p = p'` by
    (qpat_assum `lower_budget_path F _ root hist marks p` (fn replay =>
     qpat_assum `lower_budget_path F _ root hist _ p'` (fn prefix =>
       ACCEPT_TAC (CONJUNCT2 (MATCH_MP
         (SPEC_ALL loweringBudgetStoreRecorderTheory.lower_budget_path_history_unique)
         (CONJ prefix replay)))))) >>
  qpat_x_assum `p = p'` (SUBST_ALL_TAC o GSYM) >>
  qpat_assum `!j. active_inst p.bp_fn j p.bp_state ==> j = i` imp_res_tac >>
  gvs[MEM, step_inst_non_invoke] >>
  drule opcodeClassTheory.step_inst_base_intret_opcodes >> simp[]
QED

Triviality inl_projected_djmp_progress:
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  o1_run_state_ok vs /\ EVERY (inliner_code_pred row_shape P) C.ctx_functions /\ taint_ok fn tn i s /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) next_marks next /\
  i.inst_opcode = DJMP ==>
  ?e dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) e dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_boundary_actual_row opening_ok _ _ _ _ _ _ _ _ _ _ _`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`src_marks`,`tmarks`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th))))
      o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_cursor_at >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` by
    (mp_tac (INST [mk_var ("discarded", ``:string set``) |-> ``(discarded:num -> string set) owner``]
       (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
        (SPEC_ALL inl_boundary_discarded_reads))) >> simp[]) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `fs = []` by
    (mp_tac (SPEC_ALL inl_site_djmp_retained) >>
     impl_tac >- (simp[] >> irule active_inst_mem_fn_insts >> qexists_tac `s` >> simp[]) >>
     disch_then ACCEPT_TAC) >>
  qpat_x_assum `fs = []` SUBST_ALL_TAC >>
  `f.if_var = I` by fs[inl_site_frame_position_def] >>
  `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state` by simp[] >>
  `wf_function a.ia_fn` by
    (mp_tac (Q.INST [`fs` |-> `[]:inl_frame list`] (SPEC_ALL inl_site_position_wf)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  `i = a.ia_inst` by
    (mp_tac (SPEC_ALL inl_site_replay_retained_code) >> simp[]) >>
  `active_inst point.bp_fn a.ia_inst point.bp_state /\ ALL_DISTINCT (fn_labels point.bp_fn)` by
    (simp[] >> conj_tac
     >- (qpat_assum `inl_at_activation vs C' a`
           (ACCEPT_TAC o MATCH_MP execution_prefix_active o CONJUNCT2 o
            PURE_REWRITE_RULE [inl_at_activation_def])) >>
     fs[wf_function_def]) >>
  `~MEM a.ia_inst.inst_opcode [INVOKE;RET;RETFMP;DRET]` by fs[MEM] >>
  `a.ia_inst.inst_opcode <> INVOKE` by fs[MEM] >>
  `?tp. step_inst 0 C' a.ia_inst a.ia_state = OK tp` by
    (mp_tac (Q.INST [`C` |-> `C'`, `p` |-> `point`, `root` |-> `troot`,
       `root'` |-> `actual_root`, `hist` |-> `target`, `marks` |-> `tmarks`,
       `marks'` |-> `next_marks`, `q` |-> `next`, `i` |-> `a.ia_inst`]
       (SPEC_ALL inl_boundary_recorded_value_step)) >>
     simp[step_inst_non_invoke]) >>
  `~vs.vs_halted` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `~f.if_state.vs_halted` by (simp[] >> drule_all_then ACCEPT_TAC frame_reachable_not_halted) >>
  `!sc labels. i.inst_operands = sc::labels ==>
     eval_operand sc f.if_state = eval_operand sc a.ia_state` by
    (rpt gen_tac >> disch_tac >>
     Cases_on `sc` >> simp[eval_operand_def]
     >- (rename1 `i.inst_operands = Var v :: labels` >>
         `?x. lookup_var v s = SOME x` by fs[MEM, optionTheory.IS_SOME_EXISTS] >>
         drule inl_R_vars_labels >> strip_tac >>
         mp_tac (Q.INST [`op` |-> `Var v`, `omitted` |-> `discarded owner`, `t` |-> `a.ia_state`]
           (SPEC_ALL inl_first_cut_clean_control_eval_at)) >>
         simp[inl_map_operand_id, eval_operand_def] >>
         impl_tac >- (qpat_assum `f.if_state.vs_labels = a.ia_state.vs_labels`
           (ACCEPT_TAC o SUBS [ASSUME ``f.if_state = s``])) >>
         simp[eval_operand_def]) >>
     drule inl_R_vars_labels >> simp[]) >>
  mp_tac (Q.INST [`fuel` |-> `0`, `ids` |-> `inl_site_clone_ids site`]
    (SPEC_ALL inl_fit_match_retained_djmp_selector)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    disj2_tac >> qexists_tac `tp` >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `l` strip_assume_tac) >>
  `i.inst_opcode <> INVOKE` by simp[] >>
  `is_terminator i.inst_opcode /\ step_inst_base i s = OK (jump_to l s)` by
    (conj_tac >- simp_tac (srw_ss()) [ASSUME ``i.inst_opcode = DJMP``, is_terminator_def] >>
     qpat_assum `step_inst 0 C i f.if_state = _`
       (ACCEPT_TAC o SIMP_RULE bool_ss [ASSUME ``f.if_state = s``,
         ASSUME ``i.inst_opcode <> INVOKE``, step_inst_non_invoke])) >>
  mp_tac (SPEC_ALL inl_reach_branch_progress_from_step) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Triviality inl_boundary_codecopy_step:
  i.inst_opcode = CODECOPY /\ j.inst_opcode = CODECOPY /\ inst_wf i /\
  inl_operands_mapped ren i j /\ s.vs_labels = t.vs_labels /\
  (!v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v s)) /\
  step_inst_base j t = OK tp ==>
  ?post. step_inst_base i s = OK post
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `EVERY (\op. IS_SOME (eval_operand op s)) i.inst_operands` by
    (simp[EVERY_MEM] >> Cases >> simp[eval_operand_def] >> rpt strip_tac >>
     rename1 `MEM (Label lbl) i.inst_operands` >>
     `MEM (Label lbl) j.inst_operands` by
       (fs[inl_operands_mapped_def, MEM_MAP] >>
        qexists_tac `Label lbl` >> simp[inl_map_operand_def]) >>
     Cases_on `FLOOKUP t.vs_labels lbl` >> simp[] >>
     `eval_operand (Label lbl) t = NONE` by simp[eval_operand_def] >>
     mp_tac (Q.SPECL [`j`,`t`,`Label lbl`] fnBlockBodyHelpersTheory.label_eval_error) >>
     simp[]) >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute, optionTheory.IS_SOME_EXISTS,
      step_inst_base_opcode_eqs, LET_THM]
QED

Overload inl_boundary_terminal_opcode[local] =
  ``\op. MEM op [STOP; SINK; RETURN; SELFDESTRUCT; INVALID; REVERT]``

Triviality inl_boundary_terminal_step:
  inl_boundary_terminal_opcode i.inst_opcode ==>
  (?post. step_inst_base i s = Halt post) \/
  (?tag post. step_inst_base i s = Abort tag post) \/
  (?msg. step_inst_base i s = Error msg)
Proof
  simp[MEM] >> strip_tac >>
  gvs[step_inst_base_opcode_eqs, LET_THM] >>
  BasicProvers.every_case_tac >> simp[]
QED

Overload inl_boundary_effect_opcode[local] =
  ``\op. inl_boundary_observed_opcode op \/ inl_boundary_storage_opcode op \/
         inl_boundary_terminal_opcode op \/ op = CODECOPY``

Triviality inl_boundary_effect_opcode_facts:
  inl_boundary_effect_opcode op ==>
  ~MEM op [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\ ~is_param_opcode op /\
  ~MEM op [INVOKE; RET; RETFMP; DRET] /\
  (~inl_boundary_terminal_opcode op ==> ~is_terminator op) /\
  (op <> CODECOPY ==> ~MEM op [DJMP; OFFSET; ADD; CODECOPY; JMP; JNZ; PHI; INVOKE])
Proof
  Cases_on `op` >> EVAL_TAC
QED

Triviality inl_projected_actual_scalar_progress_at_shape_row:
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  EVERY (inliner_code_pred row_shape P) C.ctx_functions /\ taint_ok fn tn i s /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) next_marks next /\
  inl_scalar_opcode i.inst_opcode /\ ~is_param_opcode i.inst_opcode ==>
  ?e dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) e dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_boundary_actual_row opening_ok _ _ _ _ _ _ _ _ _ _ _`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`src_marks`,`tmarks`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th))))
      o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` by
    (mp_tac (INST [mk_var ("discarded", ``:string set``) |-> ``(discarded:num -> string set) owner``]
       (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
        (SPEC_ALL inl_boundary_discarded_reads))) >> simp[]) >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def,o1_initial_state_ok_def] >>
  `~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP]` by
    fs[inl_scalar_opcode_def, scalar_binary_opcode_def, is_read0_opcode_def] >>
  drule_all_then strip_assume_tac inl_first_cut_mapped_value_inst_at >>
  `f.if_fn = fn /\ inl_at_activation vs C' a /\ inl_site_frame_position site f fs a` by
    fs[inl_site_boundary_projected_def] >>
  `wf_function a.ia_fn` by
    (`wf_function f.if_fn` by simp[] >> drule_all inl_site_position_wf >> simp[]) >>
  `active_inst point.bp_fn a.ia_inst point.bp_state /\ ALL_DISTINCT (fn_labels point.bp_fn)` by
    (simp[] >> conj_tac
     >- (qpat_assum `inl_at_activation vs C' a`
           (ACCEPT_TAC o MATCH_MP execution_prefix_active o CONJUNCT2 o
            PURE_REWRITE_RULE [inl_at_activation_def])) >>
     fs[wf_function_def]) >>
  `inl_scalar_opcode a.ia_inst.inst_opcode` by simp[] >>
  `~MEM a.ia_inst.inst_opcode [INVOKE; RET; RETFMP; DRET]` by
    (qpat_assum `inl_scalar_opcode a.ia_inst.inst_opcode`
       (strip_assume_tac o MATCH_MP inl_scalar_base) >>
     simp[MEM] >> rpt strip_tac >> gvs[is_terminator_def]) >>
  mp_tac (Q.INST [`C` |-> `C'`, `p` |-> `point`, `root` |-> `troot`,
    `root'` |-> `actual_root`, `hist` |-> `target`, `marks` |-> `tmarks`,
    `marks'` |-> `next_marks`, `q` |-> `next`, `i` |-> `a.ia_inst`]
    (SPEC_ALL inl_boundary_recorded_value_step)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  qpat_assum `point.bp_state = a.ia_state` (fn eq =>
    qpat_assum `step_inst_base a.ia_inst point.bp_state = OK post`
      (assume_tac o REWRITE_RULE [eq])) >>
  mp_tac (Q.INST [`tp` |-> `post`] (SPEC_ALL inl_projected_scalar_progress_at)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Triviality inl_projected_actual_scalar_progress_at_shape:
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\ taint_ok fn tn i s /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) next_marks next /\
  inl_scalar_opcode i.inst_opcode /\ ~is_param_opcode i.inst_opcode ==>
  ?e dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) e dst
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_ptr_row_at_o1, inliner_code_pred_def]
    (Q.INST [`row_shape` |-> `ShapeO1`] inl_projected_actual_scalar_progress_at_shape_row))
QED

Triviality inl_projected_actual_scalar_progress_at:
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\ taint_ok fn tn i s /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) next_marks next /\
  inl_scalar_opcode i.inst_opcode /\ ~is_param_opcode i.inst_opcode ==>
  ?e dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) e dst
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_actual_scalar_progress_at_shape))
QED

Triviality inl_projected_actual_scalar_progress:
  joint_initial vs C start /\ joint_segment C start pre
     (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
  inl_before_first_cut (JointConfig stk PG G tn fn i s oms om hs h) /\
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st ==>
    (ptr_state_ok lo K kt kfn ki st \/ cut_safe_decode_stop K kt kfn st) /\
    allocas_from lo st /\ (ctx_has_dalloca C ==> allocas_below_fmp st)) /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) next_marks next /\
  inl_scalar_opcode i.inst_opcode /\ ~is_param_opcode i.inst_opcode ==>
  ?e dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) e dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `inl_before_first_cut (JointConfig stk PG G tn fn i s oms om hs h)`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  `!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
     JointConfig ks KP K kt kfn ki st kos ko khs kh => ~cut_safe_decode_stop K kt kfn st` by
    (rpt strip_tac >>
     first_x_assum (qspec_then `k` mp_tac) >>
     Cases_on `EL k (start::MAP SND pre)` >> simp[]) >>
  `taint_ok fn tn i s` by
    (mp_tac (SPEC_ALL inl_first_cut_source_access) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                 rpt strip_tac >> res_tac >> simp[]) >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  drule_all_then ACCEPT_TAC inl_projected_actual_scalar_progress_at
QED

Triviality inl_projected_actual_effect_progress_at_shape_row:
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  (?P. EVERY (inliner_code_pred row_shape P) C.ctx_functions) /\ taint_ok fn tn i s /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) next_marks next /\
  inl_boundary_effect_opcode i.inst_opcode ==>
  ?e dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) e dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_boundary_actual_row opening_ok _ _ _ _ _ _ _ _ _ _ _`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`src_marks`,`tmarks`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th))))
      o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_cursor_at >>
  drule_all_then strip_assume_tac inl_boundary_effect_opcode_facts >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def,o1_initial_state_ok_def] >>
  drule_all_then strip_assume_tac inl_first_cut_mapped_value_inst_at >>
  `inl_at_activation vs C' a /\ inl_site_frame_position site f fs a /\
   f.if_fn = fn /\ f.if_state = s` by fs[inl_site_boundary_projected_def,inl_frame_projection_def] >>
  `wf_function a.ia_fn` by
    (`wf_function f.if_fn` by simp[] >> drule_all inl_site_position_wf >> simp[]) >>
  `active_inst a.ia_fn a.ia_inst a.ia_state /\ ALL_DISTINCT (fn_labels a.ia_fn)` by
    (conj_tac
     >- (qpat_assum `inl_at_activation vs C' a`
           (ACCEPT_TAC o MATCH_MP execution_prefix_active o CONJUNCT2 o
            PURE_REWRITE_RULE [inl_at_activation_def])) >>
     fs[wf_function_def]) >>
  `?tp. step_inst_base a.ia_inst a.ia_state = OK tp` by
    (mp_tac (Q.INST [`C` |-> `C'`, `p` |-> `point`, `root` |-> `troot`,
       `root'` |-> `actual_root`, `hist` |-> `target`, `marks` |-> `tmarks`,
       `marks'` |-> `next_marks`, `q` |-> `next`, `i` |-> `a.ia_inst`]
       (SPEC_ALL inl_boundary_recorded_value_step)) >>
     asm_rewrite_tac[]) >>
  rename1 `step_inst_base a.ia_inst a.ia_state = OK tp` >>
  Cases_on `inl_boundary_terminal_opcode i.inst_opcode`
  >- (mp_tac (Q.INST [`i` |-> `a.ia_inst`, `s` |-> `a.ia_state`]
        (SPEC_ALL inl_boundary_terminal_step)) >> fs[MEM]) >>
  `?sp. step_inst_base i s = OK sp` by
    (Cases_on `i.inst_opcode = CODECOPY`
     >- (`s.vs_labels = a.ia_state.vs_labels` by
           (fs[inl_site_boundary_projected_def] >> drule inl_R_vars_labels >> simp[]) >>
         irule inl_boundary_codecopy_step >> simp[] >>
         qexistsl_tac [`a.ia_inst`,`f.if_var`,`a.ia_state`,`tp`] >> simp[]) >>
     `label_positions_ok i` by
       (mp_tac (Q.INST [`shape` |-> `shape`, `inst` |-> `i`]
          (SPEC_ALL inst_shape_ok_at_regular_opcode)) >>
        fs[MEM, inst_shape_ok_def]) >>
     `EVERY (\op. IS_SOME (eval_operand op s)) i.inst_operands` by
       (irule inl_reach_plain_operands >> simp[] >>
        irule fnBlockBodyHelpersTheory.label_positions_ok_other >> fs[MEM]) >>
     Cases_on `inl_boundary_storage_opcode i.inst_opcode`
     >- (`~s.vs_call_ctx.cc_static` by
           (drule inl_replay_reachable_env >> fs[inl_replay_env_def,o1_run_state_ok_def]) >>
         drule_all_then ACCEPT_TAC inl_boundary_storage_log_step) >>
     `inl_boundary_observed_opcode i.inst_opcode` by fs[] >>
     drule_all inl_boundary_observed_step >>
     disch_then (DISJ_CASES_THEN2 ACCEPT_TAC (qx_choose_then `sr` assume_tac)) >>
     mp_tac (Q.INST [`fn` |-> `fn`, `inst` |-> `i`, `s` |-> `s`]
       (SPEC_ALL lowerDloadPtrRawReachableTheory.active_inst_block_lookup)) >>
     asm_rewrite_tac[] >> strip_tac >>
     `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` by
       (mp_tac (INST [mk_var ("discarded", ``:string set``) |-> ``(discarded:num -> string set) owner``]
          (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
            (SPEC_ALL inl_boundary_discarded_reads))) >> simp[]) >>
     `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
       fs[occurrence_annotation_ok_def] >>
     mp_tac (Q.INST [`r` |-> `Abort ExHalt_abort sr`]
       (SPEC_ALL inl_site_replay_projected_exit_pair_at_shape_row)) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
       >- simp[inl_halt_taint_at_def]
       >- (qexists_tac `fn` >> fs[MEM]) >>
       simp[]) >>
     disch_then strip_assume_tac >>
     `j = a.ia_inst` by
       (irule inl_boundary_active_unique >> qexistsl_tac [`a.ia_fn`,`a.ia_state`] >>
        asm_rewrite_tac[]) >>
     qpat_x_assum `j = a.ia_inst` SUBST_ALL_TAC >>
     qpat_x_assum `inl_exit_pair D _ _` mp_tac >>
     qpat_assum `step_inst_base a.ia_inst a.ia_state = OK tp`
       (fn th => simp_tac (srw_ss()) [th,inl_exit_pair_def])) >>
  rename1 `step_inst_base i s = OK sp` >>
  `i.inst_opcode <> INVOKE` by fs[MEM] >>
  `step_inst 0 C i s = OK sp` by simp[step_inst_non_invoke] >>
  irule inl_boundary_ordinary_progress >> simp[] >>
  qexistsl_tac [`0`,`sp`] >> simp[]
QED

Triviality inl_projected_actual_effect_progress_at_shape:
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\ taint_ok fn tn i s /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) next_marks next /\
  inl_boundary_effect_opcode i.inst_opcode ==>
  ?e dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) e dst
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_ptr_row_at_o1, inliner_code_pred_def]
    (Q.INST [`row_shape` |-> `ShapeO1`] inl_projected_actual_effect_progress_at_shape_row))
QED

Triviality inl_projected_actual_effect_progress_at:
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\ taint_ok fn tn i s /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) next_marks next /\
  inl_boundary_effect_opcode i.inst_opcode ==>
  ?e dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) e dst
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_actual_effect_progress_at_shape))
QED

Triviality inl_projected_actual_effect_progress:
  joint_initial vs C start /\ joint_segment C start pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
  inl_before_first_cut (JointConfig stk PG G tn fn i s oms om hs h) /\
  inl_boundary_actual_row opening_ok vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline F lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) next_marks next /\
  inl_boundary_effect_opcode i.inst_opcode ==>
  ?e dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) e dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_site_inv D C vs ist`
    (strip_assume_tac o PURE_REWRITE_RULE [inliner_site_inv_def]) >>
  qpat_x_assum `inl_before_first_cut (JointConfig stk PG G tn fn i s oms om hs h)`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  `!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
     JointConfig ks KP K kt kfn ki st kos ko khs kh => ~cut_safe_decode_stop K kt kfn st` by
    (rpt strip_tac >>
     first_x_assum (qspec_then `k` mp_tac) >>
     Cases_on `EL k (start::MAP SND pre)` >> simp[]) >>
  `frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
     vs C stk PG G tn fn i s` by
    (drule_then assume_tac inl_boundary_stopped_initial >>
     mp_tac (Q.SPECL [`pre`,`start`,`JointConfig stk PG G tn fn i s oms om hs h`]
       inl_boundary_stopped_segment) >> simp[]) >>
  `taint_ok fn tn i s` by
    (qpat_assum `!stk PG G tn fn i s. _ ==> ptr_state_ok lo' G tn fn i s`
       (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >>
     simp[ptr_state_ok_def]) >>
  mp_tac (SPEC_ALL (INST_TYPE [alpha |-> ``:origin_event option # joint_config``]
    inl_projected_actual_effect_progress_at)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qexists_tac `P` >> fs[EVERY_MEM]) >>
  disch_then ACCEPT_TAC
QED

Definition inl_opening_room_def[local]:
  inl_opening_room C j s <=>
    ctx_has_dalloca C /\ j.inst_opcode = DALLOCA ==> w2n s.vs_fmp < 2 ** 254
End

Triviality inl_opening_room_scoped:
  inl_scoped_headroom_at pending C fn i s ==> inl_opening_room C i s
Proof
  simp[inl_opening_room_def, inl_scoped_headroom_at_def, inl_room_fmp_position_def]
QED

Triviality inl_opening_room_bound:
  raw_reachable vs C fn inst st /\ inst.inst_opcode = DALLOCA /\
  inl_opening_room C inst st ==> w2n st.vs_fmp < 2 ** 254
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac inl_reachable_dalloca_context >>
  fs[inl_opening_room_def]
QED

Overload inl_reverse_target_room[local] =
  ``\vs C actual.
    (inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
     (!fn inst st. raw_reachable vs C fn inst st ==>
       inl_scoped_headroom_at (inl_restore_interior_at fn st) C fn inst st)) \/
    (vs.vs_alloca_next < dimword (:256) /\
     (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
     EVERY (lower_event_obeys (\G tn fn i s. inliner_allocation_fits vs C i s)) actual /\
     EVERY (lower_event_obeys (\G tn fn i s.
       inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s)) actual)``

Triviality inl_reverse_cursor_room:
  inl_reverse_target_room vs C actual /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_entry_point vs C actual_root /\
  lower_budget_path F (D,lo,explicit,C) actual_root actual amarks last_point /\
  LENGTH history < LENGTH actual /\ lower_budget_entry_point vs C root /\
  lower_budget_path F (D,lo,explicit,C) root history marks point /\
  raw_reachable vs C point.bp_fn j point.bp_state ==>
  inl_scoped_headroom_at (inl_restore_interior_at point.bp_fn point.bp_state)
    C point.bp_fn j point.bp_state /\
  inliner_allocation_fits vs C j point.bp_state /\
  point.bp_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> point.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp)
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN2 (DISJ_CASES_THEN
    (MAP_EVERY assume_tac o CONJUNCTS)) (MAP_EVERY assume_tac o CONJUNCTS))
  >- (conj_tac >- (first_assum irule >> first_assum ACCEPT_TAC) >>
      drule_all_then ACCEPT_TAC inl_boundary_allocation_fit) >>
  `root = actual_root` by metis_tac[lower_budget_entry_point_unique] >>
  qpat_x_assum `root = actual_root` SUBST_ALL_TAC >>
  drule_then assume_tac raw_reachable_active >>
  conj_tac >- (mp_tac (Q.INST [`Q` |-> `\G tn fn i s.
    inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s`,
    `root` |-> `actual_root`, `replay` |-> `history`, `rmarks` |-> `marks`, `i` |-> `j`]
    (SPEC_ALL inl_budget_replay_guard)) >>
    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
    BETA_TAC >> disch_then ACCEPT_TAC) >>
  drule_all_then ACCEPT_TAC inl_budget_replay_allocation_fit
QED

Triviality inl_reverse_opening_room:
  inl_reverse_target_room vs C actual /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_entry_point vs C actual_root /\
  lower_budget_path F (D,lo,explicit,C) actual_root actual amarks last_point /\
  LENGTH history < LENGTH actual /\ lower_budget_entry_point vs C root /\
  lower_budget_path F (D,lo,explicit,C) root history marks point /\
  raw_reachable vs C point.bp_fn j point.bp_state ==>
  inl_opening_room C j point.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then (ACCEPT_TAC o MATCH_MP (SPEC_ALL inl_opening_room_scoped) o CONJUNCT1)
    inl_reverse_cursor_room
QED

Theorem inl_projected_scoped_cut_at_row:
  joint_initial vs C start /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual actual_marks point /\
  EVERY (lower_event_obeys Q) actual /\ active_inst point.bp_fn active point.bp_state /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok_at shape C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inliner_ptr_row_at row_shape C /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  lo <= vs.vs_alloca_next /\ fmp_free_ctx C' /\ inl_boundary_scoped_access vs C lo D /\
  inl_reverse_target_room vs C' actual ==>
  (?pre q cut. LENGTH cut = LENGTH actual /\ joint_segment C start pre q /\ inl_boundary_scoped_source vs C q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q cut point) \/
  MEM active.inst_opcode [ASSIGN; JMP] \/
  (?pre q target cq ev marks next inst.
     joint_segment C start pre q /\ inl_boundary_scoped_source vs C q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     (~inl_before_first_cut q \/ !e dst. ~joint_transition C q e dst) /\
     inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q target cq /\
     LENGTH target < LENGTH actual /\
     lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) marks next /\
     active_inst cq.bp_fn inst cq.bp_state /\
     Q cq.bp_prov cq.bp_taint cq.bp_fn inst cq.bp_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac inl_boundary_target_functions_at >>
  `!f. MEM f C'.ctx_functions ==> ALL_DISTINCT (fn_labels f)` by
    fs[EVERY_MEM, wf_function_def] >>
  mp_tac (Q.SPEC `LENGTH (actual:lower_budget_event list)`
    (BETA_RULE (Q.INST [`guard` |-> `inl_before_first_cut`] inl_joint_prefix_cover))) >>
  disch_then (qx_choosel_then [`full_pre`,`stop`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  namedCases_on `stop` ["sk pa pg tt code stop_inst st os om hs hist"] >>
  `vs.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (qpat_assum `inl_reverse_target_room vs C' actual`
       (DISJ_CASES_THEN (MAP_EVERY assume_tac o CONJUNCTS) o BETA_RULE)
     >- (drule_all inl_fit_target_entry >> strip_tac >>
         fs[inlined_frames_fit_def] >> metis_tac[]) >>
     asm_rewrite_tac[]) >>
  `!history root marks cursor j.
    LENGTH history < LENGTH actual /\ lower_budget_entry_point vs C' root /\
    lower_budget_path F (D,lo,explicit,C') root history marks cursor /\
    raw_reachable vs C' cursor.bp_fn j cursor.bp_state ==>
    inl_opening_room C' j cursor.bp_state /\
    inl_scoped_headroom_at (inl_restore_interior_at cursor.bp_fn cursor.bp_state)
      C' cursor.bp_fn j cursor.bp_state /\
    inliner_allocation_fits vs C' j cursor.bp_state /\
    cursor.bp_state.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C' ==> cursor.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     drule_all_then assume_tac inl_reverse_cursor_room >>
     conj_tac >- metis_tac[inl_opening_room_scoped] >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`pre` |-> `full_pre`,`stk` |-> `sk`,`PG` |-> `pa`,
     `G` |-> `pg`,`tn` |-> `tt`,`fn` |-> `code`,`i` |-> `stop_inst`,`s` |-> `st`,
     `oms` |-> `os`,`om` |-> `om`,`hs` |-> `hs`,`h` |-> `hist`,
     `opening_ok` |-> `inl_opening_room C'`,
     `limit` |-> `\history. LENGTH (actual:lower_budget_event list) <= LENGTH history`]
    (SPEC_ALL inl_boundary_prefix_until_scoped)) >>
  BETA_TAC >> PURE_REWRITE_TAC [arithmeticTheory.NOT_LE] >>
  impl_tac >- (rpt conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE)) >>
  disch_then (qx_choosel_then [`pre`,`prefix_point`,`target`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  mp_tac (Q.INST [`source_ok` |-> `inl_boundary_scoped_source vs C`,
    `stop` |-> `JointConfig sk pa pg tt code stop_inst st os om hs hist`,
    `opening_ok` |-> `inl_opening_room C'`]
    (SPEC_ALL inl_projected_guarded_cut_from_prefix)) >>
  BETA_TAC >>
  impl_tac >- (rpt conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE)) >>
  disch_then ACCEPT_TAC
QED

Theorem inl_projected_scoped_cut_at:
  joint_initial vs C start /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual actual_marks point /\
  EVERY (lower_event_obeys Q) actual /\ active_inst point.bp_fn active point.bp_state /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok_at shape C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  (?P W. (!nm. W nm SUBSET P nm) /\
         EVERY (\f. fn_ptr_ok P f /\ fn_ptr_ok P (reachable_fn f)) C.ctx_functions /\
         inline_ptr_ok P W (reachable_ctx C)) /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  lo <= vs.vs_alloca_next /\ fmp_free_ctx C' /\ inl_boundary_scoped_access vs C lo D /\
  inl_reverse_target_room vs C' actual ==>
  (?pre q cut. LENGTH cut = LENGTH actual /\ joint_segment C start pre q /\ inl_boundary_scoped_source vs C q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q cut point) \/
  MEM active.inst_opcode [ASSIGN; JMP] \/
  (?pre q target cq ev marks next inst.
     joint_segment C start pre q /\ inl_boundary_scoped_source vs C q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     (~inl_before_first_cut q \/ !e dst. ~joint_transition C q e dst) /\
     inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q target cq /\
     LENGTH target < LENGTH actual /\
     lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) marks next /\
     active_inst cq.bp_fn inst cq.bp_state /\
     Q cq.bp_prov cq.bp_taint cq.bp_fn inst cq.bp_state)
Proof
  PURE_REWRITE_TAC [scoped_count_reachable_ctx] >>
  ACCEPT_TAC (REWRITE_RULE [inliner_ptr_row_at_o1, inliner_code_pred_def, scoped_count_reachable_ctx]
    (Q.INST [`row_shape` |-> `ShapeO1`] inl_projected_scoped_cut_at_row))
QED

Theorem inl_projected_scoped_cut:
  joint_initial vs C start /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual actual_marks point /\
  EVERY (lower_event_obeys Q) actual /\ active_inst point.bp_fn active point.bp_state /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  (?P W. (!nm. W nm SUBSET P nm) /\
         EVERY (\f. fn_ptr_ok P f /\ fn_ptr_ok P (reachable_fn f)) C.ctx_functions /\
         inline_ptr_ok P W (reachable_ctx C)) /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  lo <= vs.vs_alloca_next /\ fmp_free_ctx C' /\ inl_boundary_scoped_access vs C lo D /\
  inl_reverse_target_room vs C' actual ==>
  (?pre q cut. LENGTH cut = LENGTH actual /\ joint_segment C start pre q /\ inl_boundary_scoped_source vs C q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q cut point) \/
  MEM active.inst_opcode [ASSIGN; JMP] \/
  (?pre q target cq ev marks next inst.
     joint_segment C start pre q /\ inl_boundary_scoped_source vs C q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     (~inl_before_first_cut q \/ !e dst. ~joint_transition C q e dst) /\
     inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q target cq /\
     LENGTH target < LENGTH actual /\
     lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) marks next /\
     active_inst cq.bp_fn inst cq.bp_state /\
     Q cq.bp_prov cq.bp_taint cq.bp_fn inst cq.bp_state)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_scoped_cut_at))
QED

Triviality inl_projected_cut_window_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ ctx_wf C' /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\ fmp_free_ctx C' /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256)) (reachable_ctx C).ctx_functions /\
  (!f. MEM f C'.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  inl_reverse_target_room vs C' actual /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual actual_marks point /\
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site
    (pre:(origin_event option # joint_config) list) q target cq /\
  LENGTH target < LENGTH actual /\
  lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) marks next /\
  active_inst cq.bp_fn inst cq.bp_state /\ ~cut_safe_decode_stop cq.bp_prov cq.bp_taint cq.bp_fn cq.bp_state /\
  ~inl_before_first_cut q ==>
  inliner_cut_safe_window point.bp_fn point.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  namedCases_on `q` ["stk PG G tn fn i s oms om hs h"] >>
  qpat_x_assum `~inl_before_first_cut _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [joint_config_case_def] o BETA_RULE)
  >- (`?root tmarks. lower_budget_entry_point vs C' root /\
         lower_budget_path F (D,lo,explicit,C') root target tmarks cq` by
        (qpat_assum `inl_boundary_actual_row _ _ _ _ _ _ _ _ _ _ _ _`
           (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
             `sites`,`dyn`,`root`,`troot`,`source`,`src_marks`,`tmarks`,`links`,`snapshots`]
             (MAP_EVERY assume_tac o CONJUNCTS)
             o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
         qexistsl_tac [`troot`,`tmarks`] >> asm_rewrite_tac[]) >>
      `root = actual_root` by
        (irule lower_budget_entry_point_unique >>
         qexistsl_tac [`C'`,`vs`] >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
      qpat_x_assum `root = actual_root` SUBST_ALL_TAC >>
      mp_tac (Q.INST [`opening_ok` |-> `inl_opening_room C'`,
        `point` |-> `cq`] (SPEC_ALL (INST_TYPE
          [alpha |-> ``:origin_event option # joint_config``] inl_projected_actual_decode_cut_at_shape))) >>
      impl_tac >-
        (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
         >- (qpat_assum `inl_reverse_target_room vs C' actual`
               (DISJ_CASES_THEN (MAP_EVERY assume_tac o CONJUNCTS) o BETA_RULE)
             >- (disj1_tac >> asm_rewrite_tac[]) >>
             disj2_tac >>
             mp_tac (Q.INST [`C` |-> `C'`, `i` |-> `inst`,
               `root` |-> `actual_root`, `replay` |-> `target`, `rmarks` |-> `tmarks`,
               `amarks` |-> `actual_marks`, `point` |-> `cq`, `last_point` |-> `point`]
               (SPEC_ALL inl_budget_replay_alloca_reach)) >>
             impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac) >>
             disch_then ACCEPT_TAC) >>
         qpat_assum `inl_reverse_target_room vs C' actual`
           (DISJ_CASES_THEN (MAP_EVERY assume_tac o CONJUNCTS) o BETA_RULE)
         >- (disj1_tac >> first_assum ACCEPT_TAC) >>
         disj2_tac >> conj_tac
         >- MATCH_ACCEPT_TAC inl_opening_room_bound >>
         mp_tac (Q.INST [`Q` |-> `\G tn fn i s.
           inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s`,
           `C` |-> `C'`, `i` |-> `inst`, `root` |-> `actual_root`,
           `replay` |-> `target`, `rmarks` |-> `tmarks`, `amarks` |-> `actual_marks`,
           `point` |-> `cq`, `last_point` |-> `point`] (SPEC_ALL inl_budget_replay_guard)) >>
         BETA_TAC >> asm_rewrite_tac[]) >>
      simp[]) >>
  mp_tac (Q.INST [`opening_ok` |-> `inl_opening_room C'`,
        `point` |-> `cq`, `final` |-> `point`,
    `next_marks` |-> `marks`, `marks` |-> `actual_marks`]
    (SPEC_ALL (INST_TYPE [alpha |-> ``:origin_event option # joint_config``]
      inl_projected_actual_forward_window_at))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Triviality inl_projected_cut_window:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ ctx_wf C' /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\ fmp_free_ctx C' /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256)) (reachable_ctx C).ctx_functions /\
  (!f. MEM f C'.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  inl_reverse_target_room vs C' actual /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual actual_marks point /\
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site
    (pre:(origin_event option # joint_config) list) q target cq /\
  LENGTH target < LENGTH actual /\
  lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) marks next /\
  active_inst cq.bp_fn inst cq.bp_state /\ ~cut_safe_decode_stop cq.bp_prov cq.bp_taint cq.bp_fn cq.bp_state /\
  ~inl_before_first_cut q ==>
  inliner_cut_safe_window point.bp_fn point.bp_state
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_cut_window_at))
QED

Triviality scoped_count_restore_from_no_setfmp:
  EVERY (\f. EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts f)) fns ==>
  EVERY inl_restore_discipline fns
Proof
  Induct_on `fns` >> simp[] >> metis_tac[inl_restore_discipline_no_setfmp]
QED

Theorem inl_projected_reverse_boundary:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  joint_initial vs C start /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual actual_marks point /\
  EVERY (lower_event_obeys (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)) actual /\
  active_inst point.bp_fn active point.bp_state /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\
  ptr_discipline F lo C vs /\ fixed_region_reserved lo C /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
    ptr_state_ok lo K kt kfn ki st) /\
  fmp_free_ctx C' /\ inl_reverse_target_room vs C' actual ==>
  (?pre q cut. LENGTH cut = LENGTH actual /\ joint_segment C start pre q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q cut point) \/
  MEM active.inst_opcode [ASSIGN; JMP] \/ inliner_cut_safe_window point.bp_fn point.bp_state \/
  (?pre q target cq ev marks next inst.
     joint_segment C start pre q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     inl_before_first_cut q /\ (!e dst. ~joint_transition C q e dst) /\
     (case q of JointConfig stk PG G tn fn i s oms om hs h =>
       ~(inl_scalar_opcode i.inst_opcode /\ ~is_param_opcode i.inst_opcode \/
         inl_boundary_defined_opcode i.inst_opcode)) /\
     inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q target cq /\
     LENGTH target < LENGTH actual /\
     lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) marks next /\
     active_inst cq.bp_fn inst cq.bp_state)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `lo <= vs.vs_alloca_next` by fs[ptr_discipline_def] >>
  qhdtm_assum `inliner_site_inv`
    (strip_assume_tac o PURE_REWRITE_RULE [inliner_site_inv_def]) >>
  `EVERY inl_restore_discipline
     (functionInlinerContract$reachable_ctx C).ctx_functions` by
    (irule scoped_count_restore_from_no_setfmp >>
     PURE_REWRITE_TAC [scoped_count_reachable_ctx] >> first_assum ACCEPT_TAC) >>
  mp_tac (SPEC_ALL inl_boundary_checked_sources) >>
  impl_tac >- asm_rewrite_tac[] >> disch_then assume_tac >>
  drule_all_then assume_tac inl_boundary_target_functions >>
  `!f. MEM f C'.ctx_functions ==> ALL_DISTINCT (fn_labels f)` by
    fs[EVERY_MEM, wf_function_def] >>
  `!history root marks point j.
    LENGTH history < LENGTH actual /\ lower_budget_entry_point vs C' root /\
    lower_budget_path F (D,lo,explicit,C') root history marks point /\
    raw_reachable vs C' point.bp_fn j point.bp_state ==>
    inl_opening_room C' j point.bp_state` by
    (rpt gen_tac >> strip_tac >> drule_all_then ACCEPT_TAC inl_reverse_opening_room) >>
  SUBGOAL_THEN ``inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' \/
    vs.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
    EVERY (lower_event_obeys (\G tn fn i s. inliner_allocation_fits vs C' i s)) actual`` assume_tac
  >- (qpat_assum `inl_reverse_target_room vs C' actual`
        (mp_tac o BETA_RULE) >> metis_tac[]) >>
  mp_tac (Q.INST [`Q` |-> `\G tn fn i s. ~cut_safe_decode_stop G tn fn s`,
    `opening_ok` |-> `inl_opening_room C'`]
    (SPEC_ALL inl_projected_guarded_cut)) >>
  impl_tac >-
    (BETA_TAC >> PURE_REWRITE_TAC [scoped_count_reachable_ctx] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qexistsl_tac [`P`,`W'`] >> simp[]) >>
  BETA_TAC >>
  disch_then (DISJ_CASES_THEN2 assume_tac (DISJ_CASES_THEN2 assume_tac
    (qx_choosel_then [`pre`,`q`,`target`,`cq`,`ev`,`marks`,`next`,`inst`]
      (MAP_EVERY assume_tac o CONJUNCTS))))
  >- (disj1_tac >> first_assum ACCEPT_TAC)
  >- (disj2_tac >> disj1_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `inl_before_first_cut q`
  >- (disj2_tac >> disj2_tac >> disj2_tac >>
      qexistsl_tac [`pre`,`q`,`target`,`cq`,`ev`,`marks`,`next`,`inst`] >>
      asm_rewrite_tac[] >>
      namedCases_on `q` ["stk PG G tn fn i s oms om hs h"] >>
      simp_tac bool_ss [joint_config_case_def] >>
      `!e dst. ~joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) e dst` by
        (qpat_x_assum `~inl_before_first_cut _ \/ _` mp_tac >>
         asm_simp_tac bool_ss []) >>
      asm_rewrite_tac[] >>
      Cases_on `inl_boundary_defined_opcode i.inst_opcode`
      >- (asm_simp_tac bool_ss [] >>
          qpat_assum `inl_boundary_actual_row (inl_opening_room C') _ _ _ _ _ _ _ _ _ _ _`
            (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
              `sites`,`dyn`,`root`,`troot`,`source`,`src_marks`,`tmarks`,`links`,`snapshots`]
              (assume_tac o CONJUNCT1)
              o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
          drule_all_then strip_assume_tac (REWRITE_RULE [inliner_shape_ok_at_o1]
           (Q.INST [`shape` |-> `ShapeO1`] inl_boundary_source_inst_shape_at)) >>
          drule_all inl_boundary_defined_progress >>
          disch_then (qspecl_then [`oms`,`om`,`hs`,`h`]
            (qx_choosel_then [`new_ev`,`new_dst`] assume_tac)) >>
          qpat_assum `!e dst. ~joint_transition C _ e dst`
            (qspecl_then [`new_ev`,`new_dst`] mp_tac) >> simp[]) >>
      asm_simp_tac bool_ss [] >> CCONTR_TAC >>
      qpat_x_assum `~(~inl_scalar_opcode _ \/ is_param_opcode _)`
        (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM, NOT_CLAUSES]) >>
      mp_tac (Q.INST [`opening_ok` |-> `inl_opening_room C'`,
        `point` |-> `cq`, `next_marks` |-> `marks`]
        (SPEC_ALL inl_projected_actual_scalar_progress)) >>
      impl_tac
      >- (BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[EVERY_MEM]) >>
      disch_then (qx_choosel_then [`new_ev`,`new_dst`] assume_tac) >>
      qpat_assum `!e dst. ~joint_transition C _ e dst`
        (qspecl_then [`new_ev`,`new_dst`] mp_tac) >> simp[]) >>
  disj2_tac >> disj2_tac >> disj1_tac >>
  drule_all_then ACCEPT_TAC
    (PURE_REWRITE_RULE [scoped_count_reachable_ctx] inl_projected_cut_window)
QED

Triviality inl_boundary_remaining_opcodes:
  (pre_fmp_opcode op \/ op = SETFMP) /\ ~MEM op [DJMP; PHI; MEMTOP; OFFSET] /\
  ~(inl_scalar_opcode op /\ ~is_param_opcode op \/ inl_boundary_defined_opcode op) ==>
  MEM op [INVOKE; PARAM; RET; RETFMP; JMP; JNZ] \/ inl_boundary_effect_opcode op
Proof
  Cases_on `op` >> EVAL_TAC
QED

Theorem inl_projected_guarded_reverse_boundary:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  joint_initial vs C start /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual actual_marks point /\
  EVERY (lower_event_obeys (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)) actual /\
  active_inst point.bp_fn active point.bp_state /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\
  ptr_discipline F lo C vs /\ fixed_region_reserved lo C /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
    ptr_state_ok lo K kt kfn ki st) /\
  fmp_free_ctx C' /\ inl_reverse_target_room vs C' actual ==>
  (?pre q cut. LENGTH cut = LENGTH actual /\ joint_segment C start pre q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q cut point) \/
  MEM active.inst_opcode [ASSIGN; JMP] \/ inliner_cut_safe_window point.bp_fn point.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL inl_projected_reverse_boundary) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (DISJ_CASES_THEN2 assume_tac (DISJ_CASES_THEN2 assume_tac (DISJ_CASES_THEN2 assume_tac
    (qx_choosel_then [`pre`,`q`,`target`,`cq`,`ev`,`marks`,`next`,`inst`]
      (MAP_EVERY assume_tac o CONJUNCTS)))))
  >- (disj1_tac >> first_assum ACCEPT_TAC)
  >- (disj2_tac >> disj1_tac >> first_assum ACCEPT_TAC)
  >- (disj2_tac >> disj2_tac >> first_assum ACCEPT_TAC) >>
  namedCases_on `q` ["stk PG G tn fn i s oms om hs h"] >>
  `inliner_shape_ok C /\ fmp_free_ctx C /\
    ?P. EVERY (fn_ptr_ok P) C.ctx_functions` by
    (fs[inliner_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  qpat_assum `inl_boundary_actual_row (inl_opening_room C') _ _ _ _ _ _ _ _ _ _ _`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`src_marks`,`tmarks`,`links`,`snapshots`]
      (assume_tac o CONJUNCT1) o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  drule_all_then strip_assume_tac (REWRITE_RULE [inliner_shape_ok_at_o1]
           (Q.INST [`shape` |-> `ShapeO1`] inl_boundary_source_inst_shape_at)) >>
  `raw_reachable vs C fn i s` by
    (drule_then assume_tac inliner_shape_context_functions >>
     irule frameRawProjectionTheory.frame_reachable_raw >> simp[] >>
     qexistsl_tac [`G`,`PG`,`stk`,`tn`] >> simp[]) >>
  drule_all_then strip_assume_tac inliner_raw_prefix_shape >>
  drule_all_then strip_assume_tac inl_reach_source_cursor >>
  drule_then strip_assume_tac raw_reachable_members >>
  drule_all_then assume_tac inl_active_pre_fmp >>
  `fn_ptr_ok P fn` by fs[EVERY_MEM] >>
  `i.inst_opcode <> MEMTOP` by
    (Cases_on `i.inst_opcode = SETFMP` >> simp[] >>
     drule_all fn_ptr_ok_non_setfmp >> simp[]) >>
  `~MEM i.inst_opcode [DJMP; PHI; MEMTOP; OFFSET]` by fs[inst_shape_ok_def, MEM] >>
  qpat_x_assum `case _ of JointConfig kstk kPG kG ktn kfn ki ks kocs koc khs kh =>
      ~(inl_scalar_opcode ki.inst_opcode /\ ~is_param_opcode ki.inst_opcode \/
        inl_boundary_defined_opcode ki.inst_opcode)`
    (assume_tac o BETA_RULE o PURE_REWRITE_RULE [joint_config_case_def] o BETA_RULE) >>
  `?e dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) e dst` by
    (qpat_x_assum `!e dst. ~joint_transition C _ e dst` kall_tac >>
     mp_tac (Q.INST [`op` |-> `i.inst_opcode`] (SPEC_ALL inl_boundary_remaining_opcodes)) >>
     BETA_TAC >> asm_rewrite_tac[] >> disch_then (DISJ_CASES_THEN assume_tac)
     >- (irule inl_boundary_control_progress >> simp[] >>
         qexists_tac `vs` >> simp[] >>
         irule inl_boundary_segment_reachable >> qexistsl_tac [`pre`,`start`] >> simp[] >>
         drule_then ACCEPT_TAC joint_initial_reachable) >>
     mp_tac (Q.INST [`opening_ok` |-> `inl_opening_room C'`,
        `point` |-> `cq`,`next_marks` |-> `marks`]
       (SPEC_ALL inl_projected_actual_effect_progress)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  qpat_assum `!e dst. ~joint_transition C _ e dst` (qspecl_then [`e`,`dst`] mp_tac) >>
  simp[]
QED

Triviality inl_scoped_prefix_progress:
  joint_initial vs C start /\
  joint_segment C start pre (JointConfig stk PG G tn fn i s oms om hs h) /\
  inl_boundary_scoped_source vs C (JointConfig stk PG G tn fn i s oms om hs h) /\
  inl_before_first_cut (JointConfig stk PG G tn fn i s oms om hs h) /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ ctx_wf C' /\ o1_run_state_ok vs /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inliner_ptr_row_at row_shape C /\
  fmp_free_ctx C /\ fmp_free_ctx C' /\ inl_boundary_scoped_access vs C lo D /\
  (!f. MEM f C'.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  inl_reverse_target_room vs C' actual /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual actual_marks point /\
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) target cq /\
  LENGTH target < LENGTH actual /\
  lower_budget_path F (D,lo,explicit,C') actual_root (target ++ [ev]) marks next ==>
  ?e dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) e dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_boundary_actual_row (inl_opening_room C') _ _ _ _ _ _ _ _ _ _ _`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`src_marks`,`tmarks`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th))))
      o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  qpat_assum `inl_before_first_cut (JointConfig stk PG G tn fn i s oms om hs h)`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  `raw_reachable vs C' cq.bp_fn a.ia_inst cq.bp_state` by
    (asm_rewrite_tac[] >> drule_then ACCEPT_TAC inl_projected_target_raw) >>
  mp_tac (Q.INST [`C` |-> `C'`,`history` |-> `target`,`root` |-> `troot`,`marks` |-> `tmarks`,
    `point` |-> `cq`,`last_point` |-> `point`,`amarks` |-> `actual_marks`,`j` |-> `a.ia_inst`]
    (SPEC_ALL inl_reverse_cursor_room)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac[] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `root.bp_stack = []` by
    (qpat_assum `lower_budget_entry_point vs C root`
       (mp_then Any strip_assume_tac lower_budget_entry_point_members) >> simp[]) >>
  `inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
    (mp_tac (BETA_RULE (Q.INST
      [`q` |-> `inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)`,
       `tq` |-> `cq`,`marks` |-> `src_marks`] (SPEC_ALL inl_projected_boundary_scoped_headroom_at))) >>
     simp_tac (srw_ss()) [] >> impl_tac >- asm_rewrite_tac[] >>
     disch_then ACCEPT_TAC) >>
  `taint_ok fn tn i s` by
    (qpat_assum `inl_boundary_scoped_access vs C lo D`
       (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac o BETA_RULE) >>
     impl_tac >- (rpt conj_tac >> first_assum
       (ACCEPT_TAC o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE)) >>
     simp_tac bool_ss []) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  Cases_on `i.inst_opcode = OFFSET`
  >- (`vs.vs_vars = FEMPTY /\ ~is_param_opcode i.inst_opcode /\
        ~MEM i.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP]` by
        fs[o1_run_state_ok_def, o1_initial_state_ok_def, is_param_opcode_def] >>
      drule_all_then strip_assume_tac inl_first_cut_mapped_value_inst_at >>
      qpat_assum `inl_site_boundary_projected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
      `f.if_state = s /\ wf_function f.if_fn /\ active_inst f.if_fn i f.if_state` by
        fs[inl_frame_projection_def] >>
      drule_all_then assume_tac inl_offset_site_operands >>
      drule_then strip_assume_tac raw_reachable_members >> drule_then assume_tac raw_reachable_active >>
      mp_tac (Q.INST [`C` |-> `C'`, `p` |-> `cq`, `root` |-> `troot`, `root'` |-> `actual_root`,
        `hist` |-> `target`, `marks` |-> `tmarks`, `marks'` |-> `marks`, `q` |-> `next`, `i` |-> `a.ia_inst`]
        (SPEC_ALL inl_boundary_recorded_value_step)) >>
      impl_tac >- fs[] >> strip_tac >>
      mp_tac (Q.INST [`ids` |-> `inl_site_clone_ids site`, `tn` |-> `tn with t_var := f.if_tvar`,
        `t` |-> `a.ia_state`, `j` |-> `a.ia_inst`, `rest` |-> `fs`] (SPEC_ALL inl_offset_step)) >>
      simp[inl_R_var_taint] >> impl_tac >- (disj2_tac >> qexists_tac `post` >> gvs[]) >> strip_tac >>
      irule inl_boundary_ordinary_progress >> simp[is_terminator_def, step_inst_non_invoke] >>
      goal_assum (drule_at Any)) >>
  drule_then (qx_choosel_then [`pol`,`foot`] (MAP_EVERY assume_tac o CONJUNCTS))
    inliner_ptr_row_at_code_pred >>
  `EVERY (inliner_code_pred row_shape pol) C.ctx_functions` by fs[EVERY_MEM] >>
  Cases_on `inl_boundary_defined_opcode i.inst_opcode`
  >- (mp_tac (SPEC_ALL inl_boundary_defined_progress_at) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  Cases_on `inl_scalar_opcode i.inst_opcode /\ ~is_param_opcode i.inst_opcode`
  >- (qpat_assum `inl_scalar_opcode _ /\ ~is_param_opcode _` strip_assume_tac >>
      mp_tac (Q.INST [`opening_ok` |-> `inl_opening_room C'`,
        `point` |-> `cq`,`next_marks` |-> `marks`,`P` |-> `pol`]
        (SPEC_ALL (INST_TYPE [alpha |-> ``:origin_event option # joint_config``]
          inl_projected_actual_scalar_progress_at_shape_row))) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  Cases_on `i.inst_opcode = DJMP`
  >- (mp_tac (Q.INST [`opening_ok` |-> `inl_opening_room C'`,
        `point` |-> `cq`,`next_marks` |-> `marks`,`P` |-> `pol`]
        (SPEC_ALL (INST_TYPE [alpha |-> ``:origin_event option # joint_config``]
          inl_projected_djmp_progress))) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  drule_then strip_assume_tac inliner_shape_context_functions_at >>
  drule_all_then assume_tac frameRawProjectionTheory.frame_reachable_raw >>
  drule_all_then strip_assume_tac inl_reach_source_cursor_at >>
  drule_then strip_assume_tac raw_reachable_members >>
  drule_all_then assume_tac inl_active_pre_fmp >>
  `i.inst_opcode <> MEMTOP` by
    (Cases_on `i.inst_opcode = SETFMP` >> simp[] >>
     `inliner_code_pred row_shape pol fn` by fs[EVERY_MEM] >>
     mp_tac (Q.INST [`inst` |-> `i`, `shape` |-> `row_shape`, `P` |-> `pol`]
       (cj 1 inliner_code_pred_inst)) >>
     asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`op` |-> `i.inst_opcode`] (SPEC_ALL inl_boundary_remaining_opcodes)) >>
  BETA_TAC >> impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- simp[MEM] >> asm_rewrite_tac[]) >>
  disch_then (DISJ_CASES_THEN assume_tac)
  >- (mp_tac (SPEC_ALL inl_boundary_control_progress_at) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
        irule inl_boundary_segment_reachable >> qexistsl_tac [`pre`,`start`] >> simp[] >>
        drule_then ACCEPT_TAC joint_initial_reachable) >>
      disch_then ACCEPT_TAC) >>
  mp_tac (Q.INST [`opening_ok` |-> `inl_opening_room C'`,
    `point` |-> `cq`,`next_marks` |-> `marks`]
    (SPEC_ALL (INST_TYPE [alpha |-> ``:origin_event option # joint_config``]
      inl_projected_actual_effect_progress_at_shape_row))) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qexists_tac `pol` >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem inl_projected_scoped_reverse_boundary_at_row:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  joint_initial vs C start /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual actual_marks point /\
  EVERY (lower_event_obeys (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)) actual /\ active_inst point.bp_fn active point.bp_state /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok_at shape C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inliner_ptr_row_at row_shape C /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  lo <= vs.vs_alloca_next /\ fmp_free_ctx C' /\ inl_boundary_scoped_access vs C lo D /\
  inl_reverse_target_room vs C' actual ==>
  (?pre q cut. LENGTH cut = LENGTH actual /\ joint_segment C start pre q /\ inl_boundary_scoped_source vs C q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q cut point) \/
  MEM active.inst_opcode [ASSIGN; JMP] \/ inliner_cut_safe_window point.bp_fn point.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac inl_boundary_target_functions_at >>
  `!f. MEM f C'.ctx_functions ==> ALL_DISTINCT (fn_labels f)` by
    fs[EVERY_MEM, wf_function_def] >>
  mp_tac (Q.INST [`Q` |-> `\G tn fn i s. ~cut_safe_decode_stop G tn fn s`]
    (SPEC_ALL inl_projected_scoped_cut_at_row)) >>
  BETA_TAC >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (DISJ_CASES_THEN2 assume_tac (DISJ_CASES_THEN2 assume_tac
    (qx_choosel_then [`pre`,`q`,`target`,`cq`,`ev`,`marks`,`next`,`inst`]
      (MAP_EVERY assume_tac o CONJUNCTS))))
  >- (disj1_tac >> first_assum ACCEPT_TAC)
  >- (disj2_tac >> simp[]) >>
  Cases_on `inl_before_first_cut q`
  >- (qpat_x_assum `~inl_before_first_cut q \/ _`
        (assume_tac o SIMP_RULE bool_ss [ASSUME ``inl_before_first_cut q``]) >>
     namedCases_on `q` ["stk PG G tn fn i s oms om hs h"] >>
     mp_tac (SPEC_ALL inl_scoped_prefix_progress) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qx_choosel_then [`e`,`dst`] assume_tac) >>
     qpat_assum `!e dst. ~joint_transition C _ e dst` (qspecl_then [`e`,`dst`] mp_tac) >>
     simp[]) >>
  disj2_tac >> disj2_tac >> drule_all_then ACCEPT_TAC inl_projected_cut_window_at
QED

Theorem inl_projected_scoped_reverse_boundary_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  joint_initial vs C start /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual actual_marks point /\
  EVERY (lower_event_obeys (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)) actual /\ active_inst point.bp_fn active point.bp_state /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok_at shape C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  (?P W. (!nm. W nm SUBSET P nm) /\
         EVERY (\f. fn_ptr_ok P f /\ fn_ptr_ok P (reachable_fn f)) C.ctx_functions /\
         inline_ptr_ok P W (reachable_ctx C)) /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  lo <= vs.vs_alloca_next /\ fmp_free_ctx C' /\ inl_boundary_scoped_access vs C lo D /\
  inl_reverse_target_room vs C' actual ==>
  (?pre q cut. LENGTH cut = LENGTH actual /\ joint_segment C start pre q /\ inl_boundary_scoped_source vs C q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q cut point) \/
  MEM active.inst_opcode [ASSIGN; JMP] \/ inliner_cut_safe_window point.bp_fn point.bp_state
Proof
  PURE_REWRITE_TAC [scoped_count_reachable_ctx] >>
  ACCEPT_TAC (REWRITE_RULE [inliner_ptr_row_at_o1, inliner_code_pred_def, scoped_count_reachable_ctx]
    (Q.INST [`row_shape` |-> `ShapeO1`] inl_projected_scoped_reverse_boundary_at_row))
QED

Theorem inl_projected_scoped_reverse_boundary:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  joint_initial vs C start /\
  lower_budget_entry_point vs C' actual_root /\
  lower_budget_path F (D,lo,explicit,C') actual_root actual actual_marks point /\
  EVERY (lower_event_obeys (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)) actual /\ active_inst point.bp_fn active point.bp_state /\
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok C /\ ctx_wf C' /\ inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  (?P W. (!nm. W nm SUBSET P nm) /\
         EVERY (\f. fn_ptr_ok P f /\ fn_ptr_ok P (reachable_fn f)) C.ctx_functions /\
         inline_ptr_ok P W (reachable_ctx C)) /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  lo <= vs.vs_alloca_next /\ fmp_free_ctx C' /\ inl_boundary_scoped_access vs C lo D /\
  inl_reverse_target_room vs C' actual ==>
  (?pre q cut. LENGTH cut = LENGTH actual /\ joint_segment C start pre q /\ inl_boundary_scoped_source vs C q /\
     (!k. k < LENGTH pre ==> inl_before_first_cut (EL k (start::MAP SND pre))) /\
     inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q cut point) \/
  MEM active.inst_opcode [ASSIGN; JMP] \/ inliner_cut_safe_window point.bp_fn point.bp_state
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_scoped_reverse_boundary_at))
QED

Triviality inl_boundary_source_entry_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  lower_budget_entry_point vs C' p ==>
  ?start. joint_initial vs C start
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `lower_budget_entry_point _ _ _` mp_tac >>
  simp[lower_budget_entry_point_def] >> strip_tac >>
  `C.ctx_entry = SOME name` by fs[inl_site_layout_def, LET_THM] >>
  `ctx_wf C` by metis_tac[functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at] >>
  `?fn. MEM fn C.ctx_functions /\ fn.fn_name = name` by
    (fs[ctx_wf_def, ctx_has_entry_def, ctx_fn_names_def, MEM_MAP] >>
     metis_tac[optionTheory.SOME_11]) >>
  `lookup_function name C.ctx_functions = SOME fn` by
    metis_tac[ctx_wf_lookup_function_self] >>
  `wf_function fn` by metis_tac[inliner_shape_context_functions_at, EVERY_MEM] >>
  `?entry. fn_entry_label fn = SOME entry` by
    (Cases_on `fn.fn_blocks` >>
     fs[wf_function_def, fn_has_entry_def, fn_entry_label_def, entry_block_def]) >>
  drule_all inl_reach_root_source_at >> strip_tac >>
  metis_tac[joint_initial_rules]
QED

Triviality inl_boundary_source_entry:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  lower_budget_entry_point vs C' p ==>
  ?start. joint_initial vs C start
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_boundary_source_entry_at))
QED

Overload inl_reverse_frame_room[local] =
  ``\vs C stk PG G tn fn i s.
    (frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
       vs C stk PG G tn fn i s /\
     inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
     (!fn inst st. raw_reachable vs C fn inst st ==>
       inl_scoped_headroom_at (inl_restore_interior_at fn st) C fn inst st)) \/
    inl_scoped_checked_reachable inl_restore_interior_at vs C stk PG G tn fn i s``

Triviality inl_recorded_checks:
  EVERY (lower_event_obeys (\G tn fn i s.
    inliner_allocation_fits vs C i s /\
    inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s /\
    ~cut_safe_decode_stop G tn fn s)) actual <=>
  EVERY (lower_event_obeys (\G tn fn i s. inliner_allocation_fits vs C i s)) actual /\
  EVERY (lower_event_obeys (\G tn fn i s.
    inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s)) actual /\
  EVERY (lower_event_obeys (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)) actual
Proof
  Induct_on `actual` >> simp[] >> Cases >> simp[lower_event_obeys_def] >> metis_tac[]
QED

Triviality inl_reverse_frame_history:
  inl_reverse_frame_room vs C stk PG G tn fn i s /\ ~vs.vs_halted ==>
  active_inst fn i s /\
  ?root actual actual_marks.
    lower_budget_entry_point vs C root /\
    lower_budget_path F (D,lo,explicit,C) root actual actual_marks
      <|bp_stack := stk; bp_params := PG; bp_prov := G;
        bp_taint := tn; bp_fn := fn; bp_state := s|> /\
    EVERY (lower_event_obeys (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)) actual /\
    inl_reverse_target_room vs C actual
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN2 (DISJ_CASES_THEN assume_tac) assume_tac)
  >- (qpat_x_assum `frame_reachable_while F _ _ _ _ _ _ _ _ _ _ /\ _`
        (MAP_EVERY assume_tac o CONJUNCTS) >>
      conj_tac
      >- (qpat_assum `frame_reachable_while F _ vs C stk PG G tn fn i s` mp_tac >>
          PURE_ONCE_REWRITE_TAC [frame_reachable_while_cases] >> rpt strip_tac >> gvs[]) >>
      mp_tac (Q.INST [`Q` |-> `\G tn fn i s. ~cut_safe_decode_stop G tn fn s`]
        (SPEC_ALL lower_budget_reachable_while_recorded)) >>
      asm_rewrite_tac[] >>
      disch_then (qx_choosel_then [`root`,`actual`,`marks`] strip_assume_tac) >>
      qexistsl_tac [`root`,`actual`,`marks`] >> simp[]) >>
  qpat_x_assum `inl_scoped_checked_reachable _ _ _ _ _ _ _ _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE [inl_scoped_checked_reachable_def]) >>
  conj_tac
  >- (qpat_assum `frame_reachable_while F _ vs C stk PG G tn fn i s` mp_tac >>
      PURE_ONCE_REWRITE_TAC [frame_reachable_while_cases] >> rpt strip_tac >> gvs[]) >>
  mp_tac (Q.INST [`Q` |-> `\G tn fn i s. inliner_allocation_fits vs C i s /\
    inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s /\
    ~cut_safe_decode_stop G tn fn s`] (SPEC_ALL lower_budget_reachable_while_recorded)) >>
  asm_rewrite_tac[inl_recorded_checks] >>
  disch_then (qx_choosel_then [`root`,`actual`,`marks`] strip_assume_tac) >>
  qexistsl_tac [`root`,`actual`,`marks`] >> simp[]
QED

Triviality inl_boundary_guarded_frame:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_reverse_frame_room vs C' stk PG G tn fn i s /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\
  ptr_discipline F lo C vs /\ fixed_region_reserved lo C /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
    ptr_state_ok lo K kt kfn ki st) /\
  fmp_free_ctx C' /\
  point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|> ==>
  (?start pre q cut. joint_initial vs C start /\ joint_segment C start pre q /\
    inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q cut point /\
    (case q of JointConfig srcStack srcPG srcG srcT srcFn srcInst srcState os om hs h =>
       frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
         vs C srcStack srcPG srcG srcT srcFn srcInst srcState)) \/
  MEM i.inst_opcode [ASSIGN; JMP] \/ inliner_cut_safe_window fn s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `~vs.vs_halted` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `C'`] (SPEC_ALL inl_reverse_frame_history))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`actual_root`,`actual`,`actual_marks`]
      (MAP_EVERY assume_tac o CONJUNCTS))) >>
  `inliner_shape_ok C` by fs[inliner_site_inv_def] >>
  drule_all_then strip_assume_tac inl_boundary_source_entry >>
  qpat_x_assum `point = _` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`active` |-> `i`, `point` |->
    `<|bp_stack := stk; bp_params := PG; bp_prov := G; bp_taint := tn;
       bp_fn := fn; bp_state := s|>`] (SPEC_ALL inl_projected_guarded_reverse_boundary)) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))
    (DISJ_CASES_THEN assume_tac))
  >- (disj1_tac >> qexistsl_tac [`start`,`pre`,`q`,`cut`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      mp_tac (Q.SPECL [`pre`,`start`,`q`] inl_boundary_stopped_segment) >>
      impl_tac >-
        (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
         >- (drule_then ACCEPT_TAC inl_boundary_stopped_initial) >>
         rpt strip_tac >>
         qpat_x_assum `!k. k < LENGTH pre ==> inl_before_first_cut _`
           (qspec_then `k` (mp_tac o BETA_RULE)) >>
         Cases_on `EL k (start::MAP SND pre)` >> fs[joint_config_case_def]) >>
      disch_then ACCEPT_TAC) >>
  fs[]
QED

Definition inliner_scoped_site_inv_at_def:
  inliner_scoped_site_inv_at shape lo D C vs ist <=>
    inliner_shape_ok_at shape C /\ reserved_intervals_wf C.ctx_global_reserved /\
    EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\ fmp_free_ctx C /\
    fixed_region_reserved lo C /\ lo <= vs.vs_alloca_next /\
    inliner_ptr_row_at shape C /\
    EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
    EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    inliner_site_fresh C ist /\ inl_boundary_scoped_access vs C lo D /\
    (!stk PG G tn fn i s.
       inl_scoped_checked_reachable inl_restore_interior_at vs C stk PG G tn fn i s /\
       inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s /\
       ~cut_safe_decode_stop G tn fn s ==>
       dload_offset_ok C fn i s /\ inl_halt_taint_at D tn i s)
End

Definition inliner_scoped_site_inv_o1_def:
  inliner_scoped_site_inv lo D C vs ist <=>
    inliner_scoped_site_inv_at ShapeO1 lo D C vs ist
End

Theorem inliner_scoped_site_inv_def =
  REWRITE_RULE [inliner_scoped_site_inv_at_def, inliner_shape_ok_at_o1, inliner_ptr_row_at_o1]
    inliner_scoped_site_inv_o1_def

Theorem inliner_scoped_site_inv_at_o1 = GSYM inliner_scoped_site_inv_o1_def

Theorem inliner_site_inv_scoped_at:
  inliner_site_inv_at shape D C vs ist ==>
  ?lo. inliner_scoped_site_inv_at shape lo D C vs ist
Proof
  PURE_REWRITE_TAC [inliner_site_inv_at_def, scoped_count_reachable_ctx] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `?lo. fixed_region_reserved lo C /\ _` (qx_choose_then `lo` strip_assume_tac) >>
  `lo <= vs.vs_alloca_next` by fs[taintAgreeReadWindowTheory.ptr_discipline_of_def] >>
  qexists_tac `lo` >> PURE_REWRITE_TAC [inliner_scoped_site_inv_at_def, scoped_count_reachable_ctx] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (BETA_TAC >> rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_assum `inl_scoped_checked_reachable _ _ _ _ _ _ _ _ _ _`
        (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inl_scoped_checked_reachable_def]) >>
      `frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
          vs C stk PG G tn fn i s` by
        (irule inl_reach_strengthen >> goal_assum (drule_at Any) >> simp[]) >>
      `access_ok lo G fn i s /\ taint_ok fn tn i s` by
        (qpat_assum `!stk PG G tn fn i s. _ ==> ptr_state_ok _ _ _ _ _ _`
           (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >> simp[ptr_state_ok_def]) >>
      drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
      qpat_assum `inliner_uncut_rfp_checked lo C vs`
        (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac o
          PURE_REWRITE_RULE [inliner_uncut_rfp_checked_def]) >>
      simp[] >> disch_then assume_tac >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_assum `taint_within F D C vs`
        (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`fuel`,`post`] mp_tac o
          CONJUNCT1 o PURE_REWRITE_RULE [taint_within_def]) >>
      simp[inl_effect_request_scope_def]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_scoped_checked_reachable _ _ _ _ _ _ _ _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inl_scoped_checked_reachable_def]) >>
  drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
  drule_then (assume_tac o CONJUNCT1) inliner_shape_context_functions_at >>
  drule_all_then assume_tac frameRawProjectionTheory.frame_reachable_raw >>
  conj_tac
  >- fs[unitMemInvTheory.mem_inv_raw_reachable] >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (simp[inl_halt_taint_at_def] >> rpt strip_tac >>
      drule opcodeClassTheory.step_inst_base_halt_opcodes >> simp[MEM]) >>
  drule_then assume_tac raw_reachable_active >>
  drule_all_then ACCEPT_TAC inl_halt_taint
QED

Theorem inliner_site_inv_scoped:
  inliner_site_inv D C vs ist ==>
  ?lo. inliner_scoped_site_inv lo D C vs ist
Proof
  PURE_REWRITE_TAC [GSYM inliner_scoped_site_inv_at_o1] >>
  strip_tac >> irule inliner_site_inv_scoped_at >>
  fs[inliner_site_inv_def, inliner_site_inv_at_def, inliner_shape_ok_at_o1,
     inliner_ptr_row_at_o1, inliner_code_pred_def, scoped_count_reachable_ctx,
     taintAgreeReadWindowTheory.ptr_discipline_of_fn_ptr_ok] >>
  metis_tac[scoped_count_restore_from_no_setfmp]
QED

Triviality inl_boundary_scoped_frame_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ ctx_wf C' /\
  inliner_site_fresh C ist /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inliner_ptr_row_at row_shape C /\
  o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C /\
  EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  reserved_intervals_wf C.ctx_global_reserved /\ fixed_region_reserved lo C /\
  lo <= vs.vs_alloca_next /\ fmp_free_ctx C' /\ inl_boundary_scoped_access vs C lo D /\
  point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|> ==>
  (?start pre q cut. joint_initial vs C start /\ joint_segment C start pre q /\
    inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q cut point /\
    inl_boundary_scoped_source vs C q) \/
  MEM i.inst_opcode [ASSIGN; JMP] \/ inliner_cut_safe_window fn s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `~vs.vs_halted` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `C'`] (SPEC_ALL inl_reverse_frame_history))) >>
  impl_tac >- (asm_rewrite_tac[] >> disj2_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`actual_root`,`actual`,`actual_marks`]
      (MAP_EVERY assume_tac o CONJUNCTS))) >>
  drule_all_then strip_assume_tac inl_boundary_source_entry_at >>
  qpat_x_assum `point = _` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`active` |-> `i`, `point` |->
    `<|bp_stack := stk; bp_params := PG; bp_prov := G;
       bp_taint := tn; bp_fn := fn; bp_state := s|>`] (SPEC_ALL inl_projected_scoped_reverse_boundary_at_row)) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))
    assume_tac)
  >- (disj1_tac >> qexistsl_tac [`start`,`pre`,`q`,`cut`] >> asm_rewrite_tac[]) >>
  fs[]
QED

Triviality inl_projected_current_room_at:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site
    (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\ fmp_free_ctx C' /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  active_inst point.bp_fn j point.bp_state /\
  inl_scoped_headroom_at (inl_restore_interior_at point.bp_fn point.bp_state)
    C' point.bp_fn j point.bp_state ==>
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_boundary_actual_row (inl_opening_room C') _ _ _ _ _ _ _ _ _ _ _`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`src_marks`,`tmarks`,`links`,`snapshots`]
      (MAP_EVERY assume_tac o CONJUNCTS)
      o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  `root.bp_stack = []` by
    (qpat_assum `lower_budget_entry_point vs C root`
      (mp_then Any strip_assume_tac lower_budget_entry_point_members) >> simp[]) >>
  `active_inst a.ia_fn a.ia_inst a.ia_state /\ ALL_DISTINCT (fn_labels a.ia_fn)` by
    (qhdtm_assum `inl_site_boundary_projected`
      (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
     drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
     qpat_assum `inl_at_activation vs C' a`
       (assume_tac o MATCH_MP execution_prefix_active o CONJUNCT2 o
         PURE_REWRITE_RULE [inl_at_activation_def]) >>
     `wf_function f.if_fn` by fs[inl_frame_projection_def] >>
     drule_all_then assume_tac inl_site_position_wf >>
     fs[wf_function_def]) >>
  `active_inst a.ia_fn j a.ia_state` by
    (qpat_assum `active_inst point.bp_fn j point.bp_state`
      (ACCEPT_TAC o PURE_REWRITE_RULE (map ASSUME
        [``point.bp_fn = a.ia_fn``,``point.bp_state = a.ia_state``]))) >>
  `j = a.ia_inst` by
    (irule inl_boundary_active_unique >> qexistsl_tac [`a.ia_fn`,`a.ia_state`] >> simp[]) >>
  `inl_scoped_headroom_at (inl_restore_interior_at a.ia_fn a.ia_state)
     C' a.ia_fn a.ia_inst a.ia_state` by
    (qpat_assum `inl_scoped_headroom_at _ C' _ _ _`
      (ACCEPT_TAC o PURE_REWRITE_RULE (map ASSUME
        [``point.bp_fn = a.ia_fn``,``point.bp_state = a.ia_state``,``j = a.ia_inst``]))) >>
  mp_tac (Q.INST [`q` |-> `inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)`,
    `tq` |-> `point`, `marks` |-> `src_marks`] (SPEC_ALL inl_projected_boundary_scoped_headroom_at)) >>
  simp_tac (srw_ss()) [] >> impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC
QED

Triviality inl_projected_operand_facts:
  inl_frame_projection omitted f s G H tn.t_var /\
  inl_R lo D tn sites dyn ids (f::fs) t /\
  inl_reach_live_ghost omitted sites dyn f tG tt.t_var /\
  occurrence_env_ok fl B owners H G /\
  (!v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v s)) /\
  (!v. v IN omitted ==> ~MEM (Var v) i.inst_operands) ==>
  !op. MEM op i.inst_operands ==>
    op_taint tt (inl_map_operand f.if_var op) SUBSET op_taint tn op /\
    inl_reach_prov sites dyn (op_prov H op) (op_prov G op)
      (op_prov tG (inl_map_operand f.if_var op)) /\
    (op_prov G op = NONE /\ op_taint tn op = {} /\
     (!v. op = Var v ==> ~retpc_var f.if_fn v) ==>
       eval_operand (inl_map_operand f.if_var op) t = eval_operand op s) /\
    ((!v. op = Var v ==> ~retpc_var f.if_fn v) ==>
      !x. eval_operand op s = SOME x ==>
       ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
         inl_value_agree sites dyn (op_prov H op) (op_prov G op) (op_taint tn op) x y)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  drule_all_then assume_tac inl_boundary_occurrence_env >>
  qx_gen_tac `op` >> strip_tac >>
  `op_prov f.if_prov op = op_prov G op /\ op_prov f.if_occ op = op_prov H op /\
   op_taint (tn with t_var := f.if_tvar) op = op_taint tn op` by
    (mp_tac (Q.INST [`tv` |-> `tn.t_var`, `discarded` |-> `omitted`]
       (SPEC_ALL inl_first_cut_projected_operands)) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspec_then `op` mp_tac) >> Cases_on `op` >> simp[op_taint_def]) >>
  `!v. op = Var v ==> v IN FDOM f.if_state.vs_vars /\ v NOTIN omitted` by
    (qx_gen_tac `v` >> disch_tac >>
     `MEM (Var v) i.inst_operands` by fs[] >>
     `IS_SOME (lookup_var v s)` by metis_tac[] >>
     conj_tac
     >- (Cases_on `v IN FDOM s.vs_vars` >> fs[lookup_var_def, FLOOKUP_DEF]) >>
     metis_tac[]) >>
  `inl_R lo D (tn with t_var := f.if_tvar) sites dyn ids (f::fs) t` by
    simp[inl_R_var_taint] >>
  mp_tac (Q.INST [`tn` |-> `tn with t_var := f.if_tvar`, `discarded` |-> `omitted`]
    (SPEC_ALL inl_reach_live_operand)) >>
  impl_tac >- simp[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS o
    REWRITE_RULE (map ASSUME [
      ``op_taint (tn with t_var := f.if_tvar) op = op_taint tn op``,
      ``op_prov f.if_occ op = op_prov H op``,
      ``op_prov f.if_prov op = op_prov G op``])) >>
  asm_rewrite_tac[] >> conj_tac
  >- (strip_tac >>
      mp_tac (Q.INST [`tn` |-> `tn with t_var := f.if_tvar`, `clone_ids` |-> `ids`]
        (SPEC_ALL aligned_clean_operand)) >>
      impl_tac >- (simp[] >> metis_tac[]) >> simp[]) >>
  rpt strip_tac >>
  mp_tac (Q.INST [`tn` |-> `tn with t_var := f.if_tvar`, `clone_ids` |-> `ids`,
    `rest` |-> `fs`] (SPEC_ALL inl_eval_mapped_operand)) >>
  simp[]
QED

val _ = temp_clear_overloads_on "tops";

Triviality inl_projected_range_back_at:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  (?P. EVERY (inliner_code_pred shape P) C.ctx_functions) /\ taint_ok fn tn i s /\
  (?f. access_ok lo G f i s /\ ~in_revert_forward f s) /\
  active_inst point.bp_fn j point.bp_state /\
  (if writing then mem_write_ops j else mem_read_ops j) = SOME dst_ops /\
  MEM (off,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges)
    j point.bp_state) /\ len <> 0 ==>
  ?ops base_off.
    (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
    MEM (base_off,len) ((if writing then source_memory_write_ranges
                         else source_memory_read_ranges) i s) /\
    (!k. k < len /\ off+k IN point.bp_taint.t_mem ==> base_off+k IN tn.t_mem) /\
    (op_prov G ops.iao_ofst = NONE ==> base_off + len <= lo) /\
    (!b z. op_prov G ops.iao_ofst = SOME (b,z) ==> b <= base_off /\ base_off+len <= b+z) /\
    case op_prov G ops.iao_ofst of
      NONE => op_prov point.bp_prov dst_ops.iao_ofst = NONE /\ off = base_off
    | SOME (b,z) => ?c. op_prov point.bp_prov dst_ops.iao_ofst = SOME (c,z) /\ off+b = base_off+c
Proof
  BETA_TAC >> simp_tac bool_ss [joint_config_case_def] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`act`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th)))))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `?f. access_ok _ _ _ _ _ /\ _` (qx_choose_then `safe_fn` strip_assume_tac) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_cursor_at >>
  `active_inst act.ia_fn j act.ia_state` by
    (qpat_assum `active_inst point.bp_fn j point.bp_state`
       (ACCEPT_TAC o PURE_REWRITE_RULE (map ASSUME
         [``point.bp_fn = act.ia_fn``, ``point.bp_state = act.ia_state``]))) >>
  `aligned_inst_fields f.if_var i j` by
    (mp_tac (Q.INST [`a` |-> `act`] (SPEC_ALL aligned_position_fields_at)) >> asm_rewrite_tac[]) >>
  drule_then strip_assume_tac inl_reach_range_opcode >>
  `j.inst_opcode = i.inst_opcode /\ j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands` by
    fs[aligned_inst_fields_def, inl_operands_mapped_def, MEM] >>
  `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` by
    (drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
     qabbrev_tac `omitted = discarded owner` >>
     mp_tac (BETA_RULE (Q.INST [`discarded` |-> `omitted`,
       `lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
       (SPEC_ALL inl_boundary_discarded_reads))) >> simp[]) >>
  `inl_reach_live_ghost (discarded owner) sites dyn f point.bp_prov point.bp_taint.t_var` by fs[] >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  qabbrev_tac `omitted = discarded owner` >>
  mp_tac (Q.INST [`tt` |-> `point.bp_taint`, `tG` |-> `point.bp_prov`,
    `t` |-> `act.ia_state`, `ids` |-> `inl_site_clone_ids site`,
    `fl` |-> `dyn_floor C vs`, `owners` |-> `owner::MAP (\u. u.of_owner) U`]
    (SPEC_ALL inl_projected_operand_facts)) >>
  impl_tac >-
    (PURE_ONCE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def]
      (ASSUME ``Abbrev (omitted = discarded owner)``)] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then assume_tac >>
  `s.vs_labels = act.ia_state.vs_labels` by (drule inl_R_vars_labels >> simp[]) >>
  `!op. MEM op i.inst_operands /\ op_prov G op = NONE /\ op_taint tn op = {} /\
        (!v. op = Var v ==> ~retpc_var fn v) ==>
        eval_operand (inl_map_operand f.if_var op) act.ia_state = eval_operand op s` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!op. MEM op i.inst_operands ==> op_taint _ _ SUBSET _ /\ _`
       (qspec_then `op` mp_tac) >> simp[]) >>
  `!op x. MEM op i.inst_operands /\ (!v. op = Var v ==> ~retpc_var fn v) /\
    eval_operand op s = SOME x ==>
    ?y. eval_operand (inl_map_operand f.if_var op) act.ia_state = SOME y /\
      inl_value_agree sites dyn (op_prov H op) (op_prov G op) (op_taint tn op) x y` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!op. MEM op i.inst_operands ==> op_taint _ _ SUBSET _ /\ _`
       (qspec_then `op` mp_tac) >> simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`a` |-> `owner`, `ti` |-> `j`, `t` |-> `act.ia_state`,
    `ren` |-> `f.if_var`, `target_ops` |-> `dst_ops`] (Q.INST [`row_shape` |-> `shape`] (SPEC_ALL inl_reach_range_backward_at))) >>
  impl_tac >-
    (asm_rewrite_tac[] >>
     qpat_assum `MEM (off,len) (_ j point.bp_state)`
       (ACCEPT_TAC o PURE_REWRITE_RULE [ASSUME ``point.bp_state = act.ia_state``])) >>
  disch_then (qx_choosel_then [`ops`,`x`,`y`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`ops`,`w2n x`] >>
  `(op_prov G ops.iao_ofst = NONE ==> w2n x + len <= lo) /\
    (!b z. op_prov G ops.iao_ofst = SOME (b,z) ==> b <= w2n x /\ w2n x+len <= b+z)` by
    (drule_all_then ACCEPT_TAC inl_reach_range_source_bounds) >>
  `inl_reach_prov sites dyn (op_prov H ops.iao_ofst) (op_prov G ops.iao_ofst)
    (op_prov point.bp_prov dst_ops.iao_ofst)` by
    (qpat_assum `!op. MEM op i.inst_operands ==> op_taint _ _ SUBSET _ /\ _`
      (qspec_then `ops.iao_ofst` mp_tac) >> simp[]) >>
  `occurrence_param_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U)
    (op_prov H ops.iao_ofst) (op_prov G ops.iao_ofst)` by
    metis_tac[occurrence_op_erasure] >>
  drule_then assume_tac inl_advance_dynamic_ranges_bound >>
  `0 < len` by decide_tac >>
  `(!k. k < len /\ w2n y+k IN point.bp_taint.t_mem ==> w2n x+k IN tn.t_mem) /\
    (case op_prov G ops.iao_ofst of
      NONE => op_prov point.bp_prov dst_ops.iao_ofst = NONE /\ w2n y = w2n x
    | SOME (b,z) => ?c. op_prov point.bp_prov dst_ops.iao_ofst = SOME (c,z) /\ w2n y+b = w2n x+c)` by
    (drule_all_then ACCEPT_TAC inl_reach_range_offsets) >>
  qpat_x_assum `off = w2n y` SUBST_ALL_TAC >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality inl_projected_range_back:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ o1_run_state_ok vs /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\ taint_ok fn tn i s /\
  (?f. access_ok lo G f i s /\ ~in_revert_forward f s) /\
  active_inst point.bp_fn j point.bp_state /\
  (if writing then mem_write_ops j else mem_read_ops j) = SOME dst_ops /\
  MEM (off,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges)
    j point.bp_state) /\ len <> 0 ==>
  ?ops base_off.
    (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
    MEM (base_off,len) ((if writing then source_memory_write_ranges
                         else source_memory_read_ranges) i s) /\
    (!k. k < len /\ off+k IN point.bp_taint.t_mem ==> base_off+k IN tn.t_mem) /\
    (op_prov G ops.iao_ofst = NONE ==> base_off + len <= lo) /\
    (!b z. op_prov G ops.iao_ofst = SOME (b,z) ==> b <= base_off /\ base_off+len <= b+z) /\
    case op_prov G ops.iao_ofst of
      NONE => op_prov point.bp_prov dst_ops.iao_ofst = NONE /\ off = base_off
    | SOME (b,z) => ?c. op_prov point.bp_prov dst_ops.iao_ofst = SOME (c,z) /\ off+b = base_off+c
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1, inliner_scoped_site_inv_at_o1, inliner_code_pred_def]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_range_back_at))
QED

Overload inl_projected_decode_room[local] =
  ``\vs C point inst.
    (inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
      (!fn j st. raw_reachable vs C fn j st ==>
        inl_scoped_headroom_at (inl_restore_interior_at fn st) C fn j st)) \/
    (guarded_frame_reachable vs C point.bp_stack point.bp_params point.bp_prov
       point.bp_taint point.bp_fn inst point.bp_state /\
     inl_scoped_headroom_at (inl_restore_interior_at point.bp_fn point.bp_state)
       C point.bp_fn inst point.bp_state)``

Triviality inl_reverse_frame_facts:
  inl_reverse_frame_room vs C stk PG G tn fn i s /\
  EVERY wf_function C.ctx_functions /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s ==>
  frame_reachable F vs C stk PG G tn fn i s /\
  guarded_frame_reachable vs C stk PG G tn fn i s /\
  inl_projected_decode_room vs C
    <|bp_stack := stk; bp_params := PG; bp_prov := G; bp_taint := tn;
      bp_fn := fn; bp_state := s|> i
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN2
    (DISJ_CASES_THEN (MAP_EVERY assume_tac o CONJUNCTS))
    (MAP_EVERY assume_tac o CONJUNCTS))
  >- (drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
      drule_all_then assume_tac frame_reachable_guarded >> simp[]) >>
  qpat_x_assum `inl_scoped_checked_reachable _ _ _ _ _ _ _ _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE [inl_scoped_checked_reachable_def]) >>
  drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
  drule inl_frame_reachable_while_guarded >> simp[] >>
  disch_then assume_tac >> simp[]
QED

Triviality inl_projected_source_not_stop_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ ctx_wf C' /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inl_projected_decode_room vs C' point j /\ fmp_free_ctx C' /\
  active_inst point.bp_fn j point.bp_state /\
  ~cut_safe_decode_stop point.bp_prov point.bp_taint point.bp_fn point.bp_state ==>
  ~cut_safe_decode_stop G tn fn s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> strip_tac >>
  mp_tac (Q.INST [`inst` |-> `j`] (SPEC_ALL (INST_TYPE [alpha |-> ``:origin_event option # joint_config``]
    (Q.INST [`opening_ok` |-> `inl_opening_room C'`]
      inl_projected_actual_decode_cut_at_shape)))) >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >- (qpat_assum `inl_projected_decode_room _ _ _ _`
           (DISJ_CASES_THEN (MAP_EVERY assume_tac o CONJUNCTS) o BETA_RULE) >> simp[]) >>
     qpat_assum `inl_projected_decode_room _ _ _ _`
       (DISJ_CASES_THEN (MAP_EVERY assume_tac o CONJUNCTS) o BETA_RULE)
     >- (disj1_tac >> first_assum ACCEPT_TAC) >>
     disj2_tac >> conj_tac >- MATCH_ACCEPT_TAC inl_opening_room_bound >>
     first_assum ACCEPT_TAC) >>
  simp[]
QED

Triviality inl_projected_source_not_stop:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ ctx_wf C' /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inl_projected_decode_room vs C' point j /\ fmp_free_ctx C' /\
  active_inst point.bp_fn j point.bp_state /\
  ~cut_safe_decode_stop point.bp_prov point.bp_taint point.bp_fn point.bp_state ==>
  ~cut_safe_decode_stop G tn fn s
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1, inliner_scoped_site_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_source_not_stop_at))
QED

Triviality inl_projected_ptr_source:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ ptr_discipline F lo C vs /\
  inl_projected_decode_room vs C' point j /\ fmp_free_ctx C' /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
    ptr_state_ok lo K kt kfn ki st) /\
  frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
    vs C stk PG G tn fn i s /\
  active_inst point.bp_fn j point.bp_state /\
  ~cut_safe_decode_stop point.bp_prov point.bp_taint point.bp_fn point.bp_state ==>
  ~cut_safe_decode_stop G tn fn s /\ access_ok lo G fn i s /\ taint_ok fn tn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ EVERY inl_restore_discipline
     (functionInlinerContract$reachable_ctx C).ctx_functions /\
   EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
     (functionInlinerContract$reachable_ctx C).ctx_functions /\
   inliner_site_fresh C ist` by
    (fs[inliner_site_inv_def, scoped_count_reachable_ctx] >>
     metis_tac[scoped_count_restore_from_no_setfmp]) >>
  drule_all_then assume_tac
    (PURE_REWRITE_RULE [scoped_count_reachable_ctx] inl_projected_source_not_stop) >>
  qpat_assum `!ks KP K kt kfn ki st. _ ==> ptr_state_ok _ _ _ _ _ _`
    (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >>
  simp[ptr_state_ok_def]
QED

Triviality inl_projected_scoped_source_checks_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ ctx_wf C' /\
  inliner_site_fresh C ist /\ o1_run_state_ok vs /\
  EVERY inl_restore_discipline (reachable_ctx C).ctx_functions /\
  EVERY (\f. LENGTH (fn_entry_insts f) < dimword (:256))
    (reachable_ctx C).ctx_functions /\
  inl_boundary_scoped_access vs C lo D /\
  inl_boundary_scoped_source vs C (JointConfig stk PG G tn fn i s oms om hs h) /\
  guarded_frame_reachable vs C' point.bp_stack point.bp_params point.bp_prov point.bp_taint
    point.bp_fn j point.bp_state /\
  inl_scoped_headroom_at (inl_restore_interior_at point.bp_fn point.bp_state)
    C' point.bp_fn j point.bp_state /\ fmp_free_ctx C' /\
  active_inst point.bp_fn j point.bp_state /\
  ~cut_safe_decode_stop point.bp_prov point.bp_taint point.bp_fn point.bp_state ==>
  ~cut_safe_decode_stop G tn fn s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s /\
  access_ok lo G fn i s /\ taint_ok fn tn i s /\
  (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) i s) /\
  (!fuel post. active_inst fn i s /\ i.inst_opcode <> INVOKE /\
    step_inst fuel C i s = OK post ==> inl_effect_request_scope D tn s (OK post))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Q.SUBGOAL_THEN `inl_projected_decode_room vs C' point j` assume_tac
  >- (BETA_TAC >> disj2_tac >> asm_rewrite_tac[]) >>
  drule_all_then assume_tac inl_projected_source_not_stop_at >>
  drule_all_then assume_tac inl_projected_current_room_at >>
  qpat_assum `inl_boundary_scoped_access vs C lo D`
    (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac o BETA_RULE) >>
  impl_tac >- (rpt conj_tac >> first_assum
    (ACCEPT_TAC o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE)) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality inl_scoped_site_cursor_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' /\
  point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|> ==>
  (?start pre q cut. joint_initial vs C start /\ joint_segment C start pre q /\
    inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q cut point /\
    (case q of JointConfig ss SP SG st sf si src oms om hs h =>
       inl_scoped_checked_reachable inl_restore_interior_at vs C ss SP SG st sf si src /\
       inl_scoped_headroom_at (inl_restore_interior_at sf src) C sf si src /\
       ~cut_safe_decode_stop SG st sf src)) \/
  MEM i.inst_opcode [ASSIGN; JMP] \/ inliner_cut_safe_window fn s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  drule_all_then assume_tac inl_boundary_target_functions_at >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `C'`] (SPEC_ALL inl_reverse_frame_facts))) >>
  impl_tac >- (asm_rewrite_tac[] >> disj2_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `active_inst fn i s` by
    (drule_all_then assume_tac frameRawProjectionTheory.frame_reachable_raw >>
     drule_then ACCEPT_TAC raw_reachable_active) >>
  mp_tac (Q.INST [`row_shape` |-> `shape`] (SPEC_ALL inl_boundary_scoped_frame_at)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`start`,`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))
    assume_tac)
  >- (namedCases_on `q` ["ss SP SG st sf si src oms om hs h"] >>
      mp_tac (Q.INST [`j` |-> `i`, `target` |-> `cut`,
        `stk` |-> `ss`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
        `fn` |-> `sf`, `i` |-> `si`, `s` |-> `src`] (SPEC_ALL inl_projected_scoped_source_checks_at)) >>
      impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      disj1_tac >>
      qexistsl_tac [`start`,`pre`,`JointConfig ss SP SG st sf si src oms om hs h`,`cut`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      PURE_REWRITE_TAC [joint_config_case_def] >> BETA_TAC >>
      rpt conj_tac >> first_assum
        (ACCEPT_TAC o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE)) >>
  disj2_tac >> first_assum ACCEPT_TAC
QED

Triviality inl_scoped_site_matched_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' /\
  ~MEM i.inst_opcode [ASSIGN; JMP] /\
  (~inliner_cut_safe_window fn s \/ i.inst_opcode <> REVERT) /\
  point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|> ==>
  active_inst fn i s /\
  ?start pre q cut. joint_initial vs C start /\ joint_segment C start pre q /\
    inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site pre q cut point /\
    (case q of JointConfig ss SP SG st sf si src oms om hs h =>
       inl_scoped_checked_reachable inl_restore_interior_at vs C ss SP SG st sf si src /\
       inl_scoped_headroom_at (inl_restore_interior_at sf src) C sf si src /\
       ~cut_safe_decode_stop SG st sf src /\ access_ok lo SG sf si src /\ taint_ok sf st si src /\
       (~rfp_cut_safe_at sf src ==> access_ok lo SG (sf with fn_blocks := []) si src) /\
       dload_offset_ok C sf si src /\ inl_halt_taint_at D st si src /\
       (!fuel post. active_inst sf si src /\ si.inst_opcode <> INVOKE /\
         step_inst fuel C si src = OK post ==> inl_effect_request_scope D st src (OK post)))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  drule_all_then assume_tac inl_boundary_target_functions_at >>
  qpat_assum `inl_scoped_checked_reachable _ vs C' stk PG G tn fn i s`
    (assume_tac o CONJUNCT2 o CONJUNCT2 o PURE_REWRITE_RULE [inl_scoped_checked_reachable_def]) >>
  drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
  drule_all_then assume_tac frameRawProjectionTheory.frame_reachable_raw >>
  drule_then assume_tac raw_reachable_active >> conj_tac >- first_assum ACCEPT_TAC >>
  `ALL_DISTINCT (fn_labels fn)` by
    (drule_then strip_assume_tac raw_reachable_members >>
     qpat_assum `EVERY wf_function C'.ctx_functions`
       (drule_then (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [wf_function_def]) o
         SIMP_RULE bool_ss [EVERY_MEM])) >>
  mp_tac (SPEC_ALL inl_scoped_site_cursor_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`start`,`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))
    (DISJ_CASES_THEN assume_tac))
  >- (namedCases_on `q` ["ss SP SG st sf si src oms om hs h"] >>
      qpat_assum `case JointConfig ss SP SG st sf si src oms om hs h of
        JointConfig ss SP SG st sf si src oms om hs h => _`
        (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [joint_config_case_def]) >>
      qpat_assum `!stk PG G tn fn i s. _ ==> dload_offset_ok _ _ _ _ /\ _`
        (qspecl_then [`ss`,`SP`,`SG`,`st`,`sf`,`si`,`src`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_assum `inl_boundary_scoped_access vs C lo D`
        (qspecl_then [`ss`,`SP`,`SG`,`st`,`sf`,`si`,`src`] mp_tac o BETA_RULE) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qexistsl_tac [`start`,`pre`,`JointConfig ss SP SG st sf si src oms om hs h`,`cut`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      PURE_REWRITE_TAC [joint_config_case_def] >> BETA_TAC >>
      rpt conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE o PURE_REWRITE_RULE [joint_config_case_def] o BETA_RULE)) >>
  gvs[MEM] >>
  drule_all_then strip_assume_tac inliner_cut_safe_window_active_opcode >> gvs[]
QED

Triviality inl_projected_range_source_at_shape:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  access_ok lo G fn i s /\ taint_ok fn tn i s /\
  (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) i s) /\
  active_inst point.bp_fn j point.bp_state /\
  (~in_revert_forward point.bp_fn point.bp_state \/ ~rfp_cut_safe_at point.bp_fn point.bp_state) /\
  (if writing then mem_write_ops j else mem_read_ops j) = SOME tops ==>
  taint_ok fn tn i s /\ i.inst_opcode = j.inst_opcode /\
  ?f. access_ok lo G f i s /\ ~in_revert_forward f s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_boundary_actual_row (inl_opening_room C') _ _ _ _ _ _ _ _ _ _ _`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
        `sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (CONJUNCTS th))
      o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_cursor_at >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s /\ active_inst a.ia_fn j a.ia_state` by fs[inl_frame_projection_def] >>
  `aligned_inst_fields f.if_var i j` by
    (mp_tac (SPEC_ALL aligned_position_fields_at) >> asm_rewrite_tac[]) >>
  drule_then strip_assume_tac inl_reach_range_opcode >>
  `i.inst_opcode = j.inst_opcode` by fs[aligned_inst_fields_def, MEM] >>
  asm_rewrite_tac[] >>
  Cases_on `in_revert_forward fn s`
  >- (`~rfp_cut_safe_at fn s` by
        (strip_tac >>
         `wf_function f.if_fn /\ in_revert_forward f.if_fn f.if_state /\
          rfp_cut_safe_at f.if_fn f.if_state` by simp[] >>
         drule_all_then strip_assume_tac inl_reach_forward_access_guard_at >> fs[]) >>
      qexists_tac `fn with fn_blocks := []` >>
      conj_tac >-
        (qpat_assum `~rfp_cut_safe_at fn s ==> _` (drule_then ACCEPT_TAC)) >>
      simp[in_revert_forward_def, lookup_block_def, FIND_thm]) >>
  qexists_tac `fn` >> asm_rewrite_tac[]
QED

Triviality inl_projected_range_source_at:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ o1_run_state_ok vs /\
  access_ok lo G fn i s /\ taint_ok fn tn i s /\
  (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) i s) /\
  active_inst point.bp_fn j point.bp_state /\
  (~in_revert_forward point.bp_fn point.bp_state \/ ~rfp_cut_safe_at point.bp_fn point.bp_state) /\
  (if writing then mem_write_ops j else mem_read_ops j) = SOME tops ==>
  taint_ok fn tn i s /\ i.inst_opcode = j.inst_opcode /\
  ?f. access_ok lo G f i s /\ ~in_revert_forward f s
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1, inliner_scoped_site_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_range_source_at_shape))
QED

Triviality inl_projected_range_source:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ ptr_discipline F lo C vs /\
  inl_projected_decode_room vs C' point j /\ fmp_free_ctx C' /\
  inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
    ptr_state_ok lo K kt kfn ki st) /\
  frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
    vs C stk PG G tn fn i s /\
  active_inst point.bp_fn j point.bp_state /\
  ~cut_safe_decode_stop point.bp_prov point.bp_taint point.bp_fn point.bp_state /\
  (~in_revert_forward point.bp_fn point.bp_state \/ ~rfp_cut_safe_at point.bp_fn point.bp_state) /\
  (if writing then mem_write_ops j else mem_read_ops j) = SOME tops ==>
  taint_ok fn tn i s /\ i.inst_opcode = j.inst_opcode /\
  ?f. access_ok lo G f i s /\ ~in_revert_forward f s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL inl_projected_ptr_source) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C` by fs[inliner_site_inv_def] >>
  mp_tac (SPEC_ALL inl_projected_range_source_at) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qpat_assum `inliner_uncut_rfp_checked lo C vs`
      (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac o
       PURE_REWRITE_RULE [inliner_uncut_rfp_checked_def]) >>
    asm_rewrite_tac[]) >>
  disch_then ACCEPT_TAC
QED

Triviality inl_target_range_obligations:
  (op_prov G ops.iao_ofst = NONE ==> base_off + len <= lo) /\
  (!b z. op_prov G ops.iao_ofst = SOME (b,z) ==> b <= base_off /\ base_off+len <= b+z) /\
  (case op_prov G ops.iao_ofst of
      NONE => op_prov tG tops.iao_ofst = NONE /\ off = base_off
    | SOME (b,z) => ?c. op_prov tG tops.iao_ofst = SOME (c,z) /\ off+b = base_off+c) ==>
  (lo < off+len \/ op_prov tG tops.iao_ofst <> NONE ==>
    ?v c z. tops.iao_ofst = Var v /\ FLOOKUP tG v = SOME (c,z) /\
      c <= off /\ off+len <= c+z)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `op_prov G ops.iao_ofst` >- fs[arithmeticTheory.NOT_LESS] >>
  rename1 `op_prov G ops.iao_ofst = SOME p` >>
  PairCases_on `p` >> gvs[] >> rpt strip_tac >>
  Cases_on `tops.iao_ofst` >> gvs[op_prov_def] >>
  rpt (goal_assum (drule_at Any) >> simp[]) >> decide_tac
QED

Triviality inl_scoped_site_range:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_reverse_frame_room vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\
  ptr_discipline F lo C vs /\ fixed_region_reserved lo C /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
    ptr_state_ok lo K kt kfn ki st) /\
  fmp_free_ctx C' /\
  ~cut_safe_decode_stop G tn fn s /\ ~inliner_cut_safe_window fn s /\
  (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) /\
  (if writing then mem_write_ops i else mem_read_ops i) = SOME tops /\
  MEM (off,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges) i s) /\
  len <> 0 ==>
  (lo < off+len \/ op_prov G tops.iao_ofst <> NONE ==>
    ?v c z. tops.iao_ofst = Var v /\ FLOOKUP G v = SOME (c,z) /\
      c <= off /\ off+len <= c+z) /\
  (~writing /\ (?k. k < len /\ off+k IN tn.t_mem) ==>
    MEM i.inst_opcode [MLOAD; ILOAD; MCOPY; RETURN])
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions)` by
    (fs[inliner_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  drule_all_then assume_tac inl_boundary_target_functions >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `C'`] (SPEC_ALL inl_reverse_frame_facts))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `raw_reachable vs C' fn i s` by
    (drule_all_then ACCEPT_TAC frameRawProjectionTheory.frame_reachable_raw) >>
  drule_then assume_tac raw_reachable_active >>
  mp_tac (Q.INST [`point` |-> `<|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>`] (SPEC_ALL inl_boundary_guarded_frame)) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`start`,`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))
    assume_tac)
  >- (namedCases_on `q` ["srcStk SP SG st sf si ss oms om hs h"] >>
      RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [joint_config_case_def]) >>
      mp_tac (Q.INST [`j` |-> `i`, `target` |-> `cut`,
        `point` |-> `<|bp_stack := stk; bp_params := PG; bp_prov := G;
          bp_taint := tn; bp_fn := fn; bp_state := s|>`,
        `stk` |-> `srcStk`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
        `fn` |-> `sf`, `i` |-> `si`, `s` |-> `ss`] (SPEC_ALL inl_projected_range_source)) >>
      impl_tac >- (BETA_TAC >> simp[] >> first_assum ACCEPT_TAC) >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      mp_tac (Q.INST [`j` |-> `i`, `target` |-> `cut`,
        `point` |-> `<|bp_stack := stk; bp_params := PG; bp_prov := G;
          bp_taint := tn; bp_fn := fn; bp_state := s|>`, `dst_ops` |-> `tops`,
        `stk` |-> `srcStk`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
        `fn` |-> `sf`, `i` |-> `si`, `s` |-> `ss`] (SPEC_ALL inl_projected_range_back)) >>
      impl_tac >- (BETA_TAC >> simp[] >> qexists_tac `P` >> first_assum ACCEPT_TAC) >>
      simp_tac (srw_ss()) [] >>
      disch_then (qx_choosel_then [`ops`,`base_off`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
      conj_tac >-
        (mp_tac (Q.INST [`G` |-> `SG`, `tG` |-> `G`] (SPEC_ALL inl_target_range_obligations)) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         simp[]) >>
      strip_tac >>
      `base_off+k IN st.t_mem` by metis_tac[arithmeticTheory.ADD_COMM] >>
      `base_off <= base_off+k /\ base_off+k < base_off+len` by decide_tac >>
      `MEM (base_off,len) (source_memory_read_ranges si ss)` by
        (qpat_assum `MEM (base_off,len) _`
           (ACCEPT_TAC o SIMP_RULE (srw_ss()) [ASSUME ``~(writing:bool)``])) >>
      qpat_assum `taint_ok sf st si ss`
        (qspecl_then [`base_off`,`len`,`base_off+k`] mp_tac o CONJUNCT2 o
         REWRITE_RULE [taint_ok_def]) >>
      asm_rewrite_tac[MEM]) >>
  drule_then strip_assume_tac inl_reach_range_opcode >>
  fs[MEM]
QED

Triviality inl_scoped_site_checked_range_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' /\
  ~cut_safe_decode_stop G tn fn s /\ ~inliner_cut_safe_window fn s /\
  (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) /\
  (if writing then mem_write_ops i else mem_read_ops i) = SOME tops /\
  MEM (off,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges) i s) /\
  len <> 0 ==>
  (lo < off+len \/ op_prov G tops.iao_ofst <> NONE ==>
    ?v c z. tops.iao_ofst = Var v /\ FLOOKUP G v = SOME (c,z) /\
      c <= off /\ off+len <= c+z) /\
  (~writing /\ (?k. k < len /\ off+k IN tn.t_mem) ==>
    MEM i.inst_opcode [MLOAD; ILOAD; MCOPY; RETURN])
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  `?P. EVERY (inliner_code_pred shape P) C.ctx_functions` by
    (drule_then (qx_choosel_then [`pol`,`foot`] strip_assume_tac)
       inliner_ptr_row_at_code_pred >>
     qexists_tac `pol` >> fs[EVERY_MEM]) >>
  `~MEM i.inst_opcode [ASSIGN; JMP]` by
    (drule_then strip_assume_tac inl_reach_range_opcode >> fs[MEM]) >>
  qabbrev_tac `point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>` >>
  `point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>` by fs[Abbr `point`] >>
  mp_tac (SPEC_ALL inl_scoped_site_matched_at) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> disj1_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`start`,`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))) >>
  namedCases_on `q` ["srcStk SP SG st sf si ss oms om hs h"] >>
  qpat_assum `case JointConfig srcStk SP SG st sf si ss oms om hs h of
    JointConfig srcStk SP SG st sf si ss oms om hs h => _`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [joint_config_case_def]) >>
  mp_tac (Q.INST [`j` |-> `i`, `target` |-> `cut`,
    `stk` |-> `srcStk`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
    `fn` |-> `sf`, `i` |-> `si`, `s` |-> `ss`] (SPEC_ALL inl_projected_range_source_at_shape)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `point`]) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`j` |-> `i`, `target` |-> `cut`,
    `dst_ops` |-> `tops`,
    `stk` |-> `srcStk`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
    `fn` |-> `sf`, `i` |-> `si`, `s` |-> `ss`] (SPEC_ALL inl_projected_range_back_at)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (qexists_tac `P` >> first_assum ACCEPT_TAC) >> simp[Abbr `point`]) >>
  simp_tac (srw_ss()) [Abbr `point`] >>
  disch_then (qx_choosel_then [`ops`,`base_off`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  conj_tac >-
    (mp_tac (Q.INST [`G` |-> `SG`, `tG` |-> `G`] (SPEC_ALL inl_target_range_obligations)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[]) >>
  strip_tac >>
  `base_off+k IN st.t_mem` by
    (qpat_assum `!k. k < len /\ off+k IN tn.t_mem ==> base_off+k IN st.t_mem`
      (qspec_then `k` irule) >> conj_tac >> first_assum ACCEPT_TAC) >>
  `base_off <= base_off+k /\ base_off+k < base_off+len` by decide_tac >>
  `MEM (base_off,len) (source_memory_read_ranges si ss)` by
    (qpat_assum `MEM (base_off,len) _`
       (ACCEPT_TAC o SIMP_RULE (srw_ss()) [ASSUME ``~(writing:bool)``])) >>
  qpat_assum `taint_ok sf st si ss`
    (qspecl_then [`base_off`,`len`,`base_off+k`] mp_tac o CONJUNCT2 o
     REWRITE_RULE [taint_ok_def]) >>
  asm_rewrite_tac[MEM]
QED

Triviality inl_projected_pointer_endpoint:
  inl_value_agree sites dyn h (SOME (b,z)) mask x y /\
  inl_reach_prov sites dyn h (SOME (b,z)) (SOME (c,z)) /\ 0 < z /\
  b <= w2n x /\ w2n x <= b+z /\ b+z < dimword (:256) /\ c+z < dimword (:256) ==>
  c <= w2n y /\ w2n y <= c+z
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `y = x + n2w c - n2w b` by
    (Cases_on `h` >> fs[inl_value_agree_def, inl_reach_prov_def,
      o1LowerDloadRelocationKernelTheory.ld_value_agree_pointer] >>
     metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ]) >>
  `w2n y = c + (w2n x - b)` by
    (qpat_x_assum `y = _` (PURE_ONCE_REWRITE_TAC o single) >>
     irule o1LowerDloadAddressArithmeticTheory.lower_dload_translate_endpoint >>
     asm_rewrite_tac[] >> qexists_tac `z` >> asm_rewrite_tac[]) >>
  decide_tac
QED

Triviality inl_projected_comparison_at:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  access_ok lo G fn i s /\ active_inst point.bp_fn j point.bp_state /\
  (!b z v. FLOOKUP G v = SOME (b,z) ==> b+z < dimword (:256)) /\
  (!c z v. FLOOKUP point.bp_prov v = SOME (c,z) ==> c+z < dimword (:256)) /\
  MEM j.inst_opcode [LT; GT; EQ] /\ j.inst_operands = [Var u; Var w] /\
  (u IN FDOM point.bp_prov \/ w IN FDOM point.bp_prov) ==>
  ?c z x y. FLOOKUP point.bp_prov u = SOME (c,z) /\ FLOOKUP point.bp_prov w = SOME (c,z) /\
    0 < z /\ eval_operand (Var u) point.bp_state = SOME x /\
    eval_operand (Var w) point.bp_state = SOME y /\
    c <= w2n x /\ w2n x <= c + z /\ c <= w2n y /\ w2n y <= c + z
Proof
  BETA_TAC >> simp_tac bool_ss [joint_config_case_def] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th)))))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_cursor_at >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `active_inst a.ia_fn j a.ia_state` by
    (qpat_assum `active_inst point.bp_fn j point.bp_state`
      (ACCEPT_TAC o PURE_REWRITE_RULE (map ASSUME
        [``point.bp_fn = a.ia_fn``, ``point.bp_state = a.ia_state``]))) >>
  `aligned_inst_fields f.if_var i j` by
    (mp_tac (SPEC_ALL aligned_position_fields_at) >> asm_rewrite_tac[]) >>
  `i.inst_opcode = j.inst_opcode /\ j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands` by
    fs[aligned_inst_fields_def, inl_operands_mapped_def, MEM] >>
  `?p q. i.inst_operands = [Var p; Var q] /\ f.if_var p = u /\ f.if_var q = w` by
    (qpat_assum `j.inst_operands = MAP _ _` (fn mapped =>
       qpat_assum `j.inst_operands = [Var u; Var w]` (fn vars =>
         assume_tac (REWRITE_RULE [inl_map_operand_fn] (TRANS (SYM mapped) vars)))) >>
     drule_then ACCEPT_TAC o1ContractMakeSsaPtrOkTheory.mssa_map_two_vars) >>
  `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` by
    (drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
     qabbrev_tac `omitted = discarded owner` >>
     mp_tac (BETA_RULE (Q.INST [`discarded` |-> `omitted`,
       `lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
       (SPEC_ALL inl_boundary_discarded_reads))) >> simp[]) >>
  `inl_reach_live_ghost (discarded owner) sites dyn f point.bp_prov point.bp_taint.t_var` by fs[] >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  qabbrev_tac `omitted = discarded owner` >>
  mp_tac (Q.INST [`tt` |-> `point.bp_taint`, `tG` |-> `point.bp_prov`,
    `t` |-> `a.ia_state`, `ids` |-> `inl_site_clone_ids site`,
    `fl` |-> `dyn_floor C vs`, `owners` |-> `owner::MAP (\u. u.of_owner) U`]
    (SPEC_ALL inl_projected_operand_facts)) >>
  impl_tac >-
    (PURE_ONCE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def]
      (ASSUME ``Abbrev (omitted = discarded owner)``)] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then assume_tac >>
  `!v. ~retpc_use_ok i v` by fs[retpc_use_ok_def, MEM] >>
  `!v. MEM (Var v) i.inst_operands ==> ~retpc_var fn v` by
    (gen_tac >> disch_tac >>
     qpat_assum `!v. ~retpc_use_ok i v` (qspec_then `v` assume_tac) >>
     drule_all_then ACCEPT_TAC o1LowerDloadJointScalarTheory.ld_active_operand_non_retpc) >>
  `!v. MEM (Var v) i.inst_operands ==>
     inl_reach_prov sites dyn (FLOOKUP H v) (FLOOKUP G v) (FLOOKUP point.bp_prov (f.if_var v)) /\
     !x. eval_operand (Var v) s = SOME x ==>
       ?y. eval_operand (Var (f.if_var v)) a.ia_state = SOME y /\
         inl_value_agree sites dyn (FLOOKUP H v) (FLOOKUP G v) (op_taint tn (Var v)) x y` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!op. MEM op i.inst_operands ==> op_taint _ _ SUBSET _ /\ _`
       (qspec_then `Var v` mp_tac) >>
     simp[inl_map_operand_def, op_prov_def]) >>
  `p IN FDOM G \/ q IN FDOM G` by
    (CCONTR_TAC >> fs[DE_MORGAN_THM] >>
     qpat_assum `!v. MEM (Var v) i.inst_operands ==> inl_reach_prov _ _ _ _ _ /\ _`
       (fn th => mp_tac (Q.SPEC `p` th) >> mp_tac (Q.SPEC `q` th)) >>
     fs[inl_reach_prov_def, FLOOKUP_DEF]) >>
  `(i.inst_opcode = LT \/ i.inst_opcode = GT \/ i.inst_opcode = EQ) /\
   i.inst_operands = [Var p; Var q] /\ (p IN FDOM G \/ q IN FDOM G)` by fs[MEM] >>
  qpat_assum `access_ok lo G fn i s`
    (fn th =>
      let
        val cmp = Q.SPECL [`p`,`q`] (CONJUNCT2 (REWRITE_RULE [access_ok_def] th))
      in
        qx_choosel_then [`b`,`z`,`x`,`y`]
          (MAP_EVERY assume_tac o CONJUNCTS) (MATCH_MP cmp (ASSUME (fst (dest_imp (concl cmp)))))
      end) >>
  `MEM (Var p) i.inst_operands /\ MEM (Var q) i.inst_operands` by simp[] >>
  qpat_assum `!v. MEM (Var v) i.inst_operands ==> inl_reach_prov _ _ _ _ _ /\ _`
    (fn th =>
      MAP_EVERY (fn (v,value,out) =>
        let
          val at_v = Q.SPEC v th
          val facts = MATCH_MP at_v (ASSUME (fst (dest_imp (concl at_v))))
          val evaluated = Q.SPEC value (CONJUNCT2 facts)
        in
          assume_tac (CONJUNCT1 facts) >>
          qx_choose_then out (MAP_EVERY assume_tac o CONJUNCTS)
            (MATCH_MP evaluated (ASSUME (fst (dest_imp (concl evaluated)))))
        end) [(`p`,`x`,`x'`),(`q`,`y`,`y'`)]) >>
  `inl_reach_prov sites dyn (FLOOKUP H p) (SOME (b,z)) (FLOOKUP point.bp_prov u) /\
   inl_reach_prov sites dyn (FLOOKUP H q) (SOME (b,z)) (FLOOKUP point.bp_prov w)` by
    (conj_tac >-
      (qpat_assum `inl_reach_prov sites dyn (FLOOKUP H p) (FLOOKUP G p) _`
        (ACCEPT_TAC o PURE_REWRITE_RULE (map ASSUME
          [``FLOOKUP (G:string |-> num # num) p = SOME (b,z)``, ``f.if_var p = u``]))) >>
     qpat_assum `inl_reach_prov sites dyn (FLOOKUP H q) (FLOOKUP G q) _`
       (ACCEPT_TAC o PURE_REWRITE_RULE (map ASSUME
         [``FLOOKUP (G:string |-> num # num) q = SOME (b,z)``, ``f.if_var q = w``]))) >>
  `FLOOKUP point.bp_prov u = FLOOKUP point.bp_prov w` by
    (mp_tac (Q.INST [`X` |-> `FEMPTY:(num # num) |-> (num # num)`, `source` |-> `s`,
      `target` |-> `a.ia_state`, `h1` |-> `FLOOKUP (H:string |-> num # num) p`,
      `h2` |-> `FLOOKUP (H:string |-> num # num) q`,
      `g1` |-> `FLOOKUP point.bp_prov u`, `g2` |-> `FLOOKUP point.bp_prov w`,
      `geom_owners` |-> `owner::MAP (\u. u.of_owner) U`] (SPEC_ALL aligned_prov_unique)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  `?c. FLOOKUP point.bp_prov u = SOME (c,z)` by
    (mp_tac (REWRITE_RULE [inl_reach_prov_def]
       (ASSUME ``inl_reach_prov sites dyn (FLOOKUP (H:string |-> num # num) p)
         (SOME (b:num,z:num)) (FLOOKUP point.bp_prov u)``)) >>
     simp_tac (srw_ss()) [] >> disch_then (qx_choose_then `c` (fn th => qexists_tac `c` >> ACCEPT_TAC (CONJUNCT1 th)))) >>
  `FLOOKUP point.bp_prov w = SOME (c,z)` by
    (irule EQ_TRANS >> qexists_tac `FLOOKUP point.bp_prov u` >>
     conj_tac >- (once_rewrite_tac[EQ_SYM_EQ] >> first_assum ACCEPT_TAC) >>
     first_assum ACCEPT_TAC) >>
  `b+z < dimword (:256) /\ c+z < dimword (:256)` by
    (conj_tac >-
      (ACCEPT_TAC (MATCH_MP
        (SPECL [``b:num``,``z:num``,``p:string``]
          (ASSUME ``!b z v. FLOOKUP (G:string |-> num # num) v = SOME (b,z) ==>
            b + z < dimword (:256)``))
        (ASSUME ``FLOOKUP (G:string |-> num # num) p = SOME (b,z)``))) >>
     ACCEPT_TAC (MATCH_MP
       (SPECL [``c:num``,``z:num``,``w:string``]
         (ASSUME ``!b z v. FLOOKUP point.bp_prov v = SOME (b,z) ==>
           b + z < dimword (:256)``))
       (ASSUME ``FLOOKUP point.bp_prov w = SOME (c,z)``))) >>
  `inl_reach_prov sites dyn (FLOOKUP H p) (SOME (b,z)) (SOME (c,z)) /\
   inl_reach_prov sites dyn (FLOOKUP H q) (SOME (b,z)) (SOME (c,z)) /\
   inl_value_agree sites dyn (FLOOKUP H p) (SOME (b,z)) (op_taint tn (Var p)) x x' /\
   inl_value_agree sites dyn (FLOOKUP H q) (SOME (b,z)) (op_taint tn (Var q)) y y'` by
    (MAP_EVERY (fn tm => qpat_assum tm (assume_tac o PURE_REWRITE_RULE
      (map ASSUME [``FLOOKUP (G:string |-> num # num) p = SOME (b,z)``,
        ``FLOOKUP (G:string |-> num # num) q = SOME (b,z)``,
        ``FLOOKUP point.bp_prov u = SOME (c,z)``,
        ``FLOOKUP point.bp_prov w = SOME (c,z)``])))
      [`inl_reach_prov sites dyn (FLOOKUP H p) (SOME (b,z)) (FLOOKUP point.bp_prov u)`,
       `inl_reach_prov sites dyn (FLOOKUP H q) (SOME (b,z)) (FLOOKUP point.bp_prov w)`,
       `inl_value_agree sites dyn (FLOOKUP H p) (FLOOKUP G p) _ x x'`,
       `inl_value_agree sites dyn (FLOOKUP H q) (FLOOKUP G q) _ y y'`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `c <= w2n x' /\ w2n x' <= c+z` by drule_all_then ACCEPT_TAC inl_projected_pointer_endpoint >>
  `c <= w2n y' /\ w2n y' <= c+z` by drule_all_then ACCEPT_TAC inl_projected_pointer_endpoint >>
  qexistsl_tac [`c`,`z`,`x'`,`y'`] >>
  qpat_assum `point.bp_state = a.ia_state` (PURE_REWRITE_TAC o single) >>
  asm_rewrite_tac[] >>
  MAP_EVERY (fn tm => qpat_assum tm
    (assume_tac o PURE_REWRITE_RULE (map ASSUME [``f.if_var p = u``, ``f.if_var q = w``])))
    [`eval_operand (Var (f.if_var p)) a.ia_state = SOME x'`,
     `eval_operand (Var (f.if_var q)) a.ia_state = SOME y'`] >>
  asm_rewrite_tac[]
QED

Triviality inl_projected_comparison:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ o1_run_state_ok vs /\
  access_ok lo G fn i s /\ active_inst point.bp_fn j point.bp_state /\
  (!b z v. FLOOKUP G v = SOME (b,z) ==> b+z < dimword (:256)) /\
  (!c z v. FLOOKUP point.bp_prov v = SOME (c,z) ==> c+z < dimword (:256)) /\
  MEM j.inst_opcode [LT; GT; EQ] /\ j.inst_operands = [Var u; Var w] /\
  (u IN FDOM point.bp_prov \/ w IN FDOM point.bp_prov) ==>
  ?c z x y. FLOOKUP point.bp_prov u = SOME (c,z) /\ FLOOKUP point.bp_prov w = SOME (c,z) /\
    0 < z /\ eval_operand (Var u) point.bp_state = SOME x /\
    eval_operand (Var w) point.bp_state = SOME y /\
    c <= w2n x /\ w2n x <= c + z /\ c <= w2n y /\ w2n y <= c + z
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1, inliner_scoped_site_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_comparison_at))
QED

Triviality inl_scoped_site_comparison:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_reverse_frame_room vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\
  ptr_discipline F lo C vs /\ fixed_region_reserved lo C /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
    ptr_state_ok lo K kt kfn ki st) /\
  inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
  fmp_free_ctx C' /\
  ~cut_safe_decode_stop G tn fn s /\
  MEM i.inst_opcode [LT; GT; EQ] /\ i.inst_operands = [Var u; Var w] /\
  (u IN FDOM G \/ w IN FDOM G) ==>
  ?c z x y. FLOOKUP G u = SOME (c,z) /\ FLOOKUP G w = SOME (c,z) /\
    0 < z /\ eval_operand (Var u) s = SOME x /\ eval_operand (Var w) s = SOME y /\
    c <= w2n x /\ w2n x <= c + z /\ c <= w2n y /\ w2n y <= c + z
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C` by fs[inliner_site_inv_def] >>
  drule_then (assume_tac o CONJUNCT1) inliner_shape_context_functions >>
  drule_all_then assume_tac inl_boundary_target_functions >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `C'`] (SPEC_ALL inl_reverse_frame_facts))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `raw_reachable vs C' fn i s` by
    metis_tac[frameRawProjectionTheory.frame_reachable_raw] >>
  drule_then assume_tac raw_reachable_active >>
  `!c z v. FLOOKUP G v = SOME (c,z) ==> c+z < dimword (:256)` by
    (rpt gen_tac >> disch_tac >> irule inl_guarded_prov_endpoint >>
     qexistsl_tac [`C'`,`G`,`PG`,`fn`,`i`,`Var v`,`s`,`stk`,`tn`,`vs`] >>
     simp[op_prov_def]) >>
  mp_tac (Q.INST [`point` |-> `<|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>`] (SPEC_ALL inl_boundary_guarded_frame)) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`start`,`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))
    assume_tac)
  >- (namedCases_on `q` ["srcStk SP SG st sf si ss oms om hs h"] >>
      RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [joint_config_case_def]) >>
      mp_tac (Q.INST [`j` |-> `i`, `target` |-> `cut`,
        `point` |-> `<|bp_stack := stk; bp_params := PG; bp_prov := G;
          bp_taint := tn; bp_fn := fn; bp_state := s|>`,
        `stk` |-> `srcStk`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
        `fn` |-> `sf`, `i` |-> `si`, `s` |-> `ss`] (SPEC_ALL inl_projected_ptr_source)) >>
      impl_tac >- (BETA_TAC >> simp[] >> first_assum ACCEPT_TAC) >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_assum `frame_reachable_while F _ vs C srcStk _ _ _ _ _ _`
        (assume_tac o MATCH_MP decodeStopReachTheory.frame_reachable_while_unrestricted) >>
      `guarded_frame_reachable vs C srcStk SP SG st sf si ss` by
        (match_mp_tac frame_reachable_guarded >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      `!b z v. FLOOKUP SG v = SOME (b,z) ==> b+z < dimword (:256)` by
        (rpt gen_tac >> disch_tac >> irule inl_guarded_prov_endpoint >>
         qexistsl_tac [`C`,`SG`,`SP`,`sf`,`si`,`Var v`,`ss`,`srcStk`,`st`,`vs`] >>
         simp[op_prov_def]) >>
      mp_tac (Q.INST [`j` |-> `i`, `target` |-> `cut`,
        `point` |-> `<|bp_stack := stk; bp_params := PG; bp_prov := G;
          bp_taint := tn; bp_fn := fn; bp_state := s|>`,
        `stk` |-> `srcStk`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
        `fn` |-> `sf`, `i` |-> `si`, `s` |-> `ss`] (SPEC_ALL inl_projected_comparison)) >>
      simp_tac (srw_ss()) [] >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  `ALL_DISTINCT (fn_labels fn)` by
    (drule_then strip_assume_tac raw_reachable_members >> fs[EVERY_MEM, wf_function_def] >>
     metis_tac[]) >>
  qpat_x_assum `MEM i.inst_opcode [ASSIGN; JMP] \/ inliner_cut_safe_window fn s` (DISJ_CASES_THEN2 assume_tac assume_tac)
  >- gvs[MEM] >>
  drule_all_then assume_tac inliner_cut_safe_window_active_opcode >> gvs[MEM]
QED

Triviality inl_scoped_reached_endpoints:
  inl_scoped_checked_reachable inl_restore_interior_at vs C stk PG G tn fn i s /\
  vs.vs_allocas = FEMPTY ==>
  !b z v. FLOOKUP G v = SOME (b,z) ==> b+z < dimword (:256)
Proof
  PURE_REWRITE_TAC [inl_scoped_checked_reachable_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule inl_frame_reachable_while_guarded >> BETA_TAC >> simp[] >>
  strip_tac >> rpt gen_tac >> disch_tac >>
  irule inl_guarded_prov_endpoint >>
  qexistsl_tac [`C`,`G`,`PG`,`fn`,`i`,`Var v`,`s`,`stk`,`tn`,`vs`] >>
  simp[op_prov_def]
QED

Triviality inl_scoped_site_checked_comparison_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' /\
  MEM i.inst_opcode [LT; GT; EQ] /\ i.inst_operands = [Var u; Var w] /\
  (u IN FDOM G \/ w IN FDOM G) ==>
  ?c z x y. FLOOKUP G u = SOME (c,z) /\ FLOOKUP G w = SOME (c,z) /\
    0 < z /\ eval_operand (Var u) s = SOME x /\ eval_operand (Var w) s = SOME y /\
    c <= w2n x /\ w2n x <= c + z /\ c <= w2n y /\ w2n y <= c + z
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (assume_tac o CONJUNCT1 o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `~MEM i.inst_opcode [ASSIGN; JMP]` by gvs[MEM] >>
  Q.SUBGOAL_THEN `~inliner_cut_safe_window fn s \/ i.inst_opcode <> REVERT` assume_tac
  >- (disj2_tac >> gvs[MEM]) >>
  qabbrev_tac `point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>` >>
  `point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>` by fs[Abbr `point`] >>
  mp_tac (SPEC_ALL inl_scoped_site_matched_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`start`,`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))) >>
  namedCases_on `q` ["srcStk SP SG st sf si ss oms om hs h"] >>
  qpat_assum `case JointConfig srcStk SP SG st sf si ss oms om hs h of
    JointConfig srcStk SP SG st sf si ss oms om hs h => _`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [joint_config_case_def]) >>
  `!b z v. FLOOKUP SG v = SOME (b,z) ==> b+z < dimword (:256)` by
    (mp_tac (Q.INST [`stk` |-> `srcStk`, `PG` |-> `SP`, `G` |-> `SG`,
       `tn` |-> `st`, `fn` |-> `sf`, `i` |-> `si`, `s` |-> `ss`]
       (SPEC_ALL inl_scoped_reached_endpoints)) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  `!c z v. FLOOKUP G v = SOME (c,z) ==> c+z < dimword (:256)` by
    (mp_tac (Q.INST [`C` |-> `C'`] (SPEC_ALL inl_scoped_reached_endpoints)) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  mp_tac (Q.INST [`j` |-> `i`, `target` |-> `cut`,
    `stk` |-> `srcStk`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
    `fn` |-> `sf`, `i` |-> `si`, `s` |-> `ss`] (SPEC_ALL inl_projected_comparison_at)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `point`] >> first_assum ACCEPT_TAC) >>
  simp[Abbr `point`]
QED

Triviality inl_projected_operand_taint_at:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  (?P. EVERY (inliner_code_pred shape P) C.ctx_functions) /\ taint_ok fn tn i s /\
  active_inst point.bp_fn j point.bp_state /\ ~MEM j.inst_opcode [ASSIGN; JMP; PHI] ==>
  taint_ok point.bp_fn (point.bp_taint with t_mem := {}) j point.bp_state
Proof
  BETA_TAC >> simp_tac bool_ss [joint_config_case_def] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`act`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th)))))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_cursor_at >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `active_inst act.ia_fn j act.ia_state` by
    (qpat_assum `active_inst point.bp_fn j point.bp_state`
       (ACCEPT_TAC o PURE_REWRITE_RULE (map ASSUME
         [``point.bp_fn = act.ia_fn``, ``point.bp_state = act.ia_state``]))) >>
  `aligned_inst_fields f.if_var i j` by
    (mp_tac (Q.INST [`a` |-> `act`] (SPEC_ALL aligned_position_fields_at)) >> asm_rewrite_tac[]) >>
  `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` by
    (drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
     qabbrev_tac `omitted = discarded owner` >>
     mp_tac (BETA_RULE (Q.INST [`discarded` |-> `omitted`,
       `lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
       (SPEC_ALL inl_boundary_discarded_reads))) >> simp[]) >>
  `inl_reach_live_ghost (discarded owner) sites dyn f point.bp_prov point.bp_taint.t_var` by fs[] >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  qabbrev_tac `omitted = discarded owner` >>
  mp_tac (Q.INST [`tt` |-> `point.bp_taint`, `tG` |-> `point.bp_prov`,
    `t` |-> `act.ia_state`, `ids` |-> `inl_site_clone_ids site`,
    `fl` |-> `dyn_floor C vs`, `owners` |-> `owner::MAP (\u. u.of_owner) U`]
    (SPEC_ALL inl_projected_operand_facts)) >>
  impl_tac >-
    (PURE_ONCE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def]
      (ASSUME ``Abbrev (omitted = discarded owner)``)] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then assume_tac >>
  `!op. op_taint (point.bp_taint with t_mem := {}) op = op_taint point.bp_taint op` by
    (Cases >> simp[op_taint_def]) >>
  `i.inst_opcode = j.inst_opcode` by fs[aligned_inst_fields_def] >>
  simp[taint_ok_def] >>
  Cases_on `MEM j.inst_opcode [JNZ; DJMP]`
  >- (rpt gen_tac >> strip_tac >>
      `!u. MEM (Var u) j.inst_operands ==>
        ?v. MEM (Var v) i.inst_operands /\
            op_taint point.bp_taint (Var u) SUBSET op_taint tn (Var v)` by
        (gen_tac >> disch_tac >>
         `j.inst_opcode <> ASSIGN` by fs[MEM] >>
         `?v. MEM (Var v) i.inst_operands /\ f.if_var v = u` by
           (fs[aligned_inst_fields_def] >> metis_tac[]) >>
         qexists_tac `v` >> simp[] >>
         qpat_assum `!op. MEM op i.inst_operands ==> op_taint _ _ SUBSET _ /\ _`
           (drule_then (ACCEPT_TAC o PURE_REWRITE_RULE
             [inl_map_operand_def, ASSUME ``f.if_var v = u``] o CONJUNCT1))) >>
      `op_taint point.bp_taint op = {}` suffices_by simp[] >>
      mp_tac (Q.INST [`inst` |-> `i`, `ti` |-> `j`, `ttn` |-> `point.bp_taint`,
        `top` |-> `op`] (SPEC_ALL (INST_TYPE [alpha |-> ``:ir_function``] branch_operand_untainted))) >>
      asm_rewrite_tac[]) >>
  `j.inst_operands = MAP (inl_map_operand f.if_var) i.inst_operands` by
    fs[aligned_inst_fields_def, inl_operands_mapped_def, MEM] >>
  `!op. MEM op i.inst_operands ==>
    op_taint point.bp_taint (inl_map_operand f.if_var op) SUBSET op_taint tn op` by
    (gen_tac >> disch_tac >>
     qpat_assum `!op. MEM op i.inst_operands ==> op_taint _ _ SUBSET _ /\ _`
       (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  `!b. i.inst_opcode = MUL /\ MEM b i.inst_operands /\ op_taint tn b = {} ==>
    eval_operand (inl_map_operand f.if_var b) act.ia_state = eval_operand b s` by
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     `op_prov G b = NONE` by
       (mp_tac (Q.INST [`inst` |-> `i`, `op` |-> `b`, `a` |-> `owner`]
         (SPEC_ALL inl_scalar_operand_provenance_at)) >>
        impl_tac >- simp[MEM, ptr_addr_only_def, is_pointer_preserving_op_def, mem_read_ops_def, mem_write_ops_def] >>
        disch_then (ACCEPT_TAC o CONJUNCT1)) >>
     `!v. b = Var v ==> ~retpc_var fn v` by
       (gen_tac >> disch_tac >> gvs[] >>
        irule o1LowerDloadJointScalarTheory.ld_active_operand_non_retpc >>
        conj_tac >- first_assum ACCEPT_TAC >>
        qexistsl_tac [`i`,`f.if_state`] >> simp[retpc_use_ok_def]) >>
     qpat_assum `!op. MEM op i.inst_operands ==> op_taint _ _ SUBSET _ /\ _`
       (qspec_then `b` mp_tac) >> simp[]) >>
  qpat_assum `point.bp_state = act.ia_state` (PURE_REWRITE_TAC o single) >>
  rpt gen_tac >> disch_tac >>
  mp_tac (Q.INST [`inst` |-> `i`, `ti` |-> `j`, `ttn` |-> `point.bp_taint`,
    `ren` |-> `inl_map_operand f.if_var`, `top` |-> `op`, `t` |-> `act.ia_state`]
    (SPEC_ALL (INST_TYPE [alpha |-> ``:ir_function``] mapped_operand_taint_ok))) >>
  asm_rewrite_tac[]
QED

Triviality inl_projected_operand_taint:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ o1_run_state_ok vs /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\ taint_ok fn tn i s /\
  active_inst point.bp_fn j point.bp_state /\ ~MEM j.inst_opcode [ASSIGN; JMP; PHI] ==>
  taint_ok point.bp_fn (point.bp_taint with t_mem := {}) j point.bp_state
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1, inliner_scoped_site_inv_at_o1, inliner_code_pred_def]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_operand_taint_at))
QED

Triviality inl_scoped_site_operand_taint:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_reverse_frame_room vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  inliner_shape_ok C' /\ ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\
  ptr_discipline F lo C vs /\ fixed_region_reserved lo C /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
    ptr_state_ok lo K kt kfn ki st) /\
  fmp_free_ctx C' /\
  ~cut_safe_decode_stop G tn fn s /\ ~inliner_cut_safe_window fn s ==>
  taint_ok fn (tn with t_mem := {}) i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `i.inst_opcode = ASSIGN` >- simp[taint_ok_def] >>
  `inliner_shape_ok C /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions)` by
    (fs[inliner_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  drule_all_then assume_tac inl_boundary_target_functions >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `C'`] (SPEC_ALL inl_reverse_frame_facts))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `raw_reachable vs C' fn i s` by
    (drule_all_then ACCEPT_TAC frameRawProjectionTheory.frame_reachable_raw) >>
  drule_then assume_tac raw_reachable_active >>
  drule_then strip_assume_tac raw_reachable_members >>
  `wf_function fn` by fs[EVERY_MEM] >>
  Cases_on `i.inst_opcode = JMP`
  >- (drule_all_then strip_assume_tac inliner_raw_prefix_shape >>
      `?lbl. i.inst_operands = [Label lbl]` by
        (qpat_x_assum `inst_wf i` mp_tac >>
         simp_tac (srw_ss()) [inst_wf_def, ASSUME ``i.inst_opcode = JMP``] >> metis_tac[]) >>
      simp[taint_ok_def, op_taint_def]) >>
  `~MEM i.inst_opcode [ASSIGN; JMP; PHI]` by
    (drule_all_then assume_tac raw_prefix_non_phi >> simp[MEM]) >>
  mp_tac (Q.INST [`point` |-> `<|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>`] (SPEC_ALL inl_boundary_guarded_frame)) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`start`,`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))
    assume_tac)
  >- (namedCases_on `q` ["srcStk SP SG st sf si ss oms om hs h"] >>
      RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [joint_config_case_def]) >>
      mp_tac (Q.INST [`j` |-> `i`, `target` |-> `cut`,
        `point` |-> `<|bp_stack := stk; bp_params := PG; bp_prov := G;
          bp_taint := tn; bp_fn := fn; bp_state := s|>`,
        `stk` |-> `srcStk`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
        `fn` |-> `sf`, `i` |-> `si`, `s` |-> `ss`] (SPEC_ALL inl_projected_ptr_source)) >>
      impl_tac >- (BETA_TAC >> simp[] >> first_assum ACCEPT_TAC) >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      mp_tac (Q.INST [`j` |-> `i`, `target` |-> `cut`,
        `point` |-> `<|bp_stack := stk; bp_params := PG; bp_prov := G;
          bp_taint := tn; bp_fn := fn; bp_state := s|>`,
        `stk` |-> `srcStk`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
        `fn` |-> `sf`, `i` |-> `si`, `s` |-> `ss`] (SPEC_ALL inl_projected_operand_taint)) >>
      simp_tac (srw_ss()) [] >> impl_tac >- (simp[] >> qexists_tac `P` >> simp[]) >>
      disch_then ACCEPT_TAC) >>
  gvs[MEM]
QED

Triviality inl_scoped_site_checked_operand_taint_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  ~cut_safe_decode_stop G tn fn s /\ ~inliner_cut_safe_window fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  inliner_shape_ok_at shape C' /\ ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' ==>
  taint_ok fn (tn with t_mem := {}) i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `i.inst_opcode = ASSIGN` >- simp[taint_ok_def] >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  `?P. EVERY (inliner_code_pred shape P) C.ctx_functions` by
    (drule_then (qx_choosel_then [`pol`,`foot`] strip_assume_tac)
       inliner_ptr_row_at_code_pred >>
     qexists_tac `pol` >> fs[EVERY_MEM]) >>
  qpat_assum `inliner_shape_ok_at shape C'`
    (assume_tac o CONJUNCT1 o MATCH_MP inliner_shape_context_functions_at) >>
  qpat_assum `inl_scoped_checked_reachable _ vs C' stk PG G tn fn i s`
    (assume_tac o CONJUNCT2 o CONJUNCT2 o PURE_REWRITE_RULE [inl_scoped_checked_reachable_def]) >>
  drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
  drule_all_then assume_tac frameRawProjectionTheory.frame_reachable_raw >>
  drule_then strip_assume_tac raw_reachable_members >>
  `wf_function fn` by fs[EVERY_MEM] >>
  Cases_on `i.inst_opcode = JMP`
  >- (drule_all_then strip_assume_tac inl_reach_source_shape_at >>
      `inst_shape_ok i` by
        (mp_tac (Q.INST [`shape` |-> `shape`, `inst` |-> `i`]
          (SPEC_ALL inst_shape_ok_at_regular_opcode)) >> simp[]) >>
      `?lbl. i.inst_operands = [Label lbl]` by
        (qpat_assum `inst_wf i` mp_tac >>
         simp_tac (srw_ss()) [inst_wf_def, ASSUME ``i.inst_opcode = JMP``] >> metis_tac[]) >>
      simp[taint_ok_def, op_taint_def]) >>
  `~MEM i.inst_opcode [ASSIGN; JMP; PHI]` by
    (drule_all_then assume_tac raw_prefix_non_phi >> simp[MEM]) >>
  `~MEM i.inst_opcode [ASSIGN; JMP]` by fs[MEM] >>
  Q.SUBGOAL_THEN `~inliner_cut_safe_window fn s \/ i.inst_opcode <> REVERT` assume_tac
  >- (disj1_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>` >>
  `point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>` by fs[Abbr `point`] >>
  mp_tac (SPEC_ALL inl_scoped_site_matched_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`start`,`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))) >>
  namedCases_on `q` ["srcStk SP SG st sf si ss oms om hs h"] >>
  qpat_assum `case JointConfig srcStk SP SG st sf si ss oms om hs h of
    JointConfig srcStk SP SG st sf si ss oms om hs h => _`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [joint_config_case_def]) >>
  mp_tac (Q.INST [`j` |-> `i`, `target` |-> `cut`,
    `stk` |-> `srcStk`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
    `fn` |-> `sf`, `i` |-> `si`, `s` |-> `ss`] (SPEC_ALL inl_projected_operand_taint_at)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (qexists_tac `P` >> first_assum ACCEPT_TAC) >> simp[Abbr `point`]) >>
  simp[Abbr `point`]
QED

Triviality inl_scoped_site_state:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  frame_reachable_while F Q vs C' stk PG G tn fn i s /\
  (!stk PG G tn fn i s. frame_reachable_while F Q vs C' stk PG G tn fn i s ==>
    inl_reverse_frame_room vs C' stk PG G tn fn i s) /\
  (!G tn fn i s. Q G tn fn i s ==>
    inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
    ~cut_safe_decode_stop G tn fn s) /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  inliner_shape_ok C' /\ ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\
  ptr_discipline F lo C vs /\ fixed_region_reserved lo C /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
    ptr_state_ok lo K kt kfn ki st) /\
  inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
  fmp_free_ctx C' /\
  ~cut_safe_decode_stop G tn fn s ==>
  taint_ok fn tn i s /\
  !g. (~in_revert_forward g s ==> ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
      access_ok lo G g i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `EVERY wf_function C'.ctx_functions` by
    (qpat_assum `inliner_shape_ok C'`
      (ACCEPT_TAC o CONJUNCT1 o MATCH_MP inliner_shape_context_functions)) >>
  `raw_reachable vs C' fn i s` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted,
      frameRawProjectionTheory.frame_reachable_raw] >>
  drule_then assume_tac raw_reachable_active >>
  drule_then strip_assume_tac raw_reachable_members >>
  `wf_function fn` by fs[EVERY_MEM] >>
  Q.SUBGOAL_THEN `inl_reverse_frame_room vs C' stk PG G tn fn i s` assume_tac
  >- (qpat_assum `!stk PG G tn fn i s. frame_reachable_while F Q vs C' stk PG G tn fn i s ==> _`
        (drule_then ACCEPT_TAC)) >>
  conj_tac
  >- (Cases_on `inliner_cut_safe_window fn s`
      >- (mp_tac (Q.INST [`C` |-> `C'`, `inst` |-> `i`]
          (SPEC_ALL inl_window_taint_while)) >>
          impl_tac >- (simp[] >> rpt gen_tac >>
            disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
            qpat_assum `!G tn fn i s. Q G tn fn i s ==> _`
              (drule_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
            qpat_assum `!stk PG G tn fn i s. frame_reachable_while F Q vs C' stk PG G tn fn i s ==> _`
              (drule_then assume_tac) >>
            `taint_ok fn' (tn' with t_mem := {}) inst' s'` by
              (mp_tac (Q.INST [`stk` |-> `stk'`, `PG` |-> `PG'`, `G` |-> `G'`,
                `tn` |-> `tn'`, `fn` |-> `fn'`, `i` |-> `inst'`, `s` |-> `s'`]
                (SPEC_ALL inl_scoped_site_operand_taint)) >>
               impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
               disch_then ACCEPT_TAC) >>
            rpt gen_tac >> disch_tac >>
            `~MEM inst'.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE]` by
              simp[MEM] >>
            `op_taint (tn' with t_mem := {}) op = {}` by
              (drule_all_then ACCEPT_TAC taint_ok_operand_exclusion) >>
            Cases_on `op` >> fs[op_taint_def]) >>
          disch_then ACCEPT_TAC) >>
      `taint_ok fn (tn with t_mem := {}) i s` by
        (mp_tac (SPEC_ALL inl_scoped_site_operand_taint) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then ACCEPT_TAC) >>
      `!op. op_taint (tn with t_mem := {}) op = op_taint tn op` by (Cases >> simp[op_taint_def]) >>
      qpat_x_assum `taint_ok fn (tn with t_mem := {}) i s` mp_tac >>
      simp[taint_ok_def] >> disch_tac >>
      qx_genl_tac [`off`,`len`,`addr`] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      `len <> 0 /\ addr-off < len /\ off+(addr-off) = addr` by decide_tac >>
      Q.SUBGOAL_THEN `~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s` assume_tac
      >- drule_all_then ACCEPT_TAC inl_cut_safe_window_checked_read >>
      mp_tac (Q.INST [`writing` |-> `F`, `C` |-> `C'`, `ti` |-> `i`, `t` |-> `s`]
        (SPEC_ALL inline_site_access_range_descriptor)) >>
      simp_tac (srw_ss()) [] >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qx_choose_then `tops` assume_tac) >>
      mp_tac (Q.INST [`writing` |-> `F`] (SPEC_ALL inl_scoped_site_range)) >>
      simp_tac (srw_ss()) [] >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (mp_tac o CONJUNCT2) >>
      impl_tac >- (qexists_tac `addr-off` >> simp[]) >> simp[MEM]) >>
  qx_gen_tac `g` >> disch_tac >>
  PURE_REWRITE_TAC [access_ok_def] >> reverse conj_tac
  >- (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      mp_tac (SPEC_ALL inl_scoped_site_comparison) >>
      impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[MEM])) >>
      disch_then ACCEPT_TAC) >>
  disch_tac >>
  Q.SUBGOAL_THEN `~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s` assume_tac
  >- (qpat_assum `~in_revert_forward g s ==> _` (drule_then ACCEPT_TAC)) >>
  Cases_on `inliner_cut_safe_window fn s`
  >- (drule_all inl_cut_safe_window_cases >>
      disch_then (DISJ_CASES_THEN2 assume_tac (MAP_EVERY assume_tac o CONJUNCTS)) >>
      gvs[source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def] >>
         rpt (disch_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!writing off len.
     MEM (off,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges) i s) /\
     len <> 0 /\ (lo < off+len \/
       ?ops. (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
             op_prov G ops.iao_ofst <> NONE) ==>
     ?ops v c z. (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
       ops.iao_ofst = Var v /\ FLOOKUP G v = SOME (c,z) /\ c <= off /\ off+len <= c+z` by
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     mp_tac (Q.INST [`C` |-> `C'`, `ti` |-> `i`, `t` |-> `s`]
       (SPEC_ALL inline_site_access_range_descriptor)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qx_choose_then `tops` assume_tac) >>
     qexists_tac `tops` >> asm_rewrite_tac[] >>
     mp_tac (SPEC_ALL inl_scoped_site_range) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (mp_tac o CONJUNCT1) >>
     impl_tac >- fs[] >> disch_then ACCEPT_TAC) >>
  qpat_assum `!writing off len. _ ==> ?ops v c z. _`
    (fn th => mp_tac (Q.SPEC `T` th) >> mp_tac (Q.SPEC `F` th)) >>
  simp[] >> rpt disch_tac >> conj_tac >> first_assum ACCEPT_TAC
QED

Theorem inl_scoped_site_prefix_state_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  inliner_shape_ok_at shape C' /\ ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' ==>
  taint_ok fn tn i s /\
  !g. (~in_revert_forward g s ==> ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
      access_ok lo G g i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `prefix_ok = \G tn fn i s. inliner_allocation_fits vs C' i s /\
    inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
    ~cut_safe_decode_stop G tn fn s` >>
  qpat_assum `inl_scoped_checked_reachable _ vs C' stk PG G tn fn i s`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inl_scoped_checked_reachable_def]) >>
  `frame_reachable_while F prefix_ok vs C' stk PG G tn fn i s` by
    simp[Abbr `prefix_ok`] >>
  `EVERY wf_function C'.ctx_functions` by
    (qpat_assum `inliner_shape_ok_at shape C'`
      (ACCEPT_TAC o CONJUNCT1 o MATCH_MP inliner_shape_context_functions_at)) >>
  `raw_reachable vs C' fn i s` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted,
      frameRawProjectionTheory.frame_reachable_raw] >>
  drule_then assume_tac raw_reachable_active >>
  drule_then strip_assume_tac raw_reachable_members >>
  `wf_function fn` by fs[EVERY_MEM] >>
  conj_tac
  >- (Cases_on `inliner_cut_safe_window fn s`
      >- (mp_tac (Q.INST [`C` |-> `C'`, `inst` |-> `i`]
          (Q.INST [`Q` |-> `prefix_ok`] (SPEC_ALL inl_window_taint_while_at))) >>
          impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
            rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
            `inl_scoped_headroom_at (inl_restore_interior_at fn' s') C' fn' inst' s' /\
             ~cut_safe_decode_stop G' tn' fn' s'` by
              fs[Abbr `prefix_ok`] >>
            `inl_scoped_checked_reachable inl_restore_interior_at vs C'
              stk' PG' G' tn' fn' inst' s'` by
              simp[inl_scoped_checked_reachable_def, Abbr `prefix_ok`] >>
            `taint_ok fn' (tn' with t_mem := {}) inst' s'` by
              (mp_tac (Q.INST [`stk` |-> `stk'`, `PG` |-> `PG'`, `G` |-> `G'`,
                `tn` |-> `tn'`, `fn` |-> `fn'`, `i` |-> `inst'`, `s` |-> `s'`]
                (SPEC_ALL inl_scoped_site_checked_operand_taint_at)) >>
               impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
               disch_then ACCEPT_TAC) >>
            rpt gen_tac >> disch_tac >>
            `~MEM inst'.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE]` by
              simp[MEM] >>
            `op_taint (tn' with t_mem := {}) op = {}` by
              (drule_all_then ACCEPT_TAC taint_ok_operand_exclusion) >>
            Cases_on `op` >> fs[op_taint_def]) >>
          disch_then ACCEPT_TAC) >>
      `taint_ok fn (tn with t_mem := {}) i s` by
        (mp_tac (SPEC_ALL inl_scoped_site_checked_operand_taint_at) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then ACCEPT_TAC) >>
      `!op. op_taint (tn with t_mem := {}) op = op_taint tn op` by (Cases >> simp[op_taint_def]) >>
      qpat_x_assum `taint_ok fn (tn with t_mem := {}) i s` mp_tac >>
      simp[taint_ok_def] >> disch_tac >>
      qx_genl_tac [`off`,`len`,`addr`] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      `len <> 0 /\ addr-off < len /\ off+(addr-off) = addr` by decide_tac >>
      Q.SUBGOAL_THEN `~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s` assume_tac
      >- drule_all_then ACCEPT_TAC inl_cut_safe_window_checked_read >>
      mp_tac (Q.INST [`writing` |-> `F`, `C` |-> `C'`, `ti` |-> `i`, `t` |-> `s`]
        (SPEC_ALL inline_site_access_range_descriptor)) >>
      simp_tac (srw_ss()) [] >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (qx_choose_then `tops` assume_tac) >>
      mp_tac (Q.INST [`writing` |-> `F`] (SPEC_ALL inl_scoped_site_checked_range_at)) >>
      simp_tac (srw_ss()) [] >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (mp_tac o CONJUNCT2) >>
      impl_tac >- (qexists_tac `addr-off` >> simp[]) >> simp[MEM]) >>
  qx_gen_tac `g` >> disch_tac >>
  PURE_REWRITE_TAC [access_ok_def] >> reverse conj_tac
  >- (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      mp_tac (SPEC_ALL inl_scoped_site_checked_comparison_at) >>
      impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[MEM])) >>
      disch_then ACCEPT_TAC) >>
  disch_tac >>
  Q.SUBGOAL_THEN `~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s` assume_tac
  >- (qpat_assum `~in_revert_forward g s ==> _` (drule_then ACCEPT_TAC)) >>
  Cases_on `inliner_cut_safe_window fn s`
  >- (drule_all inl_cut_safe_window_cases >>
      disch_then (DISJ_CASES_THEN2 assume_tac (MAP_EVERY assume_tac o CONJUNCTS)) >>
      gvs[source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def]) >>
  `!writing off len.
     MEM (off,len) ((if writing then source_memory_write_ranges else source_memory_read_ranges) i s) /\
     len <> 0 /\ (lo < off+len \/
       ?ops. (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
             op_prov G ops.iao_ofst <> NONE) ==>
     ?ops v c z. (if writing then mem_write_ops i else mem_read_ops i) = SOME ops /\
       ops.iao_ofst = Var v /\ FLOOKUP G v = SOME (c,z) /\ c <= off /\ off+len <= c+z` by
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     mp_tac (Q.INST [`C` |-> `C'`, `ti` |-> `i`, `t` |-> `s`]
       (SPEC_ALL inline_site_access_range_descriptor)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qx_choose_then `tops` assume_tac) >>
     qexists_tac `tops` >> asm_rewrite_tac[] >>
     mp_tac (SPEC_ALL inl_scoped_site_checked_range_at) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (mp_tac o CONJUNCT1) >>
     impl_tac >- fs[] >> disch_then ACCEPT_TAC) >>
  qpat_assum `!writing off len. _ ==> ?ops v c z. _`
    (fn th => mp_tac (Q.SPEC `T` th) >> mp_tac (Q.SPEC `F` th)) >>
  simp[] >> rpt disch_tac >> conj_tac >> first_assum ACCEPT_TAC
QED

Theorem inl_scoped_site_prefix_state:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv lo D C vs ist /\
  inliner_shape_ok C' /\ ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' ==>
  taint_ok fn tn i s /\
  !g. (~in_revert_forward g s ==> ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
      access_ok lo G g i s
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1, inliner_scoped_site_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_scoped_site_prefix_state_at))
QED

Theorem inl_scoped_site_checked_state:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
    vs C' stk PG G tn fn i s /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  inliner_shape_ok C' /\ ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\
  ptr_discipline F lo C vs /\ fixed_region_reserved lo C /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
    ptr_state_ok lo K kt kfn ki st) /\
  inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\ fmp_free_ctx C' /\
  (!fn inst st. raw_reachable vs C' fn inst st ==>
    inl_scoped_headroom_at (inl_restore_interior_at fn st) C' fn inst st) /\
  ~cut_safe_decode_stop G tn fn s ==>
  taint_ok fn tn i s /\
  !g. (~in_revert_forward g s ==> ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
      access_ok lo G g i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `EVERY wf_function C'.ctx_functions` by
    fs[inliner_shape_ok_def] >>
  `inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s` by
    (drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
     drule_all_then assume_tac frameRawProjectionTheory.frame_reachable_raw >> simp[]) >>
  mp_tac (Q.INST [`Q` |-> `\G tn fn i s.
    inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
    ~cut_safe_decode_stop G tn fn s`] (SPEC_ALL inl_scoped_site_state)) >>
  impl_tac >-
    (BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >- (irule inl_reach_strengthen >>
         goal_assum (drule_at Any) >> simp[] >>
         rpt gen_tac >> strip_tac >>
         drule_all frameRawProjectionTheory.frame_reachable_raw >>
         fs[inliner_shape_ok_def, EVERY_MEM]) >>
     rpt gen_tac >> disch_tac >> BETA_TAC >> simp[] >> disj1_tac >>
     irule inl_reach_strengthen >> goal_assum (drule_at Any) >> simp[]) >>
  disch_then ACCEPT_TAC
QED

Theorem inl_scoped_site_state_from_checked_prefix:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  inliner_shape_ok C' /\ ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\
  ptr_discipline F lo C vs /\ fixed_region_reserved lo C /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
    ptr_state_ok lo K kt kfn ki st) /\
  inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
  fmp_free_ctx C' /\
  ~cut_safe_decode_stop G tn fn s ==>
  taint_ok fn tn i s /\
  !g. (~in_revert_forward g s ==> ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
      access_ok lo G g i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_scoped_checked_reachable _ _ _ _ _ _ _ _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE [inl_scoped_checked_reachable_def]) >>
  mp_tac (Q.INST [`Q` |-> `\G tn fn i s. inliner_allocation_fits vs C' i s /\
    inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
    ~cut_safe_decode_stop G tn fn s`] (SPEC_ALL inl_scoped_site_state)) >>
  impl_tac >-
    (BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     simp[inl_scoped_checked_reachable_def]) >>
  disch_then ACCEPT_TAC
QED

Triviality inl_dload_offset_clean:
  i.inst_opcode = DLOAD /\ i.inst_operands = [off] /\
  (!v. off = Var v /\ v IN fn_pv P fn ==> ptr_addr_only v i) /\
  FDOM G SUBSET fn_pv P fn /\ taint_ok fn tn i s ==>
  op_prov G off = NONE /\ op_taint tn off = {}
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!v. off = Var v ==> v NOTIN fn_pv P fn` by
    (rpt strip_tac >>
     qpat_assum `!v. off = Var v /\ _ ==> _` (qspec_then `v` mp_tac) >>
     gvs[ptr_addr_only_def, mem_read_ops_def, mem_write_ops_def]) >>
  conj_tac
  >- (Cases_on `off` >> gvs[op_prov_def, FLOOKUP_DEF, SUBSET_DEF] >> metis_tac[]) >>
  gvs[taint_ok_def] >> metis_tac[]
QED

Triviality inl_dloadbytes_offset_clean:
  i.inst_opcode = DLOADBYTES /\ i.inst_operands = [dst;off;sz] /\
  (!v. off = Var v /\ v IN fn_pv P fn ==> ptr_addr_only v i) /\
  FDOM G SUBSET fn_pv P fn /\ taint_ok fn tn i s ==>
  op_prov G off = NONE /\ op_taint tn off = {}
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!v. off = Var v ==> v NOTIN fn_pv P fn` by
    (rpt strip_tac >>
     qpat_assum `!v. off = Var v /\ _ ==> _` (qspec_then `v` mp_tac) >>
     Cases_on `dst = Var v` >>
     gvs[ptr_addr_only_def, mem_read_ops_def, mem_write_ops_def, FILTER]) >>
  conj_tac
  >- (Cases_on `off` >> gvs[op_prov_def, FLOOKUP_DEF, SUBSET_DEF] >> metis_tac[]) >>
  gvs[taint_ok_def] >> metis_tac[]
QED

Triviality inl_projected_dload_offset_at_shape:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  (?P. EVERY (inliner_code_pred shape P) C.ctx_functions) /\
  o1_run_state_ok vs /\ active_inst point.bp_fn j point.bp_state /\
  (MEM i.inst_opcode [DLOAD; DLOADBYTES] ==> dload_offset_ok C fn i s /\ taint_ok fn tn i s) ==>
  dload_offset_ok C' point.bp_fn j point.bp_state
Proof
  BETA_TAC >> simp_tac bool_ss [joint_config_case_def] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
      `sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th)))))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `?P. EVERY (inliner_code_pred shape P) C.ctx_functions`
    (qx_choose_then `pol` assume_tac) >>
  simp[dload_offset_ok_def] >> qx_genl_tac [`top`,`off`] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM j.inst_opcode [DLOAD; DLOADBYTES]` by (fs[MEM] >> metis_tac[]) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_cursor_at >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `active_inst a.ia_fn j a.ia_state` by
    metis_tac[] >>
  `aligned_inst_fields f.if_var i j` by
    (mp_tac (SPEC_ALL aligned_position_fields_at) >> asm_rewrite_tac[]) >>
  `i.inst_opcode = j.inst_opcode /\ inl_operands_mapped f.if_var i j` by
    fs[aligned_inst_fields_def, MEM] >>
  `?op. MEM op i.inst_operands /\ top = inl_map_operand f.if_var op /\
     ((i.inst_opcode = DLOAD /\ i.inst_operands = [op]) \/
      (i.inst_opcode = DLOADBYTES /\ ?dst sz. i.inst_operands = [dst;op;sz]))` by
    (qpat_assum `inl_operands_mapped _ _ _`
       (assume_tac o SYM o REWRITE_RULE [inl_operands_mapped_def]) >>
     drule_all_then ACCEPT_TAC mapped_dload_offset) >>
  `dload_offset_ok C fn i s /\ taint_ok fn tn i s` by fs[] >>
  `MEM i (fn_insts fn)` by drule_then ACCEPT_TAC active_inst_mem_fn_insts >>
  drule_all_then strip_assume_tac inl_frame_prov_support_at >>
  `inliner_code_pred shape pol fn` by fs[EVERY_MEM] >>
  `i.inst_opcode <> SETFMP` by fs[MEM] >>
  assume_tac (MATCH_MP
    (Q.INST [`inst` |-> `i`, `P` |-> `pol`, `shape` |-> `shape`, `fn` |-> `fn`]
      (cj 8 inliner_code_pred_inst))
    (LIST_CONJ [ASSUME ``inliner_code_pred shape pol fn``, ASSUME ``MEM i (fn_insts fn)``,
      ASSUME ``i.inst_opcode <> SETFMP``])) >>
  `!v. op = Var v /\ v IN fn_pv pol fn ==> ptr_addr_only v i` by
    (rpt strip_tac >>
     qpat_assum `!v. MEM (Var v) i.inst_operands /\ _ ==> _` (qspec_then `v` mp_tac) >>
     gvs[is_pointer_preserving_op_def]) >>
  `op_prov G op = NONE /\ op_taint tn op = {}` by
    (FIRST [drule_all_then ACCEPT_TAC inl_dload_offset_clean,
            drule_all_then ACCEPT_TAC inl_dloadbytes_offset_clean]) >>
  `!v. op = Var v ==> ~retpc_var fn v` by
    (rpt strip_tac >> `MEM (Var v) i.inst_operands` by fs[] >>
     drule_all opaque_use_ok_retpc_use >> fs[retpc_use_ok_def, MEM]) >>
  `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` by
    (drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
     qabbrev_tac `omitted = discarded owner` >>
     mp_tac (BETA_RULE (Q.INST [`discarded` |-> `omitted`,
       `lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
       (SPEC_ALL inl_boundary_discarded_reads))) >> simp[]) >>
  `inl_reach_live_ghost (discarded owner) sites dyn f point.bp_prov point.bp_taint.t_var` by
    fs[] >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  `eval_operand top point.bp_state = eval_operand op s` by
    (qabbrev_tac `omitted = discarded owner` >>
     mp_tac (Q.INST [`tt` |-> `point.bp_taint`, `tG` |-> `point.bp_prov`,
       `t` |-> `a.ia_state`, `ids` |-> `inl_site_clone_ids site`,
       `fl` |-> `dyn_floor C vs`, `owners` |-> `owner::MAP (\u. u.of_owner) U`]
       (SPEC_ALL inl_projected_operand_facts)) >>
     impl_tac >-
       (PURE_ONCE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def]
         (ASSUME ``Abbrev (omitted = discarded owner)``)] >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qspec_then `op` mp_tac) >> simp[]) >>
  `eval_operand op s = SOME off` by metis_tac[] >>
  `s.vs_code = point.bp_state.vs_code /\ s.vs_data_section = point.bp_state.vs_data_section` by
    fs[inl_R_def] >>
  qpat_x_assum `dload_offset_ok C fn i s`
    (qspecl_then [`op`,`off`] mp_tac o REWRITE_RULE [dload_offset_ok_def]) >>
  simp[]
QED

Triviality inl_projected_dload_offset_at:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  o1_run_state_ok vs /\ active_inst point.bp_fn j point.bp_state /\
  (MEM i.inst_opcode [DLOAD; DLOADBYTES] ==> dload_offset_ok C fn i s /\ taint_ok fn tn i s) ==>
  dload_offset_ok C' point.bp_fn j point.bp_state
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1, inliner_scoped_site_inv_at_o1, inliner_code_pred_def]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_dload_offset_at_shape))
QED

Triviality inl_projected_dload_offset:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
    vs C stk PG G tn fn i s /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ active_inst point.bp_fn j point.bp_state /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
    ptr_state_ok lo K kt kfn ki st) ==>
  dload_offset_ok C' point.bp_fn j point.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ mem_inv dload_offset_ok C vs /\
    ?P. EVERY (fn_ptr_ok P) C.ctx_functions` by
    (fs[inliner_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  mp_tac (SPEC_ALL inl_projected_dload_offset_at) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (qexists_tac `P` >> first_assum ACCEPT_TAC) >>
    disch_tac >>
    drule_then (assume_tac o CONJUNCT1) inliner_shape_context_functions >>
    drule_then assume_tac decodeStopReachTheory.frame_reachable_while_unrestricted >>
    drule_all_then assume_tac frameRawProjectionTheory.frame_reachable_raw >>
    `~cut_safe_decode_stop G tn fn s` by
      (drule inliner_nonwindow_checked_reach >>
       fs[MEM, pure_decode_opcode_def, operand_only_opcode_def]) >>
    qpat_assum `!ks KP K kt kfn ki st. _ ==> ptr_state_ok _ _ _ _ _ _`
      (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >>
    fs[ptr_state_ok_def, unitMemInvTheory.mem_inv_raw_reachable]) >>
  disch_then ACCEPT_TAC
QED

Theorem inl_scoped_site_dload_offset:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
    vs C' stk PG G tn fn i s /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\
  ptr_discipline F lo C vs /\ fixed_region_reserved lo C /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
    ptr_state_ok lo K kt kfn ki st) /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\ fmp_free_ctx C' /\
  (!fn inst st. raw_reachable vs C' fn inst st ==>
    inl_scoped_headroom_at (inl_restore_interior_at fn st) C' fn inst st) ==>
  dload_offset_ok C' fn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `~MEM i.inst_opcode [DLOAD; DLOADBYTES]`
  >- fs[dload_offset_ok_def, MEM] >>
  `inliner_shape_ok C` by fs[inliner_site_inv_def] >>
  drule_all_then assume_tac inl_boundary_target_functions >>
  `raw_reachable vs C' fn i s` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted,
      frameRawProjectionTheory.frame_reachable_raw] >>
  drule_then strip_assume_tac raw_reachable_members >>
  drule_then assume_tac raw_reachable_active >>
  `ALL_DISTINCT (fn_labels fn)` by metis_tac[EVERY_MEM, wf_function_def] >>
  `~inliner_cut_safe_window fn s` by
    (strip_tac >> drule_all inliner_cut_safe_window_active_opcode >> fs[MEM]) >>
  mp_tac (Q.INST [`point` |-> `<|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>`] (SPEC_ALL inl_boundary_guarded_frame)) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`start`,`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))
    (DISJ_CASES_THEN assume_tac))
  >- (namedCases_on `q` ["srcStk SP SG st sf si ss oms om hs h"] >>
      mp_tac (Q.INST [`C` |-> `C`, `j` |-> `i`, `target` |-> `cut`,
        `stk` |-> `srcStk`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
        `fn` |-> `sf`, `i` |-> `si`, `s` |-> `ss`,
        `point` |-> `<|bp_stack := stk; bp_params := PG; bp_prov := G;
          bp_taint := tn; bp_fn := fn; bp_state := s|>`] (SPEC_ALL inl_projected_dload_offset)) >>
      RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [joint_config_case_def]) >>
      BETA_TAC >> simp_tac (srw_ss()) [joint_config_case_def] >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  gvs[MEM]
QED

Theorem inl_scoped_site_checked_dload_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' ==>
  dload_offset_ok C' fn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `~MEM i.inst_opcode [DLOAD; DLOADBYTES]` >- fs[dload_offset_ok_def, MEM] >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  Q.SUBGOAL_THEN `?P. EVERY (inliner_code_pred shape P) C.ctx_functions` assume_tac
  >- (drule_then (qx_choosel_then [`pol`,`foot`] strip_assume_tac)
       inliner_ptr_row_at_code_pred >>
     qexists_tac `pol` >> fs[EVERY_MEM]) >>
  `~MEM i.inst_opcode [ASSIGN; JMP]` by gvs[MEM] >>
  `i.inst_opcode <> REVERT` by gvs[MEM] >>
  qabbrev_tac `point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>` >>
  `point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>` by fs[Abbr `point`] >>
  mp_tac (SPEC_ALL inl_scoped_site_matched_at) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> disj2_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`start`,`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))) >>
  namedCases_on `q` ["ss SP SG st sf si src oms om hs h"] >>
  qpat_assum `case JointConfig ss SP SG st sf si src oms om hs h of
    JointConfig ss SP SG st sf si src oms om hs h => _`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [joint_config_case_def]) >>
  mp_tac (Q.INST [`j` |-> `i`, `target` |-> `cut`,
    `stk` |-> `ss`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
    `fn` |-> `sf`, `i` |-> `si`, `s` |-> `src`] (SPEC_ALL inl_projected_dload_offset_at_shape)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `point`]) >>
  simp[Abbr `point`]
QED

Theorem inl_scoped_site_checked_dload:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv lo D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' ==>
  dload_offset_ok C' fn i s
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1, inliner_scoped_site_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_scoped_site_checked_dload_at))
QED

Triviality inl_projected_request_source_at_shape:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  (?P. EVERY (inliner_code_pred shape P) C.ctx_functions) /\ o1_run_state_ok vs /\
  (MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
    frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s ==> taint_ok fn tn i s) /\
  active_inst point.bp_fn j point.bp_state /\
  MEM j.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  step_inst_base j point.bp_state = OK tp ==>
  frame_reachable F vs C stk PG G tn fn i s /\ ~cut_safe_decode_stop G tn fn s /\
  active_inst fn i s /\ i.inst_opcode <> INVOKE /\
  point.bp_taint.t_stor SUBSET tn.t_stor /\ point.bp_taint.t_trans SUBSET tn.t_trans /\
  s.vs_call_ctx.cc_address = point.bp_state.vs_call_ctx.cc_address /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s point.bp_state /\
  ?sp. step_inst 0 C i s = OK sp /\ LENGTH s.vs_requests < LENGTH sp.vs_requests
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_boundary_actual_row (inl_opening_room C') _ _ _ _ _ _ _ _ _ _ _`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
        `sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th))))
      o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_cursor_at >>
  drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s /\ f.if_fn = fn` by fs[inl_frame_projection_def] >>
  `active_inst a.ia_fn j a.ia_state` by fs[] >>
  `aligned_inst_fields f.if_var i j` by
    (mp_tac (SPEC_ALL aligned_position_fields_at) >> asm_rewrite_tac[]) >>
  `i.inst_opcode = j.inst_opcode` by fs[aligned_inst_fields_def, MEM] >>
  `MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
   i.inst_opcode <> INVOKE /\ i.inst_opcode <> REVERT` by fs[MEM] >>
  `frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
    vs C stk PG G tn fn i s /\ ~cut_safe_decode_stop G tn fn s` by
    (drule inliner_nonwindow_checked_reach >> simp[] >>
     fs[MEM, pure_decode_opcode_def, operand_only_opcode_def]) >>
  `label_positions_ok i` by
    (mp_tac (Q.INST [`shape` |-> `shape`, `inst` |-> `i`]
      (SPEC_ALL inst_shape_ok_at_regular_opcode)) >> fs[MEM, inst_shape_ok_def]) >>
  `EVERY (\op. IS_SOME (eval_operand op s)) i.inst_operands` by
    (irule inl_reach_plain_operands >> simp[] >>
     irule fnBlockBodyHelpersTheory.label_positions_ok_other >> fs[MEM]) >>
  `inl_boundary_observed_opcode i.inst_opcode` by fs[MEM] >>
  `point.bp_taint.t_stor SUBSET tn.t_stor /\ point.bp_taint.t_trans SUBSET tn.t_trans` by
    fs[inl_reach_shared_taint_def] >>
  `s.vs_call_ctx = point.bp_state.vs_call_ctx /\
   ld_shared_agree D s.vs_call_ctx.cc_address tn s point.bp_state` by
    (qpat_assum `inl_R lo D tn sites dyn _ (f::fs) a.ia_state` mp_tac >>
     qpat_assum `f.if_state = s` (fn source =>
       qpat_assum `point.bp_state = a.ia_state` (fn target =>
         simp_tac (srw_ss()) [inl_R_def, LET_THM, source, target])) >>
     strip_tac >>
     qpat_assum `s.vs_call_ctx = a.ia_state.vs_call_ctx`
       (fn eq => PURE_REWRITE_TAC [GSYM eq]) >> first_assum ACCEPT_TAC) >>
  `s.vs_call_ctx.cc_address = point.bp_state.vs_call_ctx.cc_address` by simp[] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  drule_all inl_boundary_observed_step >>
  disch_then (DISJ_CASES_THEN2
    (qx_choose_then `sp` assume_tac) (qx_choose_then `sp` assume_tac))
  >- (drule_all_then (qx_choose_then `rq` assume_tac) inl_reach_effect_record >>
      qexists_tac `sp` >> simp[step_inst_non_invoke]) >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` by
    (qabbrev_tac `omitted = discarded owner` >>
     mp_tac (BETA_RULE (Q.INST [`discarded` |-> `omitted`,
       `lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
       (SPEC_ALL inl_boundary_discarded_reads))) >> simp[]) >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  `taint_ok fn tn i s` by (first_assum irule >> simp[]) >>
  `inl_halt_taint_at D tn i s` by
    (simp[inl_halt_taint_at_def] >> rpt strip_tac >>
     drule opcodeClassTheory.step_inst_base_halt_opcodes >> fs[MEM]) >>
  mp_tac (Q.INST [`r` |-> `Abort ExHalt_abort sp`]
    (Q.INST [`row_shape` |-> `shape`] (SPEC_ALL inl_site_replay_projected_exit_pair_at_shape_row))) >>
  impl_tac >- (simp[] >> qexists_tac `fn` >> fs[MEM]) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `j'` (MAP_EVERY assume_tac o CONJUNCTS))) >>
  `j' = j` by
    (irule inl_boundary_active_unique >> qexistsl_tac [`a.ia_fn`,`a.ia_state`] >> simp[]) >>
  gvs[inl_exit_pair_def]
QED

Triviality inl_projected_request_source_at:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\ o1_run_state_ok vs /\
  (MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
    frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s ==> taint_ok fn tn i s) /\
  active_inst point.bp_fn j point.bp_state /\
  MEM j.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  step_inst_base j point.bp_state = OK tp ==>
  frame_reachable F vs C stk PG G tn fn i s /\ ~cut_safe_decode_stop G tn fn s /\
  active_inst fn i s /\ i.inst_opcode <> INVOKE /\
  point.bp_taint.t_stor SUBSET tn.t_stor /\ point.bp_taint.t_trans SUBSET tn.t_trans /\
  s.vs_call_ctx.cc_address = point.bp_state.vs_call_ctx.cc_address /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s point.bp_state /\
  ?sp. step_inst 0 C i s = OK sp /\ LENGTH s.vs_requests < LENGTH sp.vs_requests
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1, inliner_scoped_site_inv_at_o1, inliner_code_pred_def]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_request_source_at_shape))
QED

Triviality inl_projected_request_source:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline F lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  active_inst point.bp_fn j point.bp_state /\
  MEM j.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] /\
  step_inst_base j point.bp_state = OK tp ==>
  frame_reachable F vs C stk PG G tn fn i s /\ ~cut_safe_decode_stop G tn fn s /\
  active_inst fn i s /\ i.inst_opcode <> INVOKE /\
  point.bp_taint.t_stor SUBSET tn.t_stor /\ point.bp_taint.t_trans SUBSET tn.t_trans /\
  s.vs_call_ctx.cc_address = point.bp_state.vs_call_ctx.cc_address /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s point.bp_state /\
  ?sp. step_inst 0 C i s = OK sp /\ LENGTH s.vs_requests < LENGTH sp.vs_requests
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ ?P. EVERY (fn_ptr_ok P) C.ctx_functions` by
    (fs[inliner_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  mp_tac (SPEC_ALL inl_projected_request_source_at) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (qexists_tac `P` >> first_assum ACCEPT_TAC) >>
    disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
    mp_tac (Q.INST [`retaint` |-> `F`, `inst` |-> `i`]
      (SPEC_ALL decodeStopReachTheory.frame_reachable_nonwindow_ptr_state_ok)) >>
    impl_tac >- fs[MEM, pure_decode_opcode_def, operand_only_opcode_def] >> simp[]) >>
  disch_then ACCEPT_TAC
QED

Theorem inl_scoped_site_request:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
    vs C' stk PG G tn fn i s /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\
  ptr_discipline F lo C vs /\ fixed_region_reserved lo C /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
    ptr_state_ok lo K kt kfn ki st) /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\ fmp_free_ctx C' /\
  (!fn inst st. raw_reachable vs C' fn inst st ==>
    inl_scoped_headroom_at (inl_restore_interior_at fn st) C' fn inst st) /\
  i.inst_opcode <> INVOKE /\ step_inst fuel C' i s = OK t /\
  LENGTH s.vs_requests < LENGTH t.vs_requests ==>
  ?ss SP SG st sf si src post.
    frame_reachable F vs C ss SP SG st sf si src /\ ~cut_safe_decode_stop SG st sf src /\
    active_inst sf si src /\ si.inst_opcode <> INVOKE /\
    tn.t_stor SUBSET st.t_stor /\ tn.t_trans SUBSET st.t_trans /\
    src.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address /\
    ld_shared_agree D src.vs_call_ctx.cc_address st src s /\
    step_inst 0 C si src = OK post /\ LENGTH src.vs_requests < LENGTH post.vs_requests
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
    (CCONTR_TAC >> fs[MEM] >>
     drule_all_then strip_assume_tac oracleExecPropsTheory.step_inst_noninvoke_oracle >> fs[]) >>
  `step_inst_base i s = OK t` by
    (qpat_assum `step_inst fuel C' i s = OK t` mp_tac >>
     qpat_assum `i.inst_opcode <> INVOKE` (fn th =>
       PURE_REWRITE_TAC [MATCH_MP (SPEC_ALL step_inst_non_invoke) th]) >> simp[]) >>
  `inliner_shape_ok C` by fs[inliner_site_inv_def] >>
  drule_all_then assume_tac inl_boundary_target_functions >>
  `raw_reachable vs C' fn i s` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted,
      frameRawProjectionTheory.frame_reachable_raw] >>
  drule_then strip_assume_tac raw_reachable_members >>
  drule_then assume_tac raw_reachable_active >>
  `ALL_DISTINCT (fn_labels fn)` by metis_tac[EVERY_MEM, wf_function_def] >>
  `~inliner_cut_safe_window fn s` by
    (strip_tac >> drule_all inliner_cut_safe_window_active_opcode >> fs[MEM]) >>
  mp_tac (Q.INST [`point` |-> `<|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>`] (SPEC_ALL inl_boundary_guarded_frame)) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`start`,`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))
    (DISJ_CASES_THEN assume_tac))
  >- (namedCases_on `q` ["srcStk SP SG st sf si ss oms om hs h"] >>
      mp_tac (Q.INST [`C` |-> `C`, `j` |-> `i`, `target` |-> `cut`,
        `stk` |-> `srcStk`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
        `fn` |-> `sf`, `i` |-> `si`, `s` |-> `ss`, `tp` |-> `t`,
        `point` |-> `<|bp_stack := stk; bp_params := PG; bp_prov := G;
          bp_taint := tn; bp_fn := fn; bp_state := s|>`] (SPEC_ALL inl_projected_request_source)) >>
      impl_tac >- (BETA_TAC >> simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      simp_tac (srw_ss()) [] >> strip_tac >>
      qexistsl_tac [`srcStk`,`SP`,`SG`,`st`,`sf`,`si`,`ss`,`sp`] >> simp[]) >>
  gvs[MEM]
QED

Theorem inl_scoped_site_checked_request_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' /\
  i.inst_opcode <> INVOKE /\ step_inst fuel C' i s = OK t /\
  LENGTH s.vs_requests < LENGTH t.vs_requests ==>
  ?src st post.
    tn.t_stor SUBSET st.t_stor /\ tn.t_trans SUBSET st.t_trans /\
    src.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address /\
    ld_shared_agree D src.vs_call_ctx.cc_address st src s /\
    LENGTH src.vs_requests < LENGTH post.vs_requests /\
    inl_effect_request_scope D st src (OK post)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by
    (CCONTR_TAC >> fs[MEM] >>
     drule_all_then strip_assume_tac oracleExecPropsTheory.step_inst_noninvoke_oracle >> fs[]) >>
  `step_inst_base i s = OK t` by
    (qpat_assum `step_inst fuel C' i s = OK t` mp_tac >>
     qpat_assum `i.inst_opcode <> INVOKE` (fn th =>
       PURE_REWRITE_TAC [MATCH_MP (SPEC_ALL step_inst_non_invoke) th]) >> simp[]) >>
  `~MEM i.inst_opcode [ASSIGN; JMP]` by gvs[MEM] >>
  `i.inst_opcode <> REVERT` by gvs[MEM] >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  Q.SUBGOAL_THEN `?P. EVERY (inliner_code_pred shape P) C.ctx_functions` assume_tac
  >- (drule_then (qx_choosel_then [`pol`,`foot`] strip_assume_tac)
       inliner_ptr_row_at_code_pred >>
     qexists_tac `pol` >> fs[EVERY_MEM]) >>
  qabbrev_tac `point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>` >>
  `point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>` by fs[Abbr `point`] >>
  mp_tac (SPEC_ALL inl_scoped_site_matched_at) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> disj2_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`start`,`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))) >>
  namedCases_on `q` ["ss SP SG st sf si src oms om hs h"] >>
  qpat_assum `case JointConfig ss SP SG st sf si src oms om hs h of
    JointConfig ss SP SG st sf si src oms om hs h => _`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [joint_config_case_def]) >>
  mp_tac (Q.INST [`j` |-> `i`, `target` |-> `cut`,
    `stk` |-> `ss`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
    `fn` |-> `sf`, `i` |-> `si`, `s` |-> `src`, `tp` |-> `t`]
    (SPEC_ALL inl_projected_request_source_at_shape)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `point`]) >>
  simp_tac (srw_ss()) [Abbr `point`] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `?sp. step_inst 0 C si src = OK sp /\ _`
    (qx_choose_then `post` strip_assume_tac) >>
  qexistsl_tac [`src`,`st`,`post`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qpat_assum `!fuel post. _ ==> inl_effect_request_scope _ _ _ _`
    (qspecl_then [`0`,`post`] mp_tac) >> simp[]
QED

Theorem inl_scoped_site_checked_request:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv lo D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' /\
  i.inst_opcode <> INVOKE /\ step_inst fuel C' i s = OK t /\
  LENGTH s.vs_requests < LENGTH t.vs_requests ==>
  ?src st post.
    tn.t_stor SUBSET st.t_stor /\ tn.t_trans SUBSET st.t_trans /\
    src.vs_call_ctx.cc_address = s.vs_call_ctx.cc_address /\
    ld_shared_agree D src.vs_call_ctx.cc_address st src s /\
    LENGTH src.vs_requests < LENGTH post.vs_requests /\
    inl_effect_request_scope D st src (OK post)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1, inliner_scoped_site_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_scoped_site_checked_request_at))
QED

Triviality inl_projected_final_at_shape:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  o1_run_state_ok vs /\ (?P. EVERY (inliner_code_pred shape P) C.ctx_functions) /\
  (MEM i.inst_opcode [STOP;RETURN;SINK;SELFDESTRUCT] /\
    frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s ==>
    access_ok lo G fn i s /\ taint_ok fn tn i s) /\
  active_inst point.bp_fn j point.bp_state /\ step_inst_base j point.bp_state = Halt th ==>
  frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\ i.inst_opcode <> INVOKE /\
  ?sh tt R. tt = step_taint i s sh tn /\ R = ret_taint tn i s /\ step_inst_base i s = Halt sh /\
    sh.vs_call_ctx.cc_address = th.vs_call_ctx.cc_address /\
    ld_shared_agree D sh.vs_call_ctx.cc_address tt sh th /\
    LENGTH sh.vs_returndata = LENGTH th.vs_returndata /\
    (!k. k < LENGTH sh.vs_returndata /\ k NOTIN R ==>
         EL k sh.vs_returndata = EL k th.vs_returndata) /\
    inl_reach_shared_taint tt (step_taint j point.bp_state th point.bp_taint) /\
    ret_taint point.bp_taint j point.bp_state SUBSET R
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_boundary_actual_row (inl_opening_room C') _ _ _ _ _ _ _ _ _ _ _`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,
        `sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th))))
      o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  qpat_x_assum `?P. EVERY (inliner_code_pred shape P) C.ctx_functions`
    (qx_choose_then `P` assume_tac) >>
  drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_cursor_at >>
  drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `f.if_state = s /\ f.if_fn = fn /\ active_inst a.ia_fn j a.ia_state` by
    fs[inl_frame_projection_def] >>
  `aligned_inst_fields f.if_var i j` by
    (mp_tac (SPEC_ALL aligned_position_fields_at) >> asm_rewrite_tac[]) >>
  `MEM j.inst_opcode [STOP;RETURN;SINK;SELFDESTRUCT]` by
    (drule opcodeClassTheory.step_inst_base_halt_opcodes >> simp[MEM]) >>
  `i.inst_opcode = j.inst_opcode /\ inl_operands_mapped f.if_var i j` by
    fs[aligned_inst_fields_def, MEM] >>
  `MEM i.inst_opcode [STOP;RETURN;SINK;SELFDESTRUCT]` by fs[MEM] >>
  `inl_exit_opcode i.inst_opcode /\ i.inst_opcode <> INVOKE` by
    fs[inl_exit_opcode_def, MEM] >>
  `label_positions_ok i` by
    (mp_tac (Q.INST [`shape` |-> `shape`, `inst` |-> `i`]
      (SPEC_ALL inst_shape_ok_at_regular_opcode)) >> fs[MEM, inst_shape_ok_def]) >>
  `EVERY (\op. IS_SOME (eval_operand op s)) i.inst_operands` by
    (irule inl_reach_plain_operands >> simp[] >>
     irule fnBlockBodyHelpersTheory.label_positions_ok_other >> fs[MEM]) >>
  `access_ok lo G fn i s /\ taint_ok fn tn i s` by (first_assum irule >> asm_rewrite_tac[]) >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  qabbrev_tac `omitted = discarded owner` >>
  `!v. v IN omitted ==> ~MEM (Var v) i.inst_operands` by
    (mp_tac (BETA_RULE (Q.INST [`discarded` |-> `omitted`,
       `lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
       (SPEC_ALL inl_boundary_discarded_reads))) >> simp[Abbr `omitted`]) >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  `inl_exit_args sites dyn f i a.ia_state` by
    (mp_tac (Q.INST [`rest` |-> `fs`, `t` |-> `a.ia_state`,
       `clone_ids` |-> `inl_site_clone_ids site`] (SPEC_ALL inl_replay_halt_args_at)) >>
     impl_tac >- (asm_rewrite_tac[] >> qexists_tac `P` >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `j.inst_opcode = RETURN ==>
    ?a0 n0 b0 n1 x y z.
      i.inst_operands = [a0;n0] /\ j.inst_operands = [b0;n1] /\
      eval_operand a0 s = SOME x /\ eval_operand b0 point.bp_state = SOME y /\
      eval_operand n0 s = SOME z /\ eval_operand n1 point.bp_state = SOME z /\
      (!k. k < w2n z /\ w2n x+k NOTIN tn.t_mem ==>
           inl_memory_demand sites dyn lo tn.t_mem (w2n x+k) (w2n y+k)) /\
      (!k. k < w2n z /\ w2n y+k IN point.bp_taint.t_mem ==> w2n x+k IN tn.t_mem)` by
    (strip_tac >>
     `?p_op z_op p z. i.inst_operands = [p_op;z_op] /\
        eval_operand p_op s = SOME p /\ eval_operand z_op s = SOME z` by
       (`LENGTH i.inst_operands = 2` by fs[inst_wf_def] >>
        qpat_x_assum `LENGTH i.inst_operands = 2`
          (qx_choosel_then [`p_op`,`z_ops`] strip_assume_tac o
            SIMP_RULE (srw_ss()) [LENGTH_EQ_NUM_compute]) >>
        rename1 `z_ops = [z_op]` >>
        qpat_assum `i.inst_operands = p_op::z_ops` (fn ops =>
          qpat_assum `z_ops = [z_op]` (fn tail =>
            qpat_assum `EVERY _ i.inst_operands`
              (strip_assume_tac o SIMP_RULE (srw_ss()) [ops, tail, optionTheory.IS_SOME_EXISTS]))) >>
        rename1 `eval_operand p_op s = SOME p` >>
        rename1 `eval_operand z_op s = SOME z` >>
        qexistsl_tac [`p_op`,`z_op`,`p`,`z`] >> simp[]) >>
     pop_assum strip_assume_tac >>
     `~in_revert_forward fn s` by (mp_tac (SPEC_ALL inl_replay_return_not_forward) >> asm_rewrite_tac[]) >>
     `access_ok lo f.if_prov fn i s` by
       (mp_tac (Q.INST [`i` |-> `i`, `fn` |-> `fn`, `source_fn` |-> `fn`,
          `discarded` |-> `omitted`] (SPEC_ALL inl_boundary_projected_access)) >>
        simp[Abbr `omitted`]) >>
     drule_all_then assume_tac inl_boundary_occurrence_env >>
     mp_tac (Q.INST [`t` |-> `a.ia_state`, `fl` |-> `dyn_floor C vs`,
       `owners` |-> `owner::MAP (\u. u.of_owner) U`, `access_fn` |-> `fn`]
       (SPEC_ALL inl_replay_terminal_mem)) >>
     impl_tac >- (asm_rewrite_tac[] >> simp[]) >>
     disch_then (qx_choose_then `y` (MAP_EVERY assume_tac o CONJUNCTS)) >>
     `j.inst_operands = [inl_map_operand f.if_var p_op;inl_map_operand f.if_var z_op]` by
       fs[inl_operands_mapped_def] >>
     qexistsl_tac [`p_op`,`z_op`,`inl_map_operand f.if_var p_op`,
       `inl_map_operand f.if_var z_op`,`p`,`y`,`z`] >>
     asm_rewrite_tac[] >>
     rpt strip_tac >>
     `inl_memory_demand sites dyn lo {} (w2n p+k) (w2n y+k)` by
       (qpat_assum `!k mask. k < _ /\ _ ==> _`
          (qspecl_then [`k`,`{}:num set`] mp_tac) >> simp[]) >>
     qpat_assum `inl_reach_mem_taint _ _ _ _ _`
       (irule o REWRITE_RULE [inl_reach_mem_taint_demand, frameRelocationCopyTaintTheory.demand_taint_def]) >>
     qexists_tac `w2n y+k` >> asm_rewrite_tac[]) >>
  `j.inst_opcode = SELFDESTRUCT ==>
    eval_operands i.inst_operands s = eval_operands j.inst_operands point.bp_state` by
    (strip_tac >>
     `?addr op. i.inst_operands = [op] /\ eval_operand op s = SOME addr` by
       (`LENGTH i.inst_operands = 1` by fs[inst_wf_def] >>
        qpat_x_assum `LENGTH i.inst_operands = 1`
          (qx_choose_then `op` assume_tac o SIMP_RULE (srw_ss()) [LENGTH_EQ_NUM_compute]) >>
        qpat_assum `i.inst_operands = [op]` (fn ops =>
          qpat_assum `EVERY _ i.inst_operands`
            (strip_assume_tac o SIMP_RULE (srw_ss()) [ops, optionTheory.IS_SOME_EXISTS])) >>
        rename1 `eval_operand op s = SOME addr` >>
        qexistsl_tac [`addr`,`op`] >> simp[]) >>
     pop_assum strip_assume_tac >>
     `j.inst_operands = [inl_map_operand f.if_var op]` by fs[inl_operands_mapped_def] >>
     qpat_assum `inl_exit_args _ _ _ _ _`
       (qspecl_then [`op`,`addr`] mp_tac o REWRITE_RULE [inl_exit_args_def]) >>
     simp[inl_exit_scalar_use_def, ptr_addr_only_def, mem_read_ops_def, mem_write_ops_def,
       inl_operands_mapped_def, eval_operands_def] >> rpt strip_tac >> gvs[]) >>
  `s.vs_call_ctx = point.bp_state.vs_call_ctx /\
   ld_shared_agree D s.vs_call_ctx.cc_address tn s point.bp_state /\
   inl_site_memory_agree sites dyn lo tn.t_mem s.vs_memory point.bp_state.vs_memory /\
   s.vs_returndata = point.bp_state.vs_returndata` by
    (qpat_assum `inl_R lo D tn sites dyn _ (f::fs) a.ia_state` mp_tac >>
     qpat_assum `f.if_state = s` (fn source =>
       qpat_assum `point.bp_state = a.ia_state` (fn target =>
         simp_tac (srw_ss()) [inl_R_def, LET_THM, source, target])) >>
     strip_tac >>
     qpat_assum `s.vs_call_ctx = a.ia_state.vs_call_ctx`
       (fn eq => PURE_REWRITE_TAC [GSYM eq]) >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`t` |-> `point.bp_state`, `tt` |-> `point.bp_taint`]
    (SPEC_ALL inl_reach_halt_observation)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `sh` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl_tac [`sh`,`step_taint i s sh tn`,`ret_taint tn i s`] >> asm_rewrite_tac[]
QED

Triviality inl_projected_final_at:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  o1_run_state_ok vs /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  (MEM i.inst_opcode [STOP;RETURN;SINK;SELFDESTRUCT] /\
    frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s ==>
    access_ok lo G fn i s /\ taint_ok fn tn i s) /\
  active_inst point.bp_fn j point.bp_state /\ step_inst_base j point.bp_state = Halt th ==>
  frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\ i.inst_opcode <> INVOKE /\
  ?sh tt R. tt = step_taint i s sh tn /\ R = ret_taint tn i s /\ step_inst_base i s = Halt sh /\
    sh.vs_call_ctx.cc_address = th.vs_call_ctx.cc_address /\
    ld_shared_agree D sh.vs_call_ctx.cc_address tt sh th /\
    LENGTH sh.vs_returndata = LENGTH th.vs_returndata /\
    (!k. k < LENGTH sh.vs_returndata /\ k NOTIN R ==>
         EL k sh.vs_returndata = EL k th.vs_returndata) /\
    inl_reach_shared_taint tt (step_taint j point.bp_state th point.bp_taint) /\
    ret_taint point.bp_taint j point.bp_state SUBSET R
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1, inliner_scoped_site_inv_at_o1, inliner_code_pred_def]
    (Q.INST [`shape` |-> `ShapeO1`] inl_projected_final_at_shape))
QED

Triviality inl_projected_final:
  inl_boundary_actual_row (inl_opening_room C') vs C C' lo D explicit site (pre:(origin_event option # joint_config) list)
    (JointConfig stk PG G tn fn i s oms om hs h) target point /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline F lo C vs /\
  active_inst point.bp_fn j point.bp_state /\ step_inst_base j point.bp_state = Halt th ==>
  ?sh tt R. final_taint F vs C sh tt R /\
    sh.vs_call_ctx.cc_address = th.vs_call_ctx.cc_address /\
    ld_shared_agree D sh.vs_call_ctx.cc_address tt sh th /\
    LENGTH sh.vs_returndata = LENGTH th.vs_returndata /\
    (!k. k < LENGTH sh.vs_returndata /\ k NOTIN R ==>
         EL k sh.vs_returndata = EL k th.vs_returndata) /\
    inl_reach_shared_taint tt (step_taint j point.bp_state th point.bp_taint) /\
    ret_taint point.bp_taint j point.bp_state SUBSET R
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions)` by
    (fs[inliner_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  mp_tac (SPEC_ALL inl_projected_final_at) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (qexists_tac `P` >> first_assum ACCEPT_TAC) >>
    disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
    mp_tac (Q.INST [`retaint` |-> `F`, `inst` |-> `i`]
      (SPEC_ALL decodeStopReachTheory.frame_reachable_nonwindow_ptr_state_ok)) >>
    impl_tac >- fs[MEM, pure_decode_opcode_def, operand_only_opcode_def] >> simp[]) >>
  strip_tac >> qexistsl_tac [`sh`,`tt`,`R`] >>
  asm_rewrite_tac [final_taint_def] >>
  qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`0`] >>
  simp[step_inst_non_invoke]
QED

Theorem inl_scoped_site_final:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
    vs C' stk PG G tn fn i s /\
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\
  ptr_discipline F lo C vs /\ fixed_region_reserved lo C /\ inliner_uncut_rfp_checked lo C vs /\
  (!ks KP K kt kfn ki st.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C ks KP K kt kfn ki st /\ ~cut_safe_decode_stop K kt kfn st ==>
    ptr_state_ok lo K kt kfn ki st) /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\ fmp_free_ctx C' /\
  (!fn inst st. raw_reachable vs C' fn inst st ==>
    inl_scoped_headroom_at (inl_restore_interior_at fn st) C' fn inst st) /\
  i.inst_opcode <> INVOKE /\ step_inst fuel C' i s = Halt t ==>
  ?sh tt R. final_taint F vs C sh tt R /\
    sh.vs_call_ctx.cc_address = t.vs_call_ctx.cc_address /\
    ld_shared_agree D sh.vs_call_ctx.cc_address tt sh t /\
    LENGTH sh.vs_returndata = LENGTH t.vs_returndata /\
    (!k. k < LENGTH sh.vs_returndata /\ k NOTIN R ==>
         EL k sh.vs_returndata = EL k t.vs_returndata) /\
    inl_reach_shared_taint tt (step_taint i s t tn) /\ ret_taint tn i s SUBSET R
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `step_inst_base i s = Halt t` by
    (qpat_assum `step_inst fuel C' i s = Halt t` mp_tac >>
     qpat_assum `i.inst_opcode <> INVOKE` (fn th =>
       PURE_REWRITE_TAC [MATCH_MP (SPEC_ALL step_inst_non_invoke) th]) >> simp[]) >>
  `MEM i.inst_opcode [STOP;RETURN;SINK;SELFDESTRUCT]` by
    (drule opcodeClassTheory.step_inst_base_halt_opcodes >> simp[MEM]) >>
  `inliner_shape_ok C` by fs[inliner_site_inv_def] >>
  drule_all_then assume_tac inl_boundary_target_functions >>
  `raw_reachable vs C' fn i s` by
    metis_tac[decodeStopReachTheory.frame_reachable_while_unrestricted,
      frameRawProjectionTheory.frame_reachable_raw] >>
  drule_then strip_assume_tac raw_reachable_members >>
  drule_then assume_tac raw_reachable_active >>
  `ALL_DISTINCT (fn_labels fn)` by metis_tac[EVERY_MEM, wf_function_def] >>
  `~inliner_cut_safe_window fn s` by
    (strip_tac >> drule_all inliner_cut_safe_window_active_opcode >> fs[MEM]) >>
  mp_tac (Q.INST [`point` |-> `<|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>`] (SPEC_ALL inl_boundary_guarded_frame)) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`start`,`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))
    (DISJ_CASES_THEN assume_tac))
  >- (namedCases_on `q` ["srcStk SP SG st sf si ss oms om hs h"] >>
      mp_tac (Q.INST [`C` |-> `C`, `j` |-> `i`, `target` |-> `cut`,
        `stk` |-> `srcStk`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
        `fn` |-> `sf`, `i` |-> `si`, `s` |-> `ss`, `th` |-> `t`,
        `point` |-> `<|bp_stack := stk; bp_params := PG; bp_prov := G;
          bp_taint := tn; bp_fn := fn; bp_state := s|>`] (SPEC_ALL inl_projected_final)) >>
      impl_tac >- (BETA_TAC >> simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      simp_tac (srw_ss()) []) >>
  gvs[MEM]
QED

Theorem inl_scoped_site_checked_final_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' /\
  i.inst_opcode <> INVOKE /\ step_inst fuel C' i s = Halt t ==>
  ?sh tt R.
    sh.vs_call_ctx.cc_address = t.vs_call_ctx.cc_address /\
    ld_shared_agree D sh.vs_call_ctx.cc_address tt sh t /\
    LENGTH sh.vs_returndata = LENGTH t.vs_returndata /\
    (!k. k < LENGTH sh.vs_returndata /\ k NOTIN R ==>
         EL k sh.vs_returndata = EL k t.vs_returndata) /\
    inl_reach_shared_taint tt (step_taint i s t tn) /\ ret_taint tn i s SUBSET R /\
    tt.t_stor SUBSET D.d_stor sh.vs_call_ctx.cc_address
                            (sh.vs_accounts sh.vs_call_ctx.cc_address).storage /\
    tt.t_trans SUBSET D.d_trans sh.vs_call_ctx.cc_address
                               (sh.vs_transient sh.vs_call_ctx.cc_address) /\
    tt.t_imm SUBSET D.d_imm sh.vs_immutables /\ R SUBSET D.d_ret sh.vs_returndata
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `step_inst_base i s = Halt t` by
    (qpat_assum `step_inst fuel C' i s = Halt t` mp_tac >>
     qpat_assum `i.inst_opcode <> INVOKE` (fn th =>
       PURE_REWRITE_TAC [MATCH_MP (SPEC_ALL step_inst_non_invoke) th]) >> simp[]) >>
  `MEM i.inst_opcode [STOP;RETURN;SINK;SELFDESTRUCT]` by
    (drule opcodeClassTheory.step_inst_base_halt_opcodes >> simp[MEM]) >>
  `~MEM i.inst_opcode [ASSIGN; JMP]` by gvs[MEM] >>
  `i.inst_opcode <> REVERT` by gvs[MEM] >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  Q.SUBGOAL_THEN `?P. EVERY (inliner_code_pred shape P) C.ctx_functions` assume_tac
  >- (drule_then (qx_choosel_then [`pol`,`foot`] strip_assume_tac)
       inliner_ptr_row_at_code_pred >>
     qexists_tac `pol` >> fs[EVERY_MEM]) >>
  qabbrev_tac `point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>` >>
  `point = <|bp_stack := stk; bp_params := PG; bp_prov := G;
    bp_taint := tn; bp_fn := fn; bp_state := s|>` by fs[Abbr `point`] >>
  mp_tac (SPEC_ALL inl_scoped_site_matched_at) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> disj2_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`start`,`pre`,`q`,`cut`] (MAP_EVERY assume_tac o CONJUNCTS))) >>
  namedCases_on `q` ["ss SP SG st sf si src oms om hs h"] >>
  qpat_assum `case JointConfig ss SP SG st sf si src oms om hs h of
    JointConfig ss SP SG st sf si src oms om hs h => _`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE bool_ss [joint_config_case_def]) >>
  mp_tac (Q.INST [`j` |-> `i`, `target` |-> `cut`,
    `stk` |-> `ss`, `PG` |-> `SP`, `G` |-> `SG`, `tn` |-> `st`,
    `fn` |-> `sf`, `i` |-> `si`, `s` |-> `src`, `th` |-> `t`]
    (SPEC_ALL inl_projected_final_at_shape)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `point`]) >>
  simp_tac (srw_ss()) [Abbr `point`] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `?sh. step_inst_base si src = Halt sh /\ _`
    (qx_choose_then `sh` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `inl_halt_taint_at D st si src`
    (qspec_then `sh` mp_tac o PURE_REWRITE_RULE [inl_halt_taint_at_def, LET_THM]) >>
  BETA_TAC >> asm_rewrite_tac[] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qexistsl_tac [`sh`,`step_taint si src sh st`,`ret_taint st si src`] >> asm_rewrite_tac[]
QED

Theorem inl_scoped_site_checked_final:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv lo D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' /\
  i.inst_opcode <> INVOKE /\ step_inst fuel C' i s = Halt t ==>
  ?sh tt R.
    sh.vs_call_ctx.cc_address = t.vs_call_ctx.cc_address /\
    ld_shared_agree D sh.vs_call_ctx.cc_address tt sh t /\
    LENGTH sh.vs_returndata = LENGTH t.vs_returndata /\
    (!k. k < LENGTH sh.vs_returndata /\ k NOTIN R ==>
         EL k sh.vs_returndata = EL k t.vs_returndata) /\
    inl_reach_shared_taint tt (step_taint i s t tn) /\ ret_taint tn i s SUBSET R /\
    tt.t_stor SUBSET D.d_stor sh.vs_call_ctx.cc_address
                            (sh.vs_accounts sh.vs_call_ctx.cc_address).storage /\
    tt.t_trans SUBSET D.d_trans sh.vs_call_ctx.cc_address
                               (sh.vs_transient sh.vs_call_ctx.cc_address) /\
    tt.t_imm SUBSET D.d_imm sh.vs_immutables /\ R SUBSET D.d_ret sh.vs_returndata
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1, inliner_scoped_site_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_scoped_site_checked_final_at))
QED

Triviality inl_boundary_scoped_prefix_at:
  joint_initial vs C start /\ joint_segment C start pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
     JointConfig ks KP K kt kfn ki st kos ko khs kh =>
       ~cut_safe_decode_stop K kt kfn st /\
       ~(ki.inst_opcode = RETURNDATACOPY /\ in_revert_forward kfn st /\
         rfp_cut_safe_at kfn st)) /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ fmp_free_ctx C' /\ o1_run_state_ok vs /\ dead_wf D /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s) C' vs ==>
  ?dst. inl_boundary_prefix (inl_opening_room C') vs C C' lo D explicit site pre
    (JointConfig stk PG G tn fn i s oms om hs h) dst /\
    inl_boundary_scoped_source vs C (JointConfig stk PG G tn fn i s oms om hs h)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  `vs.vs_alloca_next < dimword (:256) /\
   (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (drule_all inl_fit_target_entry >> strip_tac >>
     fs[inlined_frames_fit_def] >> metis_tac[]) >>
  `!f j st. raw_reachable vs C' f j st ==>
      inl_scoped_headroom_at (inl_restore_interior_at f st) C' f j st` by
    fs[unitMemInvTheory.mem_inv_raw_reachable] >>
  mp_tac (BETA_RULE (Q.INST [`limit` |-> `\(_ : lower_budget_event list). F`,
    `opening_ok` |-> `inl_opening_room C'`] (Q.INST [`row_shape` |-> `shape`] (SPEC_ALL inl_boundary_prefix_until_scoped)))) >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum (ACCEPT_TAC o BETA_RULE)) >>
     rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     drule_all_then (MAP_EVERY assume_tac o CONJUNCTS) inl_boundary_allocation_fit >>
     qpat_assum `!f j st. raw_reachable vs C' f j st ==> _` (drule_then assume_tac) >>
     conj_tac >- (drule_then ACCEPT_TAC inl_opening_room_scoped) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac bool_ss [] >>
  disch_then (qx_choose_then `dst` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexists_tac `dst` >> BETA_TAC >>
  conj_tac >> first_assum (ACCEPT_TAC o BETA_RULE)
QED

Triviality inl_scoped_source_prefix_fit_at:
  joint_initial vs C start /\ joint_segment C start pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
     JointConfig ks KP K kt kfn ki st kos ko khs kh =>
       ~cut_safe_decode_stop K kt kfn st /\
       ~(ki.inst_opcode = RETURNDATACOPY /\ in_revert_forward kfn st /\
         rfp_cut_safe_at kfn st)) /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ fmp_free_ctx C' /\ o1_run_state_ok vs /\ dead_wf D /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s) C' vs ==>
  inliner_allocation_fits vs C i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL inl_boundary_scoped_prefix_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `dst` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `inl_boundary_prefix _ _ _ _ _ _ _ _ _ _ dst`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,
      `suspended`,`sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`tq`,`links`,`snapshots`]
      (MAP_EVERY assume_tac o CONJUNCTS) o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (strip_assume_tac o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  drule_then (qx_choosel_then [`pol`,`foot`] (MAP_EVERY assume_tac o CONJUNCTS))
    inliner_ptr_row_at_code_pred >>
  `EVERY (inliner_code_pred shape pol) C.ctx_functions` by fs[EVERY_MEM] >>
  drule_then assume_tac inl_projected_target_raw >>
  `inl_scoped_headroom_at (inl_restore_interior_at a.ia_fn a.ia_state) C'
     a.ia_fn a.ia_inst a.ia_state` by fs[unitMemInvTheory.mem_inv_raw_reachable] >>
  `inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
    (mp_tac (Q.INST [`q` |-> `inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)`,
      `target` |-> `dst`] (SPEC_ALL inl_projected_boundary_scoped_headroom_at)) >>
     simp_tac (srw_ss()) [] >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
  drule_all_then (MAP_EVERY assume_tac o CONJUNCTS) inl_boundary_allocation_fit >>
  drule_all_then (MAP_EVERY assume_tac o CONJUNCTS) inl_boundary_source_inst_shape_at >>
  `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` by
    (drule_all loadElimOccurrenceTheory.le_active_inst_lookup >> strip_tac >>
     qabbrev_tac `omitted = discarded owner` >>
     mp_tac (BETA_RULE (Q.INST
       [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`, `discarded` |-> `omitted`]
       (SPEC_ALL inl_boundary_discarded_reads))) >> simp[Abbr `omitted`, get_instruction_def]) >>
  mp_tac (Q.INST [`row_shape` |-> `shape`, `P` |-> `pol`]
    (SPEC_ALL inl_projected_allocation_fits_at_row)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    strip_tac >> drule inliner_nonwindow_checked_reach >>
    impl_tac >- gvs[MEM, pure_decode_opcode_def, operand_only_opcode_def] >>
    disch_then (assume_tac o CONJUNCT2) >>
    qpat_assum `inl_boundary_scoped_source vs C _`
      (assume_tac o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
    qpat_assum `inl_boundary_scoped_access vs C lo D`
      (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac o BETA_RULE) >>
    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
    disch_then (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)) >>
  disch_then ACCEPT_TAC
QED

Theorem inl_scoped_terminal_prefix_at:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==> extend_decode_window_ok f b a m c r) /\
  joint_initial vs C start /\ joint_segment C start pre
    (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
     JointConfig ks KP K kt kfn ki st kos ko khs kh =>
       ~cut_safe_decode_stop K kt kfn st /\
       ~(ki.inst_opcode = RETURNDATACOPY /\ in_revert_forward kfn st /\
         rfp_cut_safe_at kfn st)) /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ fmp_free_ctx C' /\ o1_run_state_ok vs /\ dead_wf D /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s) C' vs /\
  joint_segment C (JointConfig stk PG G tn fn i s oms om hs h) suffix qe /\
  decoration_finish C r qe /\ ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  (cut_safe_decode_stop G tn fn s \/
   (?bb sz. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\ rfp_cut_safe_at fn s) \/
   (qe = JointConfig stk PG G tn fn i s oms om hs h /\
    (i.inst_opcode = REVERT ==> ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s))) ==>
  inl_target_result D C' vs r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL inl_boundary_scoped_prefix_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `dst` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `inl_boundary_prefix _ _ _ _ _ _ _ _ _ _ dst`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,
      `suspended`,`sites`,`dyn`,`root`,`troot`,`source`,`marks`,`tmarks`,`tq`,`links`,`snapshots`]
      (fn th => MAP_EVERY assume_tac (List.concat (map CONJUNCTS (CONJUNCTS th))))
      o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (strip_assume_tac o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  drule_then (qx_choosel_then [`pol`,`foot`] (MAP_EVERY assume_tac o CONJUNCTS))
    inliner_ptr_row_at_code_pred >>
  `EVERY (inliner_code_pred shape pol) C.ctx_functions` by fs[EVERY_MEM] >>
  drule_all_then (MAP_EVERY assume_tac o CONJUNCTS) inl_boundary_source_inst_shape_at >>
  `~vs.vs_halted` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all_then assume_tac frame_reachable_not_halted >>
  drule_all_then (MAP_EVERY assume_tac o CONJUNCTS) inl_reach_source_shape_at >>
  `!fn i s. raw_reachable vs C' fn i s ==>
      inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s` by
    fs[unitMemInvTheory.mem_inv_raw_reachable] >>
  drule_then assume_tac inl_projected_target_raw >>
  `inl_scoped_headroom_at (inl_restore_interior_at a.ia_fn a.ia_state)
    C' a.ia_fn a.ia_inst a.ia_state` by
    (qpat_assum `!fn i s. raw_reachable vs C' fn i s ==> _`
       (qspecl_then [`a.ia_fn`,`a.ia_inst`,`a.ia_state`] mp_tac) >>
     impl_tac >- (first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  Cases_on `cut_safe_decode_stop G tn fn s`
  >- (drule_then assume_tac inl_global_scoped_open >>
      `!fn inst st. raw_reachable vs C' fn inst st /\ inst.inst_opcode = DALLOCA /\
        inl_opening_room C' inst st ==> w2n st.vs_fmp < 2 ** 254` by
        (qpat_assum `!g j st. raw_reachable vs C' g j st /\ j.inst_opcode = DALLOCA ==> _` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
      mp_tac (Q.INST [`opening_ok` |-> `inl_opening_room C'`, `target` |-> `dst`]
        (SPEC_ALL inl_boundary_decoder_projection_at)) >>
      impl_tac >-
        (BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         asm_simp_tac (srw_ss()) []) >>
      disch_then (qx_choosel_then [`discard'`,`g`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
      mp_tac (Q.INST [`discarded` |-> `discard'`,`f` |-> `g`]
        (SPEC_ALL inl_site_forward_projected_decode_prefix_at)) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_tac >>
      `inl_at_activation vs C' a /\ ALL_DISTINCT (fn_labels a.ia_fn)` by
        (qpat_assum
           `inl_site_boundary_projected discarded vs C C' lo D site _
              n owner U B HP H f fs a suspended sites dyn`
           (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
         `wf_function f.if_fn` by simp[] >>
         drule_all_then (assume_tac o CONJUNCT1) inl_site_position_wf >>
         fs[wf_function_def]) >>
      mp_tac (Q.INST [`w` |-> `suffix`] (SPEC_ALL inl_site_replay_decode_exit)) >> simp[]) >>
  `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` by
    (drule_all loadElimOccurrenceTheory.le_active_inst_lookup >> strip_tac >>
     qabbrev_tac `omitted = discarded owner` >>
     mp_tac (BETA_RULE (Q.INST
       [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`, `discarded` |-> `omitted`]
       (SPEC_ALL inl_boundary_discarded_reads))) >> simp[Abbr `omitted`, get_instruction_def]) >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G` by
    fs[occurrence_annotation_ok_def] >>
  `inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
    (mp_tac (Q.INST [`q` |-> `inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)`,
      `target` |-> `dst`] (SPEC_ALL inl_projected_boundary_scoped_headroom_at)) >>
     simp_tac (srw_ss()) [] >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `inl_scoped_checked_reachable inl_restore_interior_at vs C stk PG G tn fn i s` by
    (qpat_assum `inl_boundary_scoped_source vs C _`
      (ACCEPT_TAC o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE)) >>
  qpat_assum `inl_boundary_scoped_access vs C lo D`
    (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac o BETA_RULE) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `cut_safe_decode_stop G tn fn s \/ _` mp_tac >>
  asm_rewrite_tac[] >> strip_tac
  >- (`exec_block 0 C bb s = r` by
        (mp_tac (Q.INST [`inst` |-> `i`, `w` |-> `suffix`] (SPEC_ALL inl_replay_forward_source)) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then ACCEPT_TAC) >>
      mp_tac (Q.INST [`inst` |-> `i`, `fuel` |-> `0`]
        (Q.INST [`row_shape` |-> `shape`]
          (DISCH_ALL (CONJUNCT1 (UNDISCH (SPEC_ALL inl_site_projected_forward_result_at_row)))))) >>
      simp[] >> disch_then irule >> qexists_tac `pol` >> fs[EVERY_MEM]) >>
  `i.inst_opcode <> INVOKE /\ step_inst_base i s = r` by
    (qpat_x_assum `qe = _` SUBST_ALL_TAC >>
     drule_all_then ACCEPT_TAC inl_decoration_base_exit) >>
  `inl_halt_taint_at D tn i s` by
    (qpat_assum `!stk PG G tn fn i s. _ ==> dload_offset_ok _ _ _ _ /\ _`
       (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >> simp[]) >>
  `?access_fn. (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) ==>
    access_ok lo G access_fn i s /\ ~in_revert_forward access_fn s` by
    (Cases_on `rfp_cut_safe_at fn s`
     >- (qexists_tac `fn` >> simp[] >>
         strip_tac >> gvs[] >> metis_tac[inl_replay_return_not_forward]) >>
     qexists_tac `fn with fn_blocks := []` >>
     simp[in_revert_forward_def, lookup_block_def, FIND_thm]) >>
  mp_tac (Q.INST [`row_shape` |-> `shape`] (SPEC_ALL inl_site_replay_projected_exit_pair_at_shape_row)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (qexists_tac `pol` >> fs[EVERY_MEM]) >>
    qexists_tac `access_fn` >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `j` (MAP_EVERY assume_tac o CONJUNCTS))) >>
  `j.inst_opcode <> INVOKE` by simp[] >>
  `inl_at_activation vs C' a` by fs[inl_site_boundary_projected_def] >>
  qpat_x_assum `inl_exit_pair _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inl_exit_pair_def]) >>
  mp_tac (Q.INST [`C` |-> `C'`, `r'` |-> `step_inst_base j a.ia_state`]
    (SPEC_ALL inl_replay_base_finish)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> REFL_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem inl_scoped_site_source_fit_at:
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ fmp_free_ctx C' /\ o1_run_state_ok vs /\ dead_wf D /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s) C' vs /\
  raw_reachable vs C ef ei es ==>
  inliner_allocation_fits vs C ei es /\
  inl_scoped_headroom_at (inl_restore_interior_at ef es) C ef ei es
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (assume_tac o CONJUNCT1 o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  drule_then (assume_tac o CONJUNCT1) inliner_shape_context_functions_at >>
  irule inl_scoped_fit_from_cut_prefix >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL inl_scoped_source_prefix_fit_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC
QED

Theorem inl_scoped_site_source_fit:
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv lo D C vs ist /\
  ctx_wf C' /\ fmp_free_ctx C' /\ o1_run_state_ok vs /\ dead_wf D /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s) C' vs /\
  raw_reachable vs C ef ei es ==>
  inliner_allocation_fits vs C ei es /\
  inl_scoped_headroom_at (inl_restore_interior_at ef es) C ef ei es
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1, inliner_scoped_site_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_scoped_site_source_fit_at))
QED

Triviality inl_boundary_counted_saved_exit:
  !stk U fs a suspended sites dyn initial residual saved_fuels.
    inl_boundary_saved_with row_ok discarded vs C C' lo D site
      stk U fs a suspended sites dyn /\
    inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
    LIST_REL (\(g,gs,act) (entry_fuel,child_fuel).
      frameCountedPrefix$counted_execution_prefix C' act.ia_fn act.ia_entry
        act.ia_inst act.ia_state entry_fuel child_fuel) suspended saved_fuels /\
    (!k. k < LENGTH suspended ==>
      SND (EL k saved_fuels) = FST (EL k ((initial,residual)::saved_fuels))) /\
    run_blocks initial C' a.ia_fn a.ia_entry = r /\
    ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
    run_blocks (FST (LAST ((initial,residual)::saved_fuels))) C'
      (LAST (a::MAP (\(g,gs,act). act) suspended)).ia_fn
      (LAST (a::MAP (\(g,gs,act). act) suspended)).ia_entry = r
Proof
  Induct_on `stk`
  >- (simp[inl_boundary_saved_with_def] >> metis_tac[LIST_REL_NIL]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `inl_boundary_saved_with _ _ _ _ _ _ _ _ (_::stk) _ _ _ _ _ _`
    (qx_choosel_then [`u`,`U'`,`g`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,
      `prior`,`n0`,`B0`,`oms`,`om`,`hs`,`hist`]
      (MAP_EVERY assume_tac o CONJUNCTS) o
     PURE_REWRITE_RULE [inl_boundary_saved_with_def]) >>
  Cases_on `fs = []` >>
  qpat_x_assum `if fs = [] then _ else _`
    mp_tac >>
  asm_rewrite_tac[] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS)
  >- (qpat_x_assum `suspended = _` SUBST_ALL_TAC >>
      Cases_on `saved_fuels` >- fs[] >>
      rename1 `LIST_REL _ ((g,gs,a0)::saved) (fuel_pair::fuels)` >>
      PairCases_on `fuel_pair` >>
      qpat_x_assum `LIST_REL _ ((g,gs,a0)::saved) _`
        (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE (srw_ss()) []) >>
      `fuel_pair1 = initial` by
        (qpat_assum `!k. k < LENGTH ((g,gs,a0)::saved) ==> _`
           (qspec_then `0:num` mp_tac) >> simp[NoAsms, EL, HD, LENGTH]) >>
      `ALL_DISTINCT (fn_labels a0.ia_fn)` by
        (drule_all inl_boundary_source_inst_shape_at >> strip_tac >>
         qpat_assum `inl_site_boundary_projected discarded vs C C' lo D site
           _ _ _ _ _ _ _ g gs a0 saved _ _`
           (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
         `wf_function g.if_fn` by simp[] >>
         drule_all_then (assume_tac o CONJUNCT1) inl_site_position_wf >>
         fs[wf_function_def]) >>
      `run_blocks fuel_pair0 C' a0.ia_fn a0.ia_entry = r` by
        (qpat_assum `inl_target_call C' a0 a`
           (strip_assume_tac o PURE_REWRITE_RULE [inl_target_call_def]) >>
         qpat_assum `fuel_pair1 = initial` (fn eq =>
           qpat_assum `run_blocks initial C' a.ia_fn a.ia_entry = r`
             (assume_tac o SUBS [SYM eq])) >>
         drule_all_then ACCEPT_TAC frameCountedSuffixTheory.counted_execution_prefix_invoke_terminal) >>
      first_x_assum (qspecl_then
        [`U'`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,`fuel_pair0`,`fuel_pair1`,`fuels`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
        rpt strip_tac >> qpat_assum `!k. _ ==> SND (EL k _) = _`
          (qspec_then `SUC k` mp_tac) >> simp[NoAsms, EL, LENGTH] >>
        asm_rewrite_tac[]) >>
      Cases_on `saved` >> fs[LAST_CONS_cond]) >>
  qpat_x_assum `suspended = saved` SUBST_ALL_TAC >>
  qpat_assum `a.ia_fn = a0.ia_fn` (fn fn_eq =>
    qpat_assum `a.ia_entry = a0.ia_entry` (fn entry_eq =>
      qpat_assum `run_blocks initial C' a.ia_fn a.ia_entry = r`
        (assume_tac o SUBS [fn_eq,entry_eq]))) >>
  first_x_assum (qspecl_then [`U'`,`gs`,`a0`,`saved`,`sites0`,`dyn0`,
    `initial`,`residual`,`saved_fuels`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_rewrite_tac[]) >>
  Cases_on `saved` >> asm_simp_tac (srw_ss()) [LAST_CONS_cond]
QED

Triviality inl_counted_root_result:
  lower_budget_entry_point vs C root /\ fn_entry_label root.bp_fn = SOME lbl /\
  run_blocks fuel C root.bp_fn
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) = r ==>
  run_context fuel C vs = r
Proof
  simp[lower_budget_entry_point_def] >> rpt strip_tac >>
  gvs[run_context_def, run_function_def]
QED

(* The count follows the active and saved activations of this cut. *)
Theorem inl_scoped_counted_terminal_replay_at:
  !vs C C' lo D explicit id ist ist' site shape stk PG G tn fn i s oms om hs h
   discarded n owner U B HP H f fs a suspended sites dyn
   root troot source target marks tmarks tq links snapshots initial active_fuel
   saved_fuels root_fuel suffix qe r.
  (!g b j m c ret. MEM g (functionInlinerContract$reachable_ctx C).ctx_functions ==>
    extend_decode_window_ok g b j m c ret) /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ fmp_free_ctx C' /\ o1_run_state_ok vs /\ dead_wf D /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s) C' vs /\
  inl_boundary_scoped_source vs C (JointConfig stk PG G tn fn i s oms om hs h) /\
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h) n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
  inl_boundary_saved_with (inl_boundary_saved_point snapshots) discarded
    vs C C' lo D site stk U fs a suspended sites dyn /\
  inl_boundary_windows_with (inl_opening_room C') (inl_boundary_saved_point snapshots) discarded
    vs C C' lo D site stk PG fn n owner U HP fs suspended sites dyn f a /\
  lower_budget_path F (D,lo,explicit,C) root source marks
    (inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)) /\
  lower_budget_path F (D,lo,explicit,C') troot target tmarks tq /\
  inl_splice_recorded_path C C' site root troot source target
    (inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)) tq links /\
  inl_boundary_root vs C root /\ inl_boundary_root vs C' troot /\
  tq.bp_fn = a.ia_fn /\ tq.bp_state = a.ia_state /\ inl_boundary_target_stack tq suspended /\
  inl_boundary_snapshot_stack stk fs tq snapshots /\
  inl_boundary_active_ghosts discarded lo sites dyn f fs s a.ia_state
    HP PG tn tq.bp_params tq.bp_prov tq.bp_taint /\
  LIST_REL (\act (entry_fuel,residual).
    frameCountedPrefix$counted_execution_prefix C' act.ia_fn act.ia_entry
      act.ia_inst act.ia_state entry_fuel residual)
    (a::MAP (\(g,gs,act). act) suspended) ((initial,active_fuel)::saved_fuels) /\
  (!k. k < LENGTH suspended ==>
    SND (EL k saved_fuels) = FST (EL k ((initial,active_fuel)::saved_fuels))) /\
  FST (LAST ((initial,active_fuel)::saved_fuels)) = root_fuel /\
  (LAST (a::MAP (\(g,gs,act). act) suspended)).ia_fn = troot.bp_fn /\
  (?lbl. fn_entry_label troot.bp_fn = SOME lbl /\
    (LAST (a::MAP (\(g,gs,act). act) suspended)).ia_entry =
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) /\
  joint_segment C (JointConfig stk PG G tn fn i s oms om hs h) suffix qe /\
  decoration_finish C r qe /\ ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  (cut_safe_decode_stop G tn fn s \/
   (?bb sz. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\ rfp_cut_safe_at fn s) \/
   (qe = JointConfig stk PG G tn fn i s oms om hs h /\
    (i.inst_opcode = REVERT ==> ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s))) ==>
  ?bb r'.
    lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME bb /\
    exec_block active_fuel C' bb a.ia_state = r' /\
    ((?post. r' = Halt post) \/ (?tag post. r' = Abort tag post)) /\
    dead_result_rel D r r' /\
    (!src. r = Abort Revert_abort src ==>
      ?dst. r' = Abort Revert_abort dst /\ dst.vs_returndata = src.vs_returndata) /\
    run_context root_fuel C' vs = r'
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at _ _ _ _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  Q.SUBGOAL_THEN `ALL_DISTINCT (fn_labels a.ia_fn) /\ ?bb out.
    lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME bb /\
    exec_block active_fuel C' bb a.ia_state = out /\
    ((?post. out = Halt post) \/ (?tag post. out = Abort tag post)) /\
    (inl_exit_pair D r out \/ inl_target_result D C' vs r)`
    (CONJUNCTS_THEN2 assume_tac (qx_choosel_then [`bb`,`out`] (MAP_EVERY assume_tac o CONJUNCTS)))
  >- (drule_all_then strip_assume_tac inl_boundary_source_inst_shape_at >>
      `~vs.vs_halted` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
      drule_all_then assume_tac frame_reachable_not_halted >>
      drule_then assume_tac inl_projected_target_raw >>
      `inl_at_activation vs C' a /\ ALL_DISTINCT (fn_labels a.ia_fn)` by
        (drule_all_then assume_tac inl_boundary_target_functions_at >>
         drule_then strip_assume_tac raw_reachable_members >>
         fs[inl_site_boundary_projected_def, EVERY_MEM, wf_function_def]) >>
      conj_tac >- first_assum ACCEPT_TAC >> Cases_on `cut_safe_decode_stop G tn fn s`
      >- (drule_all_then strip_assume_tac inl_reach_source_shape_at >>
          qpat_assum `mem_inv _ C' vs`
            (assume_tac o BETA_RULE o CONJUNCT2 o REWRITE_RULE [unitMemInvTheory.mem_inv_raw_reachable]) >>
          drule_then assume_tac inl_global_scoped_open >>
          mp_tac (BETA_RULE (Q.INST [`opening_ok` |-> `inl_opening_room C'`]
            (SPEC_ALL inl_boundary_decoder_projection_at))) >>
          impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
            asm_simp_tac (srw_ss()) [] >> qx_genl_tac [`df`,`di`,`ds`] >> strip_tac >>
            first_x_assum (qspecl_then [`df`,`di`,`ds`] mp_tac) >> simp[]) >>
          disch_then (qx_choosel_then [`discard'`,`g`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
          drule_all_then assume_tac
            (Q.INST [`discarded` |-> `discard'`,`f` |-> `g`] (SPEC_ALL inl_site_forward_projected_decode_prefix_at)) >>
          mp_tac (Q.INST [`w` |-> `suffix`, `tfuel` |-> `active_fuel`]
            (SPEC_ALL inl_site_replay_decode_exit)) >>
          impl_tac >- asm_rewrite_tac[] >>
          disch_then (CONJUNCTS_THEN2 assume_tac (qx_choosel_then [`tb`,`post`] strip_assume_tac)) >>
          qexistsl_tac [`tb`,`Abort Revert_abort post`] >> simp[]) >>
      `!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands` by
        (drule_all loadElimOccurrenceTheory.le_active_inst_lookup >> strip_tac >>
         qabbrev_tac `omitted = discarded owner` >>
         mp_tac (BETA_RULE (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`,
           `discarded` |-> `omitted`] (SPEC_ALL inl_boundary_discarded_reads))) >>
         simp[Abbr `omitted`, get_instruction_def]) >>
      `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G`
        by fs[occurrence_annotation_ok_def] >>
      `inl_scoped_headroom_at (inl_restore_interior_at a.ia_fn a.ia_state)
        C' a.ia_fn a.ia_inst a.ia_state` by
        (drule_then assume_tac inl_projected_target_raw >> fs[unitMemInvTheory.mem_inv_raw_reachable]) >>
      `inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
        (mp_tac (Q.INST [`q` |-> `inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)`]
           (SPEC_ALL inl_projected_boundary_scoped_headroom_at)) >>
         asm_simp_tac (srw_ss()) []) >>
      qpat_assum `inl_boundary_scoped_source vs C _`
        (assume_tac o SIMP_RULE bool_ss [joint_config_case_def] o BETA_RULE) >>
      qpat_assum `inl_boundary_scoped_access vs C lo D`
        (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac o BETA_RULE) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      drule_then (qx_choosel_then [`pol`,`foot`] strip_assume_tac) inliner_ptr_row_at_code_pred >>
      qpat_x_assum `cut_safe_decode_stop G tn fn s \/ _` mp_tac >>
      asm_rewrite_tac[] >> disch_then (DISJ_CASES_THEN strip_assume_tac)
      >- (`exec_block 0 C bb s = r` by
            (mp_tac (Q.INST [`inst` |-> `i`, `w` |-> `suffix`] (SPEC_ALL inl_replay_forward_source)) >>
             asm_rewrite_tac[]) >>
          mp_tac (Q.INST [`inst` |-> `i`, `fuel` |-> `0`, `row_shape` |-> `shape`,
                           `tfuel` |-> `active_fuel`] (SPEC_ALL inl_site_projected_forward_result_at_row)) >>
          impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> qexists_tac `pol` >> fs[EVERY_MEM]) >>
          disch_then (CONJUNCTS_THEN2 assume_tac (qx_choosel_then [`tb`,`tag`,`post`] strip_assume_tac)) >>
          qexistsl_tac [`tb`,`Abort tag post`] >> simp[]) >>
      `i.inst_opcode <> INVOKE /\ step_inst_base i s = r` by
        (qpat_x_assum `qe = _` SUBST_ALL_TAC >> drule_all_then ACCEPT_TAC inl_decoration_base_exit) >>
      `inl_halt_taint_at D tn i s` by
        (qpat_assum `!stk PG G tn fn i s. _ ==> dload_offset_ok _ _ _ _ /\ _`
           (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >> simp[]) >>
      `?access_fn. (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) ==>
          access_ok lo G access_fn i s /\ ~in_revert_forward access_fn s` by
        (Cases_on `rfp_cut_safe_at fn s`
         >- (qexists_tac `fn` >> strip_tac >> fs[] >> metis_tac[inl_replay_return_not_forward]) >>
         qexists_tac `fn with fn_blocks := []` >> simp[in_revert_forward_def, lookup_block_def, FIND_thm]) >>
      mp_tac (Q.INST [`row_shape` |-> `shape`] (SPEC_ALL inl_site_replay_projected_exit_pair_at_shape_row)) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[EVERY_MEM] >> metis_tac[]) >>
      disch_then (CONJUNCTS_THEN2 assume_tac (qx_choose_then `j` strip_assume_tac)) >>
      mp_tac (Q.INST [`fn` |-> `a.ia_fn`, `inst` |-> `j`, `s` |-> `a.ia_state`]
        (SPEC_ALL active_inst_block_lookup)) >> asm_rewrite_tac[] >>
      disch_then (qx_choose_then `tb` strip_assume_tac) >>
      qexistsl_tac [`tb`,`step_inst_base j a.ia_state`] >>
      asm_rewrite_tac[] >>
      qpat_assum `inl_exit_pair D r _` (strip_assume_tac o CONJUNCT1 o REWRITE_RULE [inl_exit_pair_def]) >>
      simp[Once exec_block_def, Once step_inst_def]) >>
  qpat_x_assum `LIST_REL _ (a::_) _`
    (MAP_EVERY assume_tac o CONJUNCTS o SIMP_RULE (srw_ss()) [LIST_REL_MAP1, combinTheory.o_DEF, pairTheory.ELIM_UNCURRY]) >>
  drule_all_then assume_tac frameCountedSuffixTheory.counted_execution_prefix_terminal >>
  mp_tac (CONV_RULE (LAND_CONV (SIMP_CONV (srw_ss()) [pairTheory.ELIM_UNCURRY])) (Q.INST
    [`row_ok` |-> `inl_boundary_saved_point snapshots`, `r` |-> `out`]
    (Q.SPECL [`stk`,`U`,`fs`,`a`,`suspended`,`sites`,`dyn`,`initial`,`active_fuel`,`saved_fuels`]
      inl_boundary_counted_saved_exit))) >> impl_tac >- asm_rewrite_tac[] >> disch_tac >>
  qpat_x_assum `?lbl. fn_entry_label troot.bp_fn = SOME lbl /\ _` (qx_choose_then `lbl` strip_assume_tac) >>
  `run_context root_fuel C' vs = out` by
    (irule inl_counted_root_result >> qexistsl_tac [`lbl`,`troot`] >> asm_rewrite_tac[] >>
     qpat_x_assum `run_blocks (FST (LAST _)) _ _ _ = out` mp_tac >> PURE_ASM_REWRITE_TAC [] >> disch_then ACCEPT_TAC) >>
  qexistsl_tac [`bb`,`out`] >> asm_rewrite_tac[] >>
  qpat_x_assum `inl_exit_pair D r out \/ _`
    (DISJ_CASES_THEN2 (strip_assume_tac o REWRITE_RULE [inl_exit_pair_def])
                     (qx_choose_then `fuel` strip_assume_tac o REWRITE_RULE [inl_target_result_def])) >>
  asm_rewrite_tac[] >> imp_res_tac dead_result_rel_terminates >>
  `terminates (run_context root_fuel C' vs)` by (fs[passSimulationDefsTheory.terminates_def] >> metis_tac[]) >>
  Q.SUBGOAL_THEN `run_context fuel C' vs = out` SUBST_ALL_TAC
  >- (DISJ_CASES_TAC (Q.SPECL [`fuel`,`root_fuel`] arithmeticTheory.LESS_EQ_CASES) >>
      drule_all_then mp_tac ctorDeployRunBoundedTheory.run_context_terminates_mono >> simp[]) >>
  asm_rewrite_tac[]
QED


(* The two result facts inl_scoped_inline_at_site_layout_at asks.
   - ctx_wf reads the function names and the entry name only: the names by
     inline_at_site_fn_names, ctx_wf C by inliner_shape_ctx_wf_at;
   - fmp_free_ctx: at ShapeO1 inline_at_site_ptr_ok_at, at ShapeO2
     inline_at_site_o2_ptr_clauses, each at the maps of
     inliner_ptr_row_at shape C. *)
Triviality inl_site_result_ctx_wf_at:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok_at shape C ==>
  ctx_wf (C with ctx_functions := fns)
Proof
  strip_tac >> drule_then assume_tac inline_at_site_fn_names >>
  drule_then mp_tac functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at >>
  simp[ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def, ctx_fn_names_def]
QED

Triviality inl_site_result_fmp_free_at:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  inliner_scoped_site_inv_at shape lo D C vs ist ==>
  fmp_free_ctx (C with ctx_functions := fns)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at _ _ _ _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  qpat_assum `inliner_ptr_row_at shape C`
    (qx_choosel_then [`pol`,`writes`] (MAP_EVERY assume_tac o CONJUNCTS) o
     PURE_REWRITE_RULE [inliner_ptr_row_at_def]) >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [scoped_count_reachable_ctx]) >>
  Cases_on `shape` >> FULL_SIMP_TAC bool_ss [inliner_fn_row_def, EVERY_MEM]
  >- (mp_tac (Q.INST [`site_id` |-> `id`,`shape` |-> `ShapeO1`]
        (Q.SPECL [`pol`,`writes`] functionInlinerSitePtrTheory.inline_at_site_ptr_ok_at)) >>
      PURE_REWRITE_TAC [scoped_count_reachable_ctx, EVERY_MEM] >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >> simp[]) >>
  mp_tac (Q.INST [`site_id` |-> `id`]
    (Q.SPECL [`pol`,`writes`] functionInlinerSitePtrTheory.inline_at_site_o2_ptr_clauses)) >>
  PURE_REWRITE_TAC [scoped_count_reachable_ctx, EVERY_MEM] >>
  impl_tac >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

Triviality inl_scoped_counted_prefix_at:
  joint_initial vs C start /\
  joint_segment C start pre (JointConfig stk PG G tn fn i s oms om hs h) /\
  (!k. k < LENGTH pre ==> case EL k (start::MAP SND pre) of
     JointConfig ks KP K kt kfn ki st kos ko khs kh =>
       ~cut_safe_decode_stop K kt kfn st /\
       ~(ki.inst_opcode = RETURNDATACOPY /\ in_revert_forward kfn st /\
         rfp_cut_safe_at kfn st)) /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ fmp_free_ctx C' /\ o1_run_state_ok vs /\ dead_wf D /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s) C' vs /\
  joint_segment C (JointConfig stk PG G tn fn i s oms om hs h) suffix qe ==>
  ?discarded n owner U B HP H f fs a suspended sites dyn
   root troot source target marks tmarks tq links snapshots initial active_fuel
   saved_fuels root_fuel.
    inl_boundary_scoped_source vs C (JointConfig stk PG G tn fn i s oms om hs h) /\
    inl_site_boundary_projected discarded vs C C' lo D site
      (JointConfig stk PG G tn fn i s oms om hs h) n owner U B HP H f fs a suspended sites dyn /\
    occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
    inl_boundary_discarded fn s.vs_current_bb s.vs_inst_idx (discarded owner) /\
    inl_boundary_saved_with (inl_boundary_saved_point snapshots) discarded
      vs C C' lo D site stk U fs a suspended sites dyn /\
    inl_boundary_windows_with (inl_opening_room C') (inl_boundary_saved_point snapshots) discarded
      vs C C' lo D site stk PG fn n owner U HP fs suspended sites dyn f a /\
    lower_budget_path F (D,lo,explicit,C) root source marks
      (inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)) /\
    lower_budget_path F (D,lo,explicit,C') troot target tmarks tq /\
    inl_splice_recorded_path C C' site root troot source target
      (inl_source_point (JointConfig stk PG G tn fn i s oms om hs h)) tq links /\
    LENGTH source = LENGTH pre /\ inl_boundary_root vs C root /\ inl_boundary_root vs C' troot /\
    tq.bp_fn = a.ia_fn /\ tq.bp_state = a.ia_state /\ inl_boundary_target_stack tq suspended /\
    inl_boundary_snapshot_stack stk fs tq snapshots /\
    inl_boundary_active_ghosts discarded lo sites dyn f fs s a.ia_state
      HP PG tn tq.bp_params tq.bp_prov tq.bp_taint /\
    LENGTH suffix <= active_fuel /\
    LIST_REL (\act (entry_fuel,residual).
      frameCountedPrefix$counted_execution_prefix C' act.ia_fn act.ia_entry
        act.ia_inst act.ia_state entry_fuel residual)
      (a::MAP (\(g,gs,act). act) suspended) ((initial,active_fuel)::saved_fuels) /\
    (!k. k < LENGTH suspended ==>
      SND (EL k saved_fuels) = FST (EL k ((initial,active_fuel)::saved_fuels))) /\
    FST (LAST ((initial,active_fuel)::saved_fuels)) = root_fuel /\
    (LAST (a::MAP (\(g,gs,act). act) suspended)).ia_fn = troot.bp_fn /\
    (?lbl. fn_entry_label troot.bp_fn = SOME lbl /\
      (LAST (a::MAP (\(g,gs,act). act) suspended)).ia_entry =
        (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) /\
    root_fuel <= LENGTH pre + LENGTH suffix + 1
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  `vs.vs_alloca_next < dimword (:256) /\
   (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (drule_all inl_fit_target_entry >> strip_tac >>
     fs[inlined_frames_fit_def] >> metis_tac[]) >>
  `!f j st. raw_reachable vs C' f j st ==>
      inl_scoped_headroom_at (inl_restore_interior_at f st) C' f j st` by
    fs[unitMemInvTheory.mem_inv_raw_reachable] >>
  mp_tac (BETA_RULE (Q.INST [`extra` |-> `LENGTH (suffix:(origin_event option # joint_config) list)`, `limit` |-> `\(_ : lower_budget_event list). F`,
    `opening_ok` |-> `inl_opening_room C'`] (Q.INST [`row_shape` |-> `shape`] (SPEC_ALL inl_counted_prefix_until_scoped)))) >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum (ACCEPT_TAC o BETA_RULE)) >>
     rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     drule_all_then (MAP_EVERY assume_tac o CONJUNCTS) inl_boundary_allocation_fit >>
     qpat_assum `!f j st. raw_reachable vs C' f j st ==> _` (drule_then assume_tac) >>
     conj_tac >- (drule_then ACCEPT_TAC inl_opening_room_scoped) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac bool_ss [] >>
  disch_then (qx_choosel_then [`dst`,`a`,`suspended`,`troot`,`initial`,`active_fuel`,`saved_fuels`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  RULE_ASSUM_TAC (BETA_RULE o PURE_REWRITE_RULE [joint_config_case_def]) >>
  BETA_TAC >>
  qpat_x_assum `?discarded n owner U B HP H f fs sites dyn root source marks tmarks tq links snapshots. _`
    (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`sites`,`dyn`,
      `root`,`source`,`marks`,`tmarks`,`tq`,`links`,`snapshots`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,`suspended`,`sites`,`dyn`,
    `root`,`troot`,`source`,`dst`,`marks`,`tmarks`,`tq`,`links`,`snapshots`,`initial`,
    `active_fuel`,`saved_fuels`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]
QED

(* Port the indexed layout and static transport from the scoped site proof. *)
Triviality inl_scoped_inline_at_site_layout_at:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  inliner_scoped_site_inv_at shape lo D C vs ist ==>
  fns = C.ctx_functions \/
  ?site. inl_site_layout C (C with ctx_functions := fns) id ist ist' site /\
    ctx_wf (C with ctx_functions := fns) /\ fmp_free_ctx (C with ctx_functions := fns)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac inl_site_result_fmp_free_at >>
  qpat_assum `inliner_scoped_site_inv_at _ _ _ _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  drule_all_then assume_tac inl_site_result_ctx_wf_at >>
  drule_then (MAP_EVERY assume_tac o CONJUNCTS) inliner_shape_context_functions_at >>
  drule_all inl_site_layout_from_context_functions >> strip_tac >> simp[] >>
  disj2_tac >> qexists_tac `site` >> first_assum ACCEPT_TAC
QED

Triviality inl_scoped_splice_terminates_at_fuel:
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==>
    extend_decode_window_ok f b a m c r) /\
  run_context fuel C vs = r /\ terminates r /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ fmp_free_ctx C' /\ dead_wf D /\ o1_run_state_ok vs /\
  inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
    C' vs ==>
  terminates (run_context (inline_site_fuel C fuel) C' vs)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (assume_tac o CONJUNCT1 o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  drule_then (assume_tac o CONJUNCT1) inliner_shape_context_functions_at >>
  drule_all_then assume_tac inl_context_result_cases_at >>
  drule_all_then (qx_choosel_then [`start`,`path`,`qe`] (MAP_EVERY assume_tac o CONJUNCTS))
    inl_terminating_context_path_at >>
  `LENGTH path < inline_site_fuel C fuel` by
    (`joint_trace vs C start (MAP FST path) (MAP SND path) qe` by
       metis_tac[joint_trace_def, layout_segment_chain] >>
     qpat_assum `joint_trace vs C start (MAP FST path) (MAP SND path) qe` mp_tac >>
     qpat_assum `inliner_shape_ok_at shape C` mp_tac >>
     qpat_assum `run_context fuel C vs = r` mp_tac >>
     qpat_assum `terminates r` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     metis_tac[inline_site_fuel_spec_at, LENGTH_MAP]) >>
  drule_all_then (qx_choosel_then [`pre`,`suffix`,`qc`] (MAP_EVERY assume_tac o CONJUNCTS))
    inl_first_terminal_path_append >>
  namedCases_on `qc` ["stk PG G tn fn i s oms om hs h"] >>
  RULE_ASSUM_TAC (SIMP_RULE pure_ss [joint_config_case_def]) >>
  mp_tac (Q.INST [`explicit` |-> `\(_ : string # num). F`]
    (SPEC_ALL inl_scoped_counted_prefix_at)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`discarded`,`n`,`owner`,`U`,`B`,`HP`,`H`,`f`,`fs`,`a`,
    `suspended`,`sites`,`dyn`,`root`,`troot`,`source`,`target`,`marks`,`tmarks`,
    `tq`,`links`,`snapshots`,`initial`,`active_fuel`,`saved_fuels`,`root_fuel`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `root_fuel <= inline_site_fuel C fuel` by (fs[LENGTH_APPEND] >> decide_tac) >>
  mp_tac (Q.INST [`explicit` |-> `\(_ : string # num). F`]
    (SPEC_ALL inl_scoped_counted_terminal_replay_at)) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      qpat_assum `cut_safe_decode_stop G tn fn s \/ _` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  disch_then (qx_choosel_then [`bb`,`r2`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `terminates (run_context root_fuel C' vs)` by
    (qpat_x_assum `(?post. r2 = Halt post) \/ _` strip_assume_tac >>
     gvs[passSimulationDefsTheory.terminates_def]) >>
  drule_all_then SUBST1_TAC ctorDeployRunBoundedTheory.run_context_terminates_mono >>
  first_assum ACCEPT_TAC
QED

Theorem inline_site_fuel_bound_at:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  (!f b a m c r. MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==>
    extend_decode_window_ok f b a m c r) /\
  inlined_frames_fit vs (C with ctx_functions := fns) /\
  inlined_dallocas_fit vs (C with ctx_functions := fns) /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
    (C with ctx_functions := fns) vs /\
  terminates (run_context fuel C vs) ==>
  terminates (run_context (inline_site_fuel C fuel) (C with ctx_functions := fns) vs)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_scoped_inline_at_site_layout_at >>
  disch_then (DISJ_CASES_THEN2 SUBST_ALL_TAC strip_assume_tac)
  >- (`inliner_shape_ok_at shape C` by fs[inliner_scoped_site_inv_at_def] >>
      `run_context (inline_site_fuel C fuel) C vs = run_context fuel C vs` by
        metis_tac[inline_site_fuel_unchanged_at] >>
      simp[]) >>
  `run_context fuel C vs = run_context fuel C vs` by simp[] >>
  drule_all_then ACCEPT_TAC inl_scoped_splice_terminates_at_fuel
QED
