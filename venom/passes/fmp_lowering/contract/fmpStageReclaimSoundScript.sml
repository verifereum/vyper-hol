(*
 * Reclaim soundness for FmpLowering's stage simulation: the facts about
 * the source run and the reclaim analysis that let a restore drop sites
 * no live pointer uses.
 *
 * TOP-LEVEL:
 *   fmp_stage_frame_sites    - a frame_reachable state's sites lie between
 *                              fmp and its frontier, a frame's own above its
 *                              entry fmp and its parameters' below
 *   fmp_stage_covers_step    - an ordinary step keeps base coverage
 *   fmp_stage_covers_dalloca - a DALLOCA step keeps it, with its new site
 *   fmp_stage_covers_phis    - block entry keeps it
 *   fmp_stage_live_edge      - a variable live after a successor's PHIs is
 *                              its PHI operand's or live itself at the
 *                              predecessor's terminator
 *   fmp_stage_out_not_kept   - a DALLOCA's output is not on the analysis
 *                              stack before it
 *   fmp_source_memory        - a reachable source state's DALLOCA can't
 *                              wrap, and its fmp is above the initial one
 *)
Theory fmpStageReclaimSound
Ancestors
  fmpStageRel ptrStaticDiscipline cfgWf venomWf livenessProofs
  ptrDisciplineEmptyTaint lowerDloadPtrSourceInv lowerDloadPtrRawReachable
  o1PassContract unitMemInv venomExecSemantics venomState contextCodegenRel
  list venomInst opcodeClass words finite_map arithmetic
  frameAllocationOwnership ptrDiscipline
  concretizeAnalysisRoots fmpAliasProps fmpAliasDefs livenessTransferProofs
  ctxLookupAgreeHelpers pointerClosure pointerConfinedDefs pred_set
  dftCommutation
  fmpReclaimDefs fmpRestoreCheck venomExecProofs While basePtrProofs
  fnBlockPlanStaticOffsetLive fnPlanLineageLiveness fnBlockPlanStatic
  pair indexedLists livenessDefs venomFnInstsProofs fnLineageStatic
  fmpLowerReclaimPlan venomWfProps removeUnusedProofs
  fnFrameSinglePred fmpStageReclaimFresh fnFrameStepsPhi
  fmpEntryRootPhase makeSsaCurrentLiveTransport relation
  fmpRestoreEraseProps fmpRestoreErasePlan fmpLowerReclaimPlan o1FrameLockstep
  fmpSourceRestoreCertificate fmpSourceErasedPoint fmpSourceSiteCuts fmpRestoreEraseShape
  fmpLedgerProps[qualified]
  venomInstProofs1 dftGasInvCallPartner dftGasInvSSAProbe occurrenceOrigin
  passSimulationProofs fmpStepStructural rich_list fmpReclaimProps fmpAnalysisDefs
  o1SafeUpto concretizeLayoutCutSafe gasOracleReplay
  contextActiveInstProps fmpRestoreRuntime rawReachableFmp venomInstProps
  o1PassLift fmpRestoreErase

Theorem fmp_source_memory:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s ==>
  dalloca_no_wrap inst s /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp
Proof
  strip_tac >>
  `mem_inv (static_mem_ok eom) C vs /\ o1_ctx_shape C` by
    gvs[fmp_stage_ctx_def, o1_inv_def, o1_static_inv_def] >>
  drule_all mem_inv_frame_reachable >> simp[static_mem_ok_def]
QED

Theorem fmp_source_opcodes[local]:
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s ==>
  inst.inst_opcode <> ALLOCA /\
  (pre_fmp_opcode inst.inst_opcode \/
   (inst.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn))
Proof
  strip_tac >>
  drule_all lowerDloadPtrRawReachableTheory.frame_reachable_raw_certificate >>
  strip_tac >>
  `o1_fn_row 3 fn` by gvs[EVERY_MEM] >>
  `MEM inst (fn_insts fn)` by
    (gvs[active_inst_def, fn_insts_def, fn_insts_blocks_MEM] >>
     metis_tac[MEM_EL]) >>
  gvs[o1_fn_row_def, fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem fmp_eval_phis_frontier[local]:
  !s t. eval_phis s insts = OK t ==> t.vs_fmp = s.vs_fmp
Proof
  Induct_on `insts` >- simp[eval_phis_def] >>
  qx_gen_tac `inst` >> rpt gen_tac >> simp[Once eval_phis_def] >>
  Cases_on `inst.inst_opcode = PHI` >> simp[] >>
  gvs[AllCaseEqs(), update_var_def] >> strip_tac >> gvs[] >>
  first_x_assum drule >> simp[]
QED

Theorem fmp_enters_block_frontier:
  enters_block fn s t ==> t.vs_fmp = s.vs_fmp
Proof
  rw[enters_block_def] >> drule fmp_eval_phis_frontier >> simp[]
QED

Theorem fmp_source_return[local]:
  inst.inst_opcode <> INVOKE /\ pre_fmp_opcode inst.inst_opcode /\
  step_inst fuel C inst s = IntRet ret t ==>
  t = s /\ ret.iret_adopt_fmp = NONE
Proof
  strip_tac >> gvs[step_inst_non_invoke] >>
  drule step_inst_base_intret_opcodes >>
  gvs[fmpRestoreCheckTheory.pre_fmp_opcode_def] >> strip_tac >>
  gvs[step_inst_base_def, AllCaseEqs()]
QED

Theorem fmp_return_caller_frontier[local]:
  ret.iret_adopt_fmp = NONE /\
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state caller callee)) = SOME t ==>
  t.vs_fmp = caller.vs_fmp
Proof
  strip_tac >> drule bind_outputs_allocation_frame >>
  simp[adopt_return_fmp_def, merge_callee_state_def]
QED

Theorem fmp_source_nonalloc_frontier:
  inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> ALLOCA /\
  inst.inst_opcode <> DALLOCA /\ pre_fmp_opcode inst.inst_opcode /\
  step_inst fuel C inst s = OK t ==>
  t.vs_fmp = s.vs_fmp
Proof
  strip_tac >> irule allocation_free_step_fmp_ok >>
  gvs[allocation_free_opcode_def, fmpRestoreCheckTheory.pre_fmp_opcode_def] >> metis_tac[]
QED

Theorem fmp_source_dalloca[local]:
  inst.inst_opcode = DALLOCA /\ dalloca_no_wrap inst s /\
  step_inst fuel C inst s = OK t ==>
  ?size_op sz out.
    inst.inst_operands = [size_op] /\ inst.inst_outputs = [out] /\
    eval_operand size_op s = SOME sz /\
    lookup_var out t = SOME s.vs_fmp /\
    w2n t.vs_fmp = w2n s.vs_fmp + ceil32 (w2n sz)
Proof
  strip_tac >>
  gvs[step_inst_non_invoke, step_inst_base_def, AllCaseEqs()] >>
  gvs[unitTransformDefsTheory.dalloca_no_wrap_def] >>
  simp[update_var_def, lookup_var_def, FLOOKUP_UPDATE, word_add_n2w,
       w2n_n2w] >>
  simp[w2n_add_2]
QED

Theorem fmp_source_step_frontier[local]:
  inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> ALLOCA /\
  pre_fmp_opcode inst.inst_opcode /\ dalloca_no_wrap inst s /\
  step_inst fuel C inst s = OK t ==>
  w2n s.vs_fmp <= w2n t.vs_fmp
Proof
  strip_tac >> Cases_on `inst.inst_opcode = DALLOCA`
  >- (drule_all fmp_source_dalloca >> strip_tac >> simp[]) >>
  drule_all fmp_source_nonalloc_frontier >> simp[]
QED

Theorem fmp_sites_out[local]:
  prov_sites P G /\ param_sites P PG /\
  inst.inst_opcode <> ALLOCA /\
  (inst.inst_opcode = DALLOCA ==>
    !site. out_prov PG G inst s' = SOME site ==> P site) /\
  out_prov PG G inst s' = SOME site ==> P site
Proof
  strip_tac >> Cases_on `inst.inst_opcode = DALLOCA`
  >- metis_tac[] >>
  qpat_x_assum `out_prov _ _ _ _ = _` mp_tac >>
  simp[out_prov_def] >>
  Cases_on `inst.inst_opcode = PARAM` >> simp[]
  >- (gvs[AllCaseEqs(), param_sites_def] >> metis_tac[MEM_EL]) >>
  Cases_on `inst.inst_opcode = ADD \/ inst.inst_opcode = SUB \/
            inst.inst_opcode = ASSIGN` >> simp[] >>
  metis_tac[prov_sites_first]
QED

Theorem fmp_sites_step:
  prov_sites P G /\ param_sites P PG /\
  inst.inst_opcode <> ALLOCA /\
  (inst.inst_opcode = DALLOCA ==>
    !site. out_prov PG G inst s' = SOME site ==> P site) ==>
  prov_sites P (step_prov PG G inst s')
Proof
  strip_tac >> simp[step_prov_def] >> irule prov_sites_set >>
  simp[] >> metis_tac[fmp_sites_out]
QED

Theorem reclaim_transfer_support[local]:
  MEM inst (fn_insts fn) /\
  ~MEM inst.inst_opcode [ALLOCA; BUMP] /\
  (!v id. MEM id (fmp_bases env v) ==> v IN fn_pv P fn) ==>
  !v id. MEM id (fmp_bases (fmp_base_transfer inst env) v) ==>
    v IN fn_pv P fn
Proof
  rpt strip_tac >>
  Cases_on `fmp_base_output inst` >>
  gvs[fmp_base_transfer_def, fmp_bases_accumulate]
  >- metis_tac[]
  >- metis_tac[] >>
  rename1 `fmp_base_output inst = SOME out` >>
  `inst.inst_outputs = [out]` by
    (gvs[fmp_base_output_def, fmp_single_output_def, AllCaseEqs()]) >>
  Cases_on `inst.inst_opcode = DALLOCA`
  >- (`out IN ptr_roots P fn` by
        (simp[ptr_roots_def] >> disj1_tac >> disj2_tac >>
         qexists `inst` >> simp[inst_output_def]) >>
      metis_tac[fn_pv_def, pointer_derived_vars_roots,
                ptr_roots_finite, SUBSET_DEF]) >>
  drule_at (Pos last) reclaim_generated_origin >> simp[] >> strip_tac >>
  simp[fn_pv_def] >> irule pointer_derived_vars_closed >>
  simp[ptr_roots_finite] >> qexistsl [`inst`, `u`] >>
  simp[] >> metis_tac[fn_pv_def]
QED

Theorem reclaim_sweep_support[local]:
  !insts env. EVERY (\i. MEM i (fn_insts fn) /\
      ~MEM i.inst_opcode [ALLOCA; BUMP]) insts /\
  (!v id. MEM id (fmp_bases env v) ==> v IN fn_pv P fn) ==>
  !v id. MEM id (fmp_bases (fmp_base_sweep insts env) v) ==>
    v IN fn_pv P fn
Proof
  Induct >> simp[fmp_base_sweep_def] >> rpt strip_tac >>
  rename1 `MEM i (fn_insts fn)` >>
  qpat_x_assum `!e. EVERY _ _ /\ _ ==> _`
    (qspec_then `fmp_base_transfer i env` mp_tac) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >>
      drule_at (Pos last) reclaim_transfer_support >> simp[] >>
      disch_then (qspecl_then [`fn`, `P`] mp_tac) >> simp[] >>
      metis_tac[]) >>
  disch_then irule >> goal_assum drule
QED

Theorem reclaim_iter_support[local]:
  !n env. EVERY (\i. MEM i (fn_insts fn) /\
      ~MEM i.inst_opcode [ALLOCA; BUMP]) insts /\
  (!v id. MEM id (fmp_bases env v) ==> v IN fn_pv P fn) ==>
  !v id. MEM id (fmp_bases (fmp_base_iter n insts env) v) ==>
    v IN fn_pv P fn
Proof
  Induct >> simp[fmp_base_iter_def] >> rpt gen_tac >> strip_tac >>
  IF_CASES_TAC >- gvs[] >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!e. EVERY _ _ /\ _ ==> _`
    (qspec_then `fmp_base_sweep insts env` mp_tac) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >>
      drule_at (Pos last) reclaim_sweep_support >>
      disch_then (qspecl_then [`fn`, `P`] mp_tac) >> simp[] >>
      metis_tac[]) >>
  disch_then irule >> goal_assum drule
QED

(* The analyzed instruction list may omit raw instructions. Support is
   still measured in the pointer closure of the raw function. *)
Theorem reclaim_analyze_list_support[local]:
  fmp_base_analyze insts = SOME env /\
  EVERY (\i. MEM i (fn_insts fn)) insts /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) /\
  pre_fmp_syntax_ok fn ==>
  !v id. MEM id (fmp_bases env v) ==> v IN fn_pv P fn
Proof
  simp[fmp_base_analyze_def] >> strip_tac >> gvs[] >>
  `EVERY (\i. MEM i (fn_insts fn) /\ ~MEM i.inst_opcode [ALLOCA; BUMP]) insts` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     `MEM i (fn_insts fn)` by gvs[EVERY_MEM] >>
     drule_all pre_fmp_syntax_ok_opcode >>
     gvs[EVERY_MEM, fmpRestoreCheckTheory.pre_fmp_opcode_def]) >>
  rpt strip_tac >>
  drule_at (Pos last) reclaim_iter_support >>
  disch_then (qspecl_then [`fn`, `P`] mp_tac) >> simp[fmp_bases_def]
QED

Theorem reclaim_analyze_support[local]:
  fmp_base_analyze (fn_insts fn) = SOME env /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) /\
  pre_fmp_syntax_ok fn ==>
  !v id. MEM id (fmp_bases env v) ==> v IN fn_pv P fn
Proof
  strip_tac >>
  `EVERY (\i. MEM i (fn_insts fn)) (fn_insts fn)` by simp[EVERY_MEM] >>
  metis_tac[reclaim_analyze_list_support]
QED

Theorem reclaim_arithmetic_member[local]:
  (!v id. MEM id (fmp_bases env v) ==> v IN fn_pv P fn) /\
  affine_pointer_ops fn (ptr_roots P fn) /\ MEM inst (fn_insts fn) /\
  (inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
  inst.inst_operands = [lhs;rhs] /\
  MEM id (fmp_operand_bases env lhs) ==>
  MEM id (fmp_generated_bases env inst)
Proof
  strip_tac >>
  `fmp_operand_bases env rhs = []` by
    (spose_not_then assume_tac >>
     `?j. MEM j (fmp_operand_bases env rhs)` by simp[MEMBER_NOT_EMPTY] >>
     Cases_on `lhs` >> gvs[fmp_operand_bases_def] >>
     Cases_on `rhs` >> gvs[fmp_operand_bases_def] >>
     gvs[affine_pointer_ops_def, fn_pv_def, fn_insts_def,
         fn_insts_blocks_MEM] >> metis_tac[]) >>
  gvs[fmp_generated_bases_def, fmp_arithmetic_bases_def] >>
  metis_tac[MEM]
QED

Theorem reclaim_operand_alias_bases[local]:
  (!v id. MEM id (fmp_bases env v) ==> v IN fn_pv P fn) /\
  affine_pointer_ops fn (ptr_roots P fn) /\ MEM inst (fn_insts fn) /\
  inst_wf inst /\
  (inst.inst_opcode = ASSIGN \/ inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
  MEM (Var u) inst.inst_operands /\ MEM id (fmp_bases env u) ==>
  MEM id (fmp_generated_bases env inst)
Proof
  strip_tac
  >- gvs[inst_wf_def, LENGTH_EQ_NUM_compute, fmp_generated_bases_def,
         fmp_operand_bases_def] >>
  qpat_x_assum `MEM (Var u) inst.inst_operands` mp_tac >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  rename1 `inst.inst_operands = [lhs;rhs]` >>
  (Cases_on `lhs = Var u` >> simp[]
   >- (`MEM id (fmp_operand_bases env lhs)` by simp[fmp_operand_bases_def] >>
       irule reclaim_arithmetic_member >> metis_tac[]) >>
   disch_tac >>
   `inst.inst_opcode = ADD` by
     (gvs[affine_pointer_ops_def, fn_pv_def, fn_insts_def, fn_insts_blocks_MEM] >>
      metis_tac[]) >>
   `fmp_operand_bases env lhs = []` by
     (spose_not_then assume_tac >>
      `?j. MEM j (fmp_operand_bases env lhs)` by simp[MEMBER_NOT_EMPTY] >>
      Cases_on `lhs` >> gvs[fmp_operand_bases_def, affine_pointer_ops_def,
          fn_pv_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
   gvs[fmp_generated_bases_def, fmp_arithmetic_bases_def, fmp_operand_bases_def] >>
   IF_CASES_TAC >> gvs[])
QED

Theorem reclaim_first_bases[local]:
  (!v id. MEM id (fmp_bases env v) ==> v IN fn_pv P fn) /\
  affine_pointer_ops fn (ptr_roots P fn) /\ MEM inst (fn_insts fn) /\
  inst_wf inst /\
  (inst.inst_opcode = ASSIGN \/ inst.inst_opcode = ADD \/ inst.inst_opcode = SUB) /\
  first_prov G inst.inst_operands = SOME site /\
  (!u. FLOOKUP G u = SOME site ==> MEM id (fmp_bases env u)) ==>
  MEM id (fmp_generated_bases env inst)
Proof
  strip_tac >> drule first_prov_origin >> strip_tac >>
  irule reclaim_operand_alias_bases >> metis_tac[]
QED

Theorem reclaim_set_covers[local]:
  fmp_frame_covers sm env eb lo G /\
  (!out b z c id. outs = [out] /\ p = SOME (b,z) /\
    FLOOKUP sm (b,z) = SOME (c,id) /\ eb <= b /\ c < lo ==>
    MEM id (fmp_bases env out)) ==>
  fmp_frame_covers sm env eb lo (set_prov G outs p)
Proof
  strip_tac >>
  Cases_on `outs` >> Cases_on `p` >>
  gvs[set_prov_def, fmp_frame_covers_def, FLOOKUP_DRESTRICT] >>
  qmatch_goalsub_rename_tac `case rest of [] => _ | _ => _` >>
  Cases_on `rest` >>
  gvs[set_prov_def, fmp_frame_covers_def, FLOOKUP_DRESTRICT,
      FLOOKUP_UPDATE, AllCaseEqs()] >> metis_tac[]
QED

Theorem fmp_stage_covers_step:
  fmp_base_analyze (fn_insts fn) = SOME env /\ fn_static_ptr_ok P fn /\
  fn_inst_wf fn /\ EVERY (\inst. inst.inst_opcode <> ALLOCA) (fn_insts fn) /\
  pre_fmp_syntax_ok fn /\
  wf_function fn /\ active_inst fn inst s /\
  ~is_terminator inst.inst_opcode /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; PHI] /\
  step_inst k C inst s = OK s1 /\
  fmp_frame_covers sm env eb lo G /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==> 0 < z) /\
  EVERY (\h. !b z. h = SOME (b,z) /\ 0 < z ==> b < eb) PG ==>
  fmp_frame_covers sm env eb lo (step_prov PG G inst s1)
Proof
  strip_tac >>
  `MEM inst (fn_insts fn)` by
    (gvs[contextCodegenRelTheory.active_inst_def, fn_insts_def,
         fn_insts_blocks_MEM] >> metis_tac[MEM_EL]) >>
  `inst.inst_opcode <> ALLOCA` by gvs[EVERY_MEM] >>
  `inst_wf inst` by
    (gvs[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  `!v id. MEM id (fmp_bases env v) ==> v IN fn_pv P fn` by
    metis_tac[reclaim_analyze_support] >>
  simp[step_prov_def] >> irule reclaim_set_covers >> simp[] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `inst.inst_opcode = PARAM`
  >- (gvs[out_prov_def, AllCaseEqs()] >>
      rename1 `inst.inst_operands = [Lit idx]` >>
      `0 < z` by metis_tac[] >>
      qpat_x_assum `EVERY _ PG` mp_tac >> simp[EVERY_EL] >>
      disch_then (qspec_then `w2n idx` mp_tac) >> simp[]) >>
  `first_prov G inst.inst_operands = SOME (b,z) /\
   (inst.inst_opcode = ASSIGN \/ inst.inst_opcode = ADD \/ inst.inst_opcode = SUB)` by
    (gvs[out_prov_def, AllCaseEqs()] >> metis_tac[]) >>
  (irule fmp_base_analyze_propagates >>
  qexistsl [`inst`, `fn_insts fn`] >>
  simp[fmp_base_output_def, fmp_single_output_def] >>
  irule reclaim_first_bases >> simp[] >> conj_tac
  >- (qexistsl [`G`, `(b,z)`] >> simp[] >>
      gvs[fmp_frame_covers_def] >> metis_tac[]) >>
  qexistsl [`P`, `fn`] >> gvs[fn_static_ptr_ok_def] >> gvs[])
QED

(* Only bindings that are live at the input are needed. In particular,
   a provenance hit for an output is never taken from its old binding. *)
Theorem fmp_source_step_live_origin[local]:
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fn_static_ptr_ok P fn /\ fn_inst_wf fn /\ pre_fmp_syntax_ok fn /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) /\
  MEM inst (fn_insts (strip_dalloca_restores fn)) /\ inst.inst_opcode <> PHI /\
  (!u. MEM (Var u) inst.inst_operands ==> MEM u live) /\
  (~MEM v inst.inst_outputs ==> MEM v live) /\
  FLOOKUP (step_prov PG G inst t) v = SOME (b,z) ==>
  (inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [v] /\
    out_prov PG G inst t = SOME (b,z)) \/
  (inst.inst_opcode = PARAM /\ MEM (SOME (b,z)) PG) \/
  (?u. MEM u live /\ FLOOKUP G u = SOME (b,z) /\
     !id. MEM id (fmp_bases env u) ==> MEM id (fmp_bases env v))
Proof
  strip_tac >>
  Cases_on `MEM v inst.inst_outputs`
  >- (gvs[step_prov_def, FLOOKUP_set_prov, AllCaseEqs()] >>
      Cases_on `inst.inst_opcode = DALLOCA` >- simp[] >>
      `MEM inst (fn_insts fn) /\ inst.inst_opcode <> ALLOCA` by
        gvs[strip_dalloca_restores_insts, MEM_FILTER, EVERY_MEM] >>
      Cases_on `inst.inst_opcode = PARAM`
      >- (gvs[out_prov_def, AllCaseEqs()] >> metis_tac[MEM_EL]) >>
      gvs[out_prov_def, AllCaseEqs()] >>
      drule first_prov_origin >> strip_tac >>
      rename1 `FLOOKUP G u = SOME (b,z)` >> qexists_tac `u` >>
      simp[] >> rpt strip_tac >>
      irule fmp_base_analyze_propagates >>
      qexistsl_tac [`inst`, `fn_insts (strip_dalloca_restores fn)`] >>
      simp[fmp_base_output_def, fmp_single_output_def] >>
      `!u id. MEM id (fmp_bases env u) ==> u IN fn_pv P fn` by
        (`EVERY (\i. MEM i (fn_insts fn)) (fn_insts (strip_dalloca_restores fn))` by
           simp[strip_dalloca_restores_insts, EVERY_MEM, MEM_FILTER] >>
         metis_tac[reclaim_analyze_list_support]) >>
      `affine_pointer_ops fn (ptr_roots P fn)` by fs[fn_static_ptr_ok_def] >>
      `inst_wf inst` by
        (fs[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
      irule reclaim_operand_alias_bases >> metis_tac[]) >>
  gvs[step_prov_def, FLOOKUP_set_prov] >> metis_tac[]
QED

Theorem reclaim_dalloca_output[local]:
  inst.inst_opcode = DALLOCA /\ step_inst k C inst s = OK s1 ==>
  ?out. inst.inst_outputs = [out] /\ lookup_var out s1 = SOME s.vs_fmp
Proof
  strip_tac >>
  gvs[step_inst_non_invoke] >>
  gvs[Once step_inst_base_def, AllCaseEqs(), update_var_def,
      lookup_var_def, FLOOKUP_UPDATE]
QED

Theorem fmp_stage_covers_dalloca:
  fmp_base_analyze (fn_insts fn) = SOME env /\ wf_function fn /\
  active_inst fn inst s /\ inst.inst_opcode = DALLOCA /\
  step_inst k C inst s = OK s1 /\
  fmp_frame_covers sm env eb lo G /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
     0 < z /\ b + z <= w2n s.vs_fmp /\ c + z <= lo) /\
  (!v b z. FLOOKUP G v = SOME (b,z) /\ 0 < z ==> b + z <= w2n s.vs_fmp) ==>
  fmp_frame_covers
    (if w2n s1.vs_fmp = w2n s.vs_fmp then sm
     else sm |+ ((w2n s.vs_fmp, w2n s1.vs_fmp - w2n s.vs_fmp),
                (lo, inst.inst_id)))
    env eb (lo + (w2n s1.vs_fmp - w2n s.vs_fmp))
    (step_prov PG G inst s1)
Proof
  strip_tac >>
  drule_all reclaim_dalloca_output >> strip_tac >>
  `MEM inst (fn_insts fn)` by
    (gvs[active_inst_def, fn_insts_def, fn_insts_blocks_MEM] >>
     metis_tac[MEM_EL]) >>
  `MEM inst.inst_id (fmp_bases env out)` by
    (irule fmp_base_analyze_propagates >>
     qexistsl [`inst`, `fn_insts fn`] >>
     simp[fmp_base_output_def, fmp_single_output_def,
          fmp_generated_bases_def]) >>
  gvs[step_prov_def, out_prov_def, set_prov_def] >>
  simp[fmp_frame_covers_def] >> rpt gen_tac >> strip_tac >>
  gvs[FLOOKUP_UPDATE, AllCaseEqs()]
  >- (Cases_on `s1.vs_fmp = s.vs_fmp` >>
      gvs[FLOOKUP_UPDATE] >>
      first_x_assum drule >> simp[]) >>
  Cases_on `s1.vs_fmp = s.vs_fmp`
  >- (gvs[fmp_frame_covers_def] >> metis_tac[]) >>
  gvs[FLOOKUP_UPDATE, AllCaseEqs()]
  >- (qpat_x_assum `!v b z. _` drule >> simp[] >>
      strip_tac >> gvs[]) >>
  qpat_assum `!b z c id. _` drule >> strip_tac >>
  gvs[fmp_frame_covers_def]
QED

Theorem reclaim_phi_alias_bases[local]:
  fmp_base_analyze insts = SOME env /\ MEM inst insts /\
  inst.inst_opcode = PHI /\ inst.inst_outputs = [out] /\
  resolve_phi lbl inst.inst_operands = SOME (Var u) /\
  MEM id (fmp_bases env u) ==>
  MEM id (fmp_bases env out)
Proof
  strip_tac >>
  `MEM (Var u) inst.inst_operands` by metis_tac[resolve_phi_MEM] >>
  irule fmp_base_analyze_propagates >>
  qexistsl_tac [`inst`, `insts`] >>
  simp[fmp_base_output_def, fmp_single_output_def,
       fmp_generated_bases_def, mem_foldl_list_union, MEM_MAP] >>
  metis_tac[fmp_operand_bases_def]
QED

Theorem covers_phi_bases[local]:
  fmp_base_analyze insts = SOME env /\ MEM inst insts /\
  inst.inst_opcode = PHI /\ inst.inst_outputs = [out] /\
  phi_prov prev G inst = SOME (b,z) /\
  fmp_frame_covers sm env eb lo G /\
  FLOOKUP sm (b,z) = SOME (c,id) /\ eb <= b /\ c < lo ==>
  MEM id (fmp_bases env out)
Proof
  rpt strip_tac >>
  gvs[phi_prov_def, AllCaseEqs()] >>
  rename1 `resolve_phi lbl inst.inst_operands = SOME op` >>
  Cases_on `op` >> gvs[op_prov_def] >>
  rename1 `FLOOKUP G u = SOME (b,z)` >>
  `MEM id (fmp_bases env u)` by metis_tac[fmp_frame_covers_def] >>
  irule reclaim_phi_alias_bases >> metis_tac[]
QED

Theorem covers_phis_list[local]:
  !insts. fmp_base_analyze allinsts = SOME env /\
  EVERY (\i. MEM i allinsts) insts /\
  fmp_frame_covers sm env eb lo G ==>
  fmp_frame_covers sm env eb lo (phis_prov prev G insts)
Proof
  Induct >> simp[phis_prov_def] >> rpt strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[phis_prov_def] >>
  `fmp_frame_covers sm env eb lo (phis_prov prev G insts)` by gvs[] >>
  Cases_on `h.inst_outputs`
  >- (gvs[set_prov_def, fmp_frame_covers_def, FLOOKUP_DRESTRICT] >>
      metis_tac[]) >>
  rename1 `h.inst_outputs = out::outs` >>
  Cases_on `outs`
  >- (Cases_on `phi_prov prev G h`
      >- (gvs[set_prov_def, fmp_frame_covers_def, FLOOKUP_DRESTRICT] >>
          metis_tac[]) >>
      simp[set_prov_def, fmp_frame_covers_def, FLOOKUP_UPDATE] >>
      rpt strip_tac >> Cases_on `out = v` >> gvs[]
      >- (irule covers_phi_bases >> metis_tac[]) >>
      metis_tac[fmp_frame_covers_def]) >>
  Cases_on `phi_prov prev G h` >>
  gvs[set_prov_def, fmp_frame_covers_def, FLOOKUP_DRESTRICT] >>
  metis_tac[]
QED

Theorem fmp_stage_covers_phis:
  fmp_base_analyze (fn_insts fn) = SOME env /\ wf_function fn /\
  fmp_frame_covers sm env eb lo G /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  fmp_frame_covers sm env eb lo (entry_prov fn s G)
Proof
  rpt strip_tac >> simp[entry_prov_def] >>
  irule covers_phis_list >>
  reverse conj_tac >- simp[] >>
  qexists_tac `fn_insts fn` >> simp[EVERY_MEM] >>
  drule lookup_block_mem >> strip_tac >>
  simp[venomInstTheory.fn_insts_def] >>
  metis_tac[venomInstTheory.fmp_fn_insts_blocks_intro]
QED

(* Unlike an unrestricted range fact, the old binding is a possible
   source only when no leading PHI writes the queried variable. *)
Theorem reclaim_phis_live_lookup[local]:
  !insts. FLOOKUP (phis_prov (SOME pl) G insts) v = SOME site ==>
  (EVERY (\q. ~MEM v q.inst_outputs) (collect_phis insts) /\
   FLOOKUP G v = SOME site) \/
  (?q u. MEM q (collect_phis insts) /\ q.inst_outputs = [v] /\
         resolve_phi pl q.inst_operands = SOME (Var u) /\
         FLOOKUP G u = SOME site)
Proof
  Induct >> simp[phis_prov_def, collect_phis_def] >>
  qx_gen_tac `h` >>
  Cases_on `h.inst_opcode = PHI` >> simp[FLOOKUP_set_prov] >>
  Cases_on `MEM v h.inst_outputs`
  >- (simp[] >> Cases_on `h.inst_outputs = [v]` >> simp[phi_prov_def] >>
      Cases_on `resolve_phi pl h.inst_operands` >> simp[] >>
      rename1 `resolve_phi pl h.inst_operands = SOME op` >>
      Cases_on `op` >> simp[op_prov_def] >> metis_tac[]) >>
  simp[] >> metis_tac[]
QED

Theorem fmp_source_phi_live_origin[local]:
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  ssa_form fn /\ t.vs_prev_bb = SOME pl /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb (strip_dalloca_restores fn).fn_blocks = SOME eb /\
  collect_phis eb.bb_instructions = collect_phis bb.bb_instructions /\
  ((?phi. MEM phi (collect_phis eb.bb_instructions) /\ MEM v phi.inst_outputs /\
          !u. resolve_phi pl phi.inst_operands = SOME (Var u) ==> MEM u live) \/
   (MEM v live /\ EVERY (\q. ~MEM v q.inst_outputs) (collect_phis eb.bb_instructions))) /\
  FLOOKUP (entry_prov fn t G) v = SOME (b,z) ==>
  ?u. MEM u live /\ FLOOKUP G u = SOME (b,z) /\
      !id. MEM id (fmp_bases env u) ==> MEM id (fmp_bases env v)
Proof
  strip_tac >> gvs[entry_prov_def] >> drule reclaim_phis_live_lookup >> strip_tac
  >- (gvs[EVERY_MEM] >> metis_tac[])
  >- (rename1 `FLOOKUP G u = SOME (b,z)` >>
      rename1 `resolve_phi pl q.inst_operands = SOME (Var u)` >>
      `MEM q eb.bb_instructions /\ q.inst_opcode = PHI` by
        metis_tac[collect_phis_mem] >>
      `MEM u live` by
        (`MEM q (fn_insts_blocks fn.fn_blocks) /\
          MEM phi (fn_insts_blocks fn.fn_blocks)` by
           metis_tac[lookup_block_mem, collect_phis_mem, fmp_fn_insts_blocks_intro] >>
         `q = phi` by metis_tac[ssa_outputs_same_inst, MEM] >> gvs[]) >>
      qexists_tac `u` >> simp[] >> rpt strip_tac >>
      `MEM q (fn_insts (strip_dalloca_restores fn))` by
        metis_tac[fn_insts_def, lookup_block_mem, fmp_fn_insts_blocks_intro] >>
      irule reclaim_phi_alias_bases >> metis_tac[]) >>
  gvs[EVERY_MEM] >> metis_tac[MEM]
QED

Theorem fmp_ready_phi_other_source[local]:
  fmp_phi_ready_block live bb /\
  MEM phi (collect_phis bb.bb_instructions) /\
  LENGTH phi.inst_outputs = 1 /\ MEM v phi.inst_outputs /\
  MEM v (live_vars_at live bb.bb_label
    (LENGTH (collect_phis bb.bb_instructions))) /\
  MEM u (inst_uses phi) /\ u <> v ==>
  EVERY (\q. ~MEM u q.inst_outputs) (collect_phis bb.bb_instructions)
Proof
  strip_tac >>
  `phi.inst_outputs = [v]` by
    (Cases_on `phi.inst_outputs` >> gvs[] >>
     rename1 `LENGTH rest = 0` >> Cases_on `rest` >> gvs[]) >>
  gvs[fmp_phi_ready_block_def, EVERY_MEM] >>
  first_x_assum (qspec_then `phi` mp_tac) >> simp[] >>
  disch_then (qspec_then `u` mp_tac) >> simp[]
QED

Theorem fmp_ready_phi_earliest_source[local]:
  wf_function fn /\ fn_inst_wf fn /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  fmp_phi_ready_block (liveness_analyze fn) bb /\
  MEM v (live_vars_at (liveness_analyze fn) lbl
    (LENGTH (collect_phis bb.bb_instructions))) /\
  j < LENGTH (collect_phis bb.bb_instructions) /\
  MEM v (EL j (collect_phis bb.bb_instructions)).inst_outputs /\
  (!k. k < j ==> ~MEM v (EL k (collect_phis bb.bb_instructions)).inst_outputs) /\
  resolve_phi pred (EL j (collect_phis bb.bb_instructions)).inst_operands = SOME (Var u) ==>
  MEM u (live_vars_at (liveness_analyze fn) lbl 0)
Proof
  strip_tac >>
  `bb.bb_label = lbl` by metis_tac[lookup_block_label] >>
  `EL j (collect_phis bb.bb_instructions) = EL j bb.bb_instructions /\
   (EL j bb.bb_instructions).inst_opcode = PHI` by
    metis_tac[collect_phis_index] >>
  `j < LENGTH bb.bb_instructions` by
    metis_tac[current_collect_phis_length, arithmeticTheory.LESS_LESS_EQ_TRANS] >>
  `MEM u (inst_uses (EL j bb.bb_instructions))` by
    metis_tac[resolve_phi_MEM, operand_var_in_inst_uses] >>
  `MEM u (live_vars_at (liveness_analyze fn) lbl j)` by
    (drule live_vars_at_uses >> simp[] >> disch_then irule >> metis_tac[]) >>
  `!k. k < j ==> ~MEM u (inst_defs (EL k bb.bb_instructions))` by
    (Cases_on `u = v`
     >- (gvs[inst_defs_def] >> rpt strip_tac >>
         `k < LENGTH (collect_phis bb.bb_instructions)` by decide_tac >>
         metis_tac[collect_phis_index]) >>
     `inst_wf (EL j bb.bb_instructions)` by
       metis_tac[fn_inst_wf_def, lookup_block_mem, EL_MEM] >>
     `LENGTH (EL j bb.bb_instructions).inst_outputs = 1` by
       gvs[inst_wf_def] >>
     `EVERY (\q. ~MEM u q.inst_outputs) (collect_phis bb.bb_instructions)` by
       (irule fmp_ready_phi_other_source >> goal_assum (drule_at Any) >>
        qexistsl_tac [`liveness_analyze fn`, `v`] >> simp[] >> metis_tac[EL_MEM]) >>
     rpt strip_tac >>
     `k < LENGTH (collect_phis bb.bb_instructions)` by decide_tac >>
     `EL k (collect_phis bb.bb_instructions) = EL k bb.bb_instructions` by
       metis_tac[collect_phis_index] >>
     `MEM (EL k bb.bb_instructions) (collect_phis bb.bb_instructions)` by
       metis_tac[EL_MEM] >>
     gvs[EVERY_MEM, inst_defs_def] >> metis_tac[]) >>
  drule live_vars_at_propagate_range >> simp[] >> disch_then irule >>
  simp[] >> qexists_tac `j` >> simp[]
QED

Theorem fmp_ready_phi_witness[local]:
  wf_function fn /\ fn_inst_wf fn /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  fmp_phi_ready_block (liveness_analyze fn) bb /\
  MEM v (live_vars_at (liveness_analyze fn) lbl
    (LENGTH (collect_phis bb.bb_instructions))) /\
  (?phi. MEM phi (collect_phis bb.bb_instructions) /\ MEM v phi.inst_outputs) ==>
  ?phi. MEM phi (collect_phis bb.bb_instructions) /\ MEM v phi.inst_outputs /\
    !pred u. resolve_phi pred phi.inst_operands = SOME (Var u) ==>
      MEM u (live_vars_at (liveness_analyze fn) lbl 0)
Proof
  strip_tac >>
  `?j. j < LENGTH (collect_phis bb.bb_instructions) /\
       MEM v (EL j (collect_phis bb.bb_instructions)).inst_outputs` by
    metis_tac[MEM_EL] >>
  rename1 `j < LENGTH (collect_phis bb.bb_instructions)` >>
  `?m. (m < LENGTH (collect_phis bb.bb_instructions) /\
         MEM v (EL m (collect_phis bb.bb_instructions)).inst_outputs) /\
       !k. k < m ==> ~(k < LENGTH (collect_phis bb.bb_instructions) /\
         MEM v (EL k (collect_phis bb.bb_instructions)).inst_outputs)` by
    (ho_match_mp_tac arithmeticTheory.WOP >> qexists_tac `j` >> simp[]) >>
  qpat_x_assum `j < LENGTH _` kall_tac >>
  qpat_x_assum `MEM v (EL j _).inst_outputs` kall_tac >>
  rename1 `m < LENGTH (collect_phis bb.bb_instructions)` >>
  qexists_tac `EL m (collect_phis bb.bb_instructions)` >>
  simp[EL_MEM] >> rpt strip_tac >>
  irule fmp_ready_phi_earliest_source >>
  goal_assum (drule_at Any) >> simp[] >>
  qexistsl_tac [`m`, `pred`, `v`] >> simp[] >> rpt strip_tac >>
  first_x_assum (qspec_then `k` mp_tac) >> simp[]
QED

Theorem fmp_ready_source_index[local]:
  fmp_phi_ready_block live bb /\
  MEM phi (collect_phis bb.bb_instructions) /\
  MEM u (MAP SND (phi_pairs phi.inst_operands)) ==>
  ?j. j < LENGTH (collect_phis bb.bb_instructions) /\
    (EL j (collect_phis bb.bb_instructions)).inst_operands = phi.inst_operands /\
    (!i. j < i /\ i < LENGTH (collect_phis bb.bb_instructions) ==>
      ~MEM u (MAP SND (phi_pairs
        (EL i (collect_phis bb.bb_instructions)).inst_operands)))
Proof
  strip_tac >>
  qabbrev_tac `phis = collect_phis bb.bb_instructions` >>
  qabbrev_tac `readers = {i | i < LENGTH phis /\
    MEM u (MAP SND (phi_pairs (EL i phis).inst_operands))}` >>
  `FINITE readers` by
    (irule SUBSET_FINITE_I >> qexists_tac `set (COUNT_LIST (LENGTH phis))` >>
     simp[Abbr `readers`, SUBSET_DEF, MEM_COUNT_LIST]) >>
  `readers <> {}` by
    (simp[EXTENSION, Abbr `readers`] >> metis_tac[MEM_EL]) >>
  `MAX_SET readers IN readers` by simp[MAX_SET_IN_SET] >>
  qexists_tac `MAX_SET readers` >>
  `MAX_SET readers < LENGTH phis /\
   MEM u (MAP SND (phi_pairs (EL (MAX_SET readers) phis).inst_operands))`
    by fs[Abbr `readers`] >>
  simp[] >> conj_tac
  >- (`MEM u (inst_uses phi) /\ MEM u (inst_uses (EL (MAX_SET readers) phis))`
        by metis_tac[inst_uses_def, phi_pairs_mem_operand_vars] >>
      gvs[fmp_phi_ready_block_def, EVERY_MEM, Abbr `phis`] >>
      metis_tac[EL_MEM]) >>
  rpt strip_tac >>
  `i IN readers` by simp[Abbr `readers`] >>
  `i <= MAX_SET readers` by (irule MAX_SET_PROPERTY >> simp[]) >>
  decide_tac
QED

Theorem fmp_ready_selected_input[local]:
  wf_function fn /\ fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
  fmp_phi_ready_block (liveness_analyze fn) bb /\
  MEM phi (collect_phis bb.bb_instructions) /\
  resolve_phi pred phi.inst_operands = SOME (Var u) /\ MEM u live ==>
  MEM u (input_vars_from pred bb.bb_instructions live)
Proof
  strip_tac >>
  `MEM phi bb.bb_instructions /\ phi.inst_opcode = PHI`
    by metis_tac[collect_phis_mem] >>
  `inst_wf phi` by metis_tac[fn_inst_wf_def] >>
  `phi_well_formed phi.inst_operands` by gvs[inst_wf_def] >>
  drule phi_resolve_find_pairs >>
  disch_then (qspec_then `pred` mp_tac) >>
  Cases_on `FIND (\(l,w). l = pred) (phi_pairs phi.inst_operands)` >>
  gvs[] >> rename1 `FIND _ _ = SOME found` >> Cases_on `found` >> gvs[] >> strip_tac >> gvs[] >>
  rename1 `FIND _ _ = SOME (label,u)` >>
  `label = pred` by (drule venomInstTheory.FIND_P >> simp[]) >> gvs[] >>
  `MEM u (MAP SND (phi_pairs phi.inst_operands))`
    by (drule venomInstTheory.FIND_MEM >> simp[MEM_MAP] >> metis_tac[SND]) >>
  rename1 `resolve_phi pred _ = _` >>
  drule_all_then (qx_choose_then `j` strip_assume_tac) fmp_ready_source_index >>
  qabbrev_tac `phis = collect_phis bb.bb_instructions` >>
  qabbrev_tac `items = MAPi (\i p. (i,p)) phis` >>
  `!i p. MEM (i,p) (DROP j items) <=>
    j <= i /\ i < LENGTH phis /\ p = EL i phis` by
    (simp[MEM_DROP, Abbr `items`, LENGTH_MAPi] >>
     rpt gen_tac >> eq_tac
     >- (disch_then (qx_choose_then `offset` strip_assume_tac) >>
         `EL (j + offset) (MAPi (\i p. (i,p)) phis) =
          (j + offset, EL (j + offset) phis)`
           by simp[EL_MAPi] >>
         gvs[] >> decide_tac) >>
     strip_tac >> qexists_tac `i - j` >>
     `j + (i - j) = i /\ i - j + j = i` by decide_tac >>
     simp[EL_MAPi]) >>
  qabbrev_tac `phi_step = \(om,mm) (i:num,p).
    (FOLDL (\m (l,w). m |+ (w,i)) om (phi_pairs p.inst_operands),
     case FIND (\(l,w). l = pred) (phi_pairs p.inst_operands) of
       NONE => mm | SOME (_,w) => mm |+ (i,w))` >>
  Cases_on `FOLDL phi_step (FEMPTY,FEMPTY) (TAKE j items)` >>
  rename1 `FOLDL phi_step _ _ = (om,mm)` >>
  `build_phi_maps pred phis = FOLDL phi_step (om,mm) (DROP j items)` by
    (`FOLDL phi_step (FEMPTY,FEMPTY) items =
      FOLDL phi_step (FOLDL phi_step (FEMPTY,FEMPTY) (TAKE j items)) (DROP j items)`
        by simp[GSYM FOLDL_APPEND] >>
     fs[build_phi_maps_def, Abbr `items`, Abbr `phi_step`]) >>
  `FLOOKUP (FST (build_phi_maps pred phis)) u = SOME j /\
   FLOOKUP (SND (build_phi_maps pred phis)) j = SOME u` by
    (asm_rewrite_tac[] >> qunabbrev_tac `phi_step` >>
     irule phi_maps_fold_selected >> conj_tac
     >- (simp[EVERY_MEM, FORALL_PROD] >>
         qx_gen_tac `idx` >> rpt strip_tac >>
         Cases_on `idx = j` >> gvs[] >>
         `j < idx` by decide_tac >> metis_tac[]) >>
     disj1_tac >> simp[MEM_MAP, EXISTS_PROD] >>
     qexists_tac `EL j phis` >> simp[]) >>
  irule input_vars_from_trigger_maps >>
  qexistsl_tac [`j`, `SND (build_phi_maps pred phis)`,
    `FST (build_phi_maps pred phis)`, `u`] >>
  simp[Abbr `phis`]
QED

Theorem fmp_ready_nonphi_input[local]:
  wf_function fn /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  bb.bb_label = lbl /\ fmp_phi_ready_block (liveness_analyze fn) bb /\
  MEM v (live_vars_at (liveness_analyze fn) lbl
    (LENGTH (collect_phis bb.bb_instructions))) /\
  EVERY (\q. ~MEM v q.inst_outputs) (collect_phis bb.bb_instructions) ==>
  MEM v (input_vars_from pred bb.bb_instructions
    (live_vars_at (liveness_analyze fn) lbl 0))
Proof
  strip_tac >> irule input_vars_from_non_phi >> conj_tac
  >~ [`!inst. MEM inst (collect_phis bb.bb_instructions) ==> ~MEM v (MAP SND (phi_pairs inst.inst_operands))`]
  >- (gvs[fmp_phi_ready_block_def, EVERY_MEM, inst_uses_def] >>
      metis_tac[phi_pairs_mem_operand_vars]) >>
  drule live_vars_at_propagate_range >> simp[] >>
  disch_then irule >> simp[] >>
  qexists_tac `LENGTH (collect_phis bb.bb_instructions)` >>
  simp[current_collect_phis_length] >> rpt strip_tac >>
  drule collect_phis_index >> strip_tac >>
  gvs[EVERY_MEM, inst_defs_def] >> metis_tac[EL_MEM]
QED

Theorem fmp_input_at_terminator[local]:
  wf_function fn /\ fn_inst_wf fn /\
  MEM pl (cfg_analyze fn).cfg_dfs_pre /\
  MEM sl (cfg_analyze fn).cfg_dfs_pre /\
  MEM sl (cfg_succs_of (cfg_analyze fn) pl) /\
  lookup_block pl fn.fn_blocks = SOME pbb /\
  lookup_block sl fn.fn_blocks = SOME sbb /\
  pbb.bb_instructions <> [] /\
  MEM x (input_vars_from pl sbb.bb_instructions
    (live_vars_at (liveness_analyze fn) sl 0)) ==>
  MEM x (live_vars_at (liveness_analyze fn) pl
    (PRE (LENGTH pbb.bb_instructions)))
Proof
  strip_tac >>
  `cfg_reachable_of (cfg_analyze fn) pl` by
    (drule cfgAnalysisPropsTheory.cfg_analyze_reachable_sets >>
     simp[pred_setTheory.EXTENSION] >> metis_tac[]) >>
  `MEM x (live_vars_at (liveness_analyze fn) pl
     (LENGTH pbb.bb_instructions))` by
    (drule_all analyzed_live_out_edge_subset >>
     simp[pred_setTheory.SUBSET_DEF]) >>
  `MEM pbb fn.fn_blocks` by
    metis_tac[livenessTransferProofsTheory.lookup_block_mem] >>
  `bb_well_formed pbb` by gvs[wf_function_def] >>
  `inst_wf (LAST pbb.bb_instructions)` by
    metis_tac[fn_inst_wf_def, rich_listTheory.MEM_LAST_NOT_NIL] >>
  `(LAST pbb.bb_instructions).inst_outputs = []` by
    metis_tac[venomExecProofsTheory.terminator_no_outputs, bb_well_formed_def] >>
  drule live_vars_at_propagate >> simp[] >> disch_then irule >>
  `0 < LENGTH pbb.bb_instructions` by
    (Cases_on `pbb.bb_instructions` >> gvs[]) >>
  `SUC (PRE (LENGTH pbb.bb_instructions)) = LENGTH pbb.bb_instructions` by decide_tac >>
  simp[inst_defs_def, GSYM LAST_EL]
QED

Theorem fmp_stage_live_edge:
  wf_function fn /\ fn_inst_wf fn /\
  fmp_reclaim_states infos fn = SOME states /\
  MEM pl (cfg_analyze fn).cfg_dfs_pre /\
  MEM sl (cfg_analyze fn).cfg_dfs_pre /\
  MEM sl (cfg_succs_of (cfg_analyze fn) pl) /\
  lookup_block pl fn.fn_blocks = SOME pbb /\
  lookup_block sl fn.fn_blocks = SOME sbb /\
  pbb.bb_instructions <> [] /\
  MEM v (live_vars_at (liveness_analyze fn) sl
           (phi_prefix_length sbb.bb_instructions)) ==>
  (?phi. MEM phi (collect_phis sbb.bb_instructions) /\
         MEM v phi.inst_outputs /\
         !u. resolve_phi pl phi.inst_operands = SOME (Var u) ==>
             MEM u (live_vars_at (liveness_analyze fn) pl
                      (PRE (LENGTH pbb.bb_instructions)))) \/
  (MEM v (live_vars_at (liveness_analyze fn) pl
            (PRE (LENGTH pbb.bb_instructions))) /\
   EVERY (\q. ~MEM v q.inst_outputs) (collect_phis sbb.bb_instructions))
Proof
  strip_tac >>
  `MEM sbb fn.fn_blocks /\ sbb.bb_label = sl` by
    metis_tac[lookup_block_mem, lookup_block_label] >>
  `fmp_phi_ready_block (liveness_analyze fn) sbb` by
    (drule fmp_reclaim_states_phi_ready >> simp[EVERY_MEM]) >>
  `MEM v (live_vars_at (liveness_analyze fn) sl
    (LENGTH (collect_phis sbb.bb_instructions)))` by
    metis_tac[regional_collect_phis_length] >>
  Cases_on `?phi. MEM phi (collect_phis sbb.bb_instructions) /\
                     MEM v phi.inst_outputs`
  >- (disj1_tac >>
      drule_all fmp_ready_phi_witness >> strip_tac >>
      rename1 `MEM phi (collect_phis sbb.bb_instructions)` >>
      qexists_tac `phi` >> simp[] >> rpt strip_tac >>
      irule fmp_input_at_terminator >>
      goal_assum (drule_at Any) >> simp[] >>
      metis_tac[fmp_ready_selected_input]) >>
  `EVERY (\q. ~MEM v q.inst_outputs) (collect_phis sbb.bb_instructions)` by
    (gvs[EVERY_MEM] >> metis_tac[]) >>
  disj2_tac >> simp[] >>
  irule fmp_input_at_terminator >>
  goal_assum (drule_at Any) >> simp[] >>
  metis_tac[fmp_ready_nonphi_input]
QED

Theorem fmp_reclaim_edge_before_touch[local]:
  wf_function fn /\ all_reachable fn /\
  fmp_reclaim_states infos fn = SOME states /\
  fmp_base_analyze (fn_insts fn) = SOME env /\
  fn_cfg_edge fn a b /\ ~MEM b (fmp_entry_after_use infos fn) /\
  df_at NONE states a 0 = SOME start /\ start.frs_stack = [] ==>
  ?st. df_at NONE states b 0 = SOME st /\ st.frs_stack = []
Proof
  strip_tac >>
  `MEM b (cfg_succs_of (cfg_analyze fn) a)` by metis_tac[fn_cfg_edge_succs] >>
  `?sb. lookup_block b fn.fn_blocks = SOME sb` by metis_tac[fn_cfg_edge_target_block] >>
  `MEM sb fn.fn_blocks /\ sb.bb_label = b` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  qpat_x_assum `fn_cfg_edge fn a b` mp_tac >>
  simp[fn_cfg_edge_def] >> strip_tac >>
  rename1 `MEM pb fn.fn_blocks` >>
  `MEM pb.bb_label (cfg_analyze fn).cfg_dfs_pre` by
    (irule current_all_labels_dfs_pre >> simp[fn_labels_def, MEM_MAP] >>
     metis_tac[]) >>
  `~MEM pb (fmp_entry_touch_blocks infos fn)` by
    metis_tac[fmp_entry_touch_locks] >>
  `!j. j < LENGTH pb.bb_instructions ==>
       (EL j pb.bb_instructions).inst_opcode <> DALLOCA` by
    (qpat_x_assum `~MEM pb (fmp_entry_touch_blocks infos fn)` mp_tac >>
     simp[fmp_entry_touch_blocks_def, MEM_FILTER, EXISTS_MEM] >>
     metis_tac[fmpAnalysisDefsTheory.fmp_opcode_needs_fmp_def, EL_MEM]) >>
  `?out. df_at NONE states pb.bb_label (LENGTH pb.bb_instructions) = SOME out /\
         out.frs_stack = []` by
    (irule (Q.INST [`fn` |-> `fn`, `env` |-> `env`, `infos` |-> `infos`]
              fmp_reclaim_stack_at_dalloca_free_prefix) >> gvs[] >> metis_tac[]) >>
  `MEM sb.bb_label (cfg_succs_of (cfg_analyze fn) pb.bb_label)` by simp[] >>
  drule_all reclaim_fresh_edge >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem fmp_reclaim_path_before_touch[local]:
  wf_function fn /\ all_reachable fn /\
  fmp_reclaim_states infos fn = SOME states /\
  fmp_base_analyze (fn_insts fn) = SOME env /\ entry_block fn = SOME ebb ==>
  !l. RTC (fn_cfg_edge fn) ebb.bb_label l ==>
    ~MEM l (fmp_entry_after_use infos fn) ==>
    ?st. df_at NONE states l 0 = SOME st /\ st.frs_stack = []
Proof
  strip_tac >>
  `!a l. RTC (fn_cfg_edge fn) a l ==>
    a = ebb.bb_label /\ ~MEM l (fmp_entry_after_use infos fn) ==>
    ?st. df_at NONE states l 0 = SOME st /\ st.frs_stack = []`
    suffices_by metis_tac[] >>
  ho_match_mp_tac relationTheory.RTC_INDUCT_RIGHT1 >>
  conj_tac >- metis_tac[reclaim_fresh_entry] >>
  rpt strip_tac >>
  rename1 `fn_cfg_edge fn pred_lbl next_lbl` >>
  `~MEM pred_lbl (fmp_entry_after_use infos fn)` by
    (strip_tac >> qpat_x_assum `~MEM next_lbl _` mp_tac >> simp[] >>
     irule fmp_entry_after_use_closed >> qexists_tac `pred_lbl` >>
     simp[] >> irule relationTheory.RTC_SINGLE >>
     metis_tac[fn_cfg_edge_succs]) >>
  `?start. df_at NONE states pred_lbl 0 = SOME start /\ start.frs_stack = []` by metis_tac[] >>
  drule_all fmp_reclaim_edge_before_touch >> simp[]
QED

Theorem fmp_reclaim_before_touch_stack:
  wf_function fn /\ all_reachable fn /\
  fmp_reclaim_states infos fn = SOME states /\
  MEM bb fn.fn_blocks /\ ~MEM bb.bb_label (fmp_entry_after_use infos fn) /\
  n <= LENGTH bb.bb_instructions /\
  (!j. j < n ==> (EL j bb.bb_instructions).inst_opcode <> DALLOCA) ==>
  ?st. df_at NONE states bb.bb_label n = SOME st /\ st.frs_stack = []
Proof
  strip_tac >>
  `?env. fmp_base_analyze (fn_insts fn) = SOME env` by
    metis_tac[fmpReclaimPropsTheory.fmp_reclaim_states_has_bases] >>
  `fn_reachable fn bb.bb_label` by metis_tac[all_reachable_def] >>
  gvs[fn_reachable_def, fn_entry_label_def, AllCaseEqs()] >>
  drule_all fmp_reclaim_path_before_touch >> strip_tac >>
  drule_all fmp_reclaim_stack_at_dalloca_free_prefix >> simp[]
QED

Theorem fresh_transfer[local]:
  ~MEM v inst.inst_outputs /\ ~MEM v st.frs_stack /\
  fmp_transfer infos fn live env p inst (SOME st) = SOME st' ==>
  ~MEM v st'.frs_stack
Proof
  strip_tac >>
  Cases_on `fmp_pop_at infos fn live env p inst st` >>
  rename1 `fmp_pop_at infos fn live env p inst st = (popped,kept)` >>
  drule fmp_pop_at_kept >> strip_tac >>
  gvs[fmp_transfer_def, fmp_reclaim_step_def] >>
  Cases_on `fmp_clears_marks infos inst` >>
  gvs[fmp_apply_effect_def, fmp_empty_reclaim_state_def] >>
  Cases_on `inst.inst_opcode = DALLOCA` >> gvs[] >>
  Cases_on `inst.inst_outputs` >>
  gvs[fmpAliasDefsTheory.fmp_single_output_def] >>
  rename1 `inst.inst_outputs = h::tail` >>
  Cases_on `tail` >> gvs[fmpAliasDefsTheory.fmp_single_output_def]
QED

Theorem fresh_block_prefix[local]:
  !n st. fmp_reclaim_states infos fn = SOME states /\
  fmp_base_analyze (fn_insts fn) = SOME env /\
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\ MEM bb fn.fn_blocks /\
  n <= LENGTH bb.bb_instructions /\
  (!j. j < n ==> ~MEM v (EL j bb.bb_instructions).inst_outputs) /\
  df_at NONE states bb.bb_label 0 = SOME start /\ ~MEM v start.frs_stack /\
  df_at NONE states bb.bb_label n = SOME st ==> ~MEM v st.frs_stack
Proof
  Induct >> rpt gen_tac >> strip_tac >- gvs[] >>
  `n < LENGTH bb.bb_instructions` by simp[] >>
  drule_all fmp_reclaim_states_df_at_suc >> strip_tac >>
  Cases_on `df_at NONE states bb.bb_label n`
  >- gvs[fmp_transfer_def, fmp_reclaim_step_def] >>
  rename1 `df_at NONE states bb.bb_label n = SOME prev` >>
  `~MEM v prev.frs_stack` by
    (first_x_assum irule >> simp[] >> rpt strip_tac >> first_x_assum irule >> simp[]) >>
  `~MEM v (EL n bb.bb_instructions).inst_outputs` by simp[] >>
  metis_tac[fresh_transfer]
QED

Theorem fresh_first_hit[local]:
  !R a b. RTC R a b ==> !P.
  P a /\ (!x y. R x y /\ x <> b /\ P x ==> P y) ==> P b
Proof
  gen_tac >> ho_match_mp_tac relationTheory.RTC_INDUCT >>
  rpt strip_tac >> metis_tac[]
QED

Theorem fresh_edge_step[local]:
  wf_function fn /\ ssa_form fn /\
  fmp_reclaim_states infos fn = SOME states /\
  fmp_base_analyze (fn_insts fn) = SOME env /\
  MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  MEM out (EL k bb.bb_instructions).inst_outputs /\
  (!pb n s. MEM pb fn.fn_blocks /\ n <= LENGTH pb.bb_instructions /\
    df_at NONE states pb.bb_label 0 = SOME s ==>
    ?t. df_at NONE states pb.bb_label n = SOME t) /\
  (!pb sb t. MEM pb fn.fn_blocks /\ MEM sb fn.fn_blocks /\
    MEM sb.bb_label (cfg_succs_of (cfg_analyze fn) pb.bb_label) /\
    df_at NONE states pb.bb_label (LENGTH pb.bb_instructions) = SOME t ==>
    ?s ks. df_at NONE states sb.bb_label 0 = SOME s /\
           t.frs_stack = s.frs_stack ++ ks) /\
  fn_cfg_edge fn a b /\ a <> bb.bb_label /\
  df_at NONE states a 0 = SOME start /\ ~MEM out start.frs_stack ==>
  ?s. df_at NONE states b 0 = SOME s /\ ~MEM out s.frs_stack
Proof
  strip_tac >>
  `?sb. lookup_block b fn.fn_blocks = SOME sb` by
    metis_tac[fn_cfg_edge_target_block] >>
  `MEM sb fn.fn_blocks /\ sb.bb_label = b` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `MEM b (cfg_succs_of (cfg_analyze fn) a)` by
    metis_tac[fn_cfg_edge_succs] >>
  qpat_x_assum `fn_cfg_edge fn a b` mp_tac >>
  simp[fn_cfg_edge_def] >> strip_tac >>
  rename1 `MEM pb fn.fn_blocks` >>
  `?t. df_at NONE states pb.bb_label (LENGTH pb.bb_instructions) = SOME t` by
    metis_tac[LESS_EQ_REFL] >>
  `!j. j < LENGTH pb.bb_instructions ==>
       ~MEM out (EL j pb.bb_instructions).inst_outputs` by
    metis_tac[ssa_form_position] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    gvs[wf_function_def, venomInstTheory.fn_labels_def] >>
  `~MEM out t.frs_stack` by
    (gvs[] >>
     `LENGTH pb.bb_instructions <= LENGTH pb.bb_instructions` by simp[] >>
     drule_all fresh_block_prefix >> simp[]) >>
  metis_tac[MEM_APPEND]
QED

Theorem fresh_out_conditional[local]:
  wf_function fn /\ ssa_form fn /\ all_reachable fn /\
  fmp_reclaim_states infos fn = SOME states /\
  MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  (EL k bb.bb_instructions).inst_opcode = DALLOCA /\
  (EL k bb.bb_instructions).inst_outputs = [out] /\
  df_at NONE states bb.bb_label k = SOME st /\
  (!ebb. entry_block fn = SOME ebb ==>
    ?s. df_at NONE states ebb.bb_label 0 = SOME s /\ s.frs_stack = []) /\
  (!pb n s. MEM pb fn.fn_blocks /\ n <= LENGTH pb.bb_instructions /\
    df_at NONE states pb.bb_label 0 = SOME s ==>
    ?t. df_at NONE states pb.bb_label n = SOME t) /\
  (!pb sb t. MEM pb fn.fn_blocks /\ MEM sb fn.fn_blocks /\
    MEM sb.bb_label (cfg_succs_of (cfg_analyze fn) pb.bb_label) /\
    df_at NONE states pb.bb_label (LENGTH pb.bb_instructions) = SOME t ==>
    ?s ks. df_at NONE states sb.bb_label 0 = SOME s /\
           t.frs_stack = s.frs_stack ++ ks) ==>
  ~MEM out st.frs_stack
Proof
  strip_tac >>
  `?env. fmp_base_analyze (fn_insts fn) = SOME env` by
    metis_tac[fmpReclaimPropsTheory.fmp_reclaim_states_has_bases] >>
  `fn_reachable fn bb.bb_label` by metis_tac[all_reachable_def] >>
  gvs[fn_reachable_def] >>
  qpat_x_assum `fn_entry_label fn = SOME entry` mp_tac >>
  simp[venomInstTheory.fn_entry_label_def, AllCaseEqs()] >> strip_tac >>
  rename1 `entry_block fn = SOME ebb` >>
  `?start. df_at NONE states ebb.bb_label 0 = SOME start /\
           ~MEM out start.frs_stack` by metis_tac[MEM] >>
  `?s. df_at NONE states bb.bb_label 0 = SOME s /\ ~MEM out s.frs_stack` by
    (drule fresh_first_hit >>
     disch_then (qspec_then
       `\l. ?s. df_at NONE states l 0 = SOME s /\ ~MEM out s.frs_stack`
       (irule o BETA_RULE)) >>
     reverse conj_tac >- metis_tac[] >>
     rpt strip_tac >>
     `MEM out (EL k bb.bb_instructions).inst_outputs` by simp[] >>
     drule_all fresh_edge_step >> simp[]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    gvs[wf_function_def, venomInstTheory.fn_labels_def] >>
  `!j. j < k ==> ~MEM out (EL j bb.bb_instructions).inst_outputs` by
    (rpt strip_tac >>
     `j < LENGTH bb.bb_instructions` by simp[] >>
     `MEM out (EL k bb.bb_instructions).inst_outputs` by simp[] >>
     `j = k` by metis_tac[ssa_form_position] >> gvs[]) >>
  `k <= LENGTH bb.bb_instructions` by simp[] >>
  drule_all fresh_block_prefix >> simp[]
QED

Theorem fmp_stage_out_not_kept:
  wf_function fn /\ ssa_form fn /\ all_reachable fn /\
  fmp_reclaim_states infos fn = SOME states /\
  MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  (EL k bb.bb_instructions).inst_opcode = DALLOCA /\
  (EL k bb.bb_instructions).inst_outputs = [out] /\
  df_at NONE states bb.bb_label k = SOME st ==>
  ~MEM out st.frs_stack
Proof
  strip_tac >> irule fresh_out_conditional >>
  qexistsl [`bb`, `fn`, `infos`, `k`, `states`] >> simp[] >>
  rpt conj_tac >> rpt strip_tac
  >- metis_tac[reclaim_fresh_edge]
  >- metis_tac[reclaim_fresh_index_some]
  >> metis_tac[reclaim_fresh_entry]
QED

Definition source_index_def[local]:
  source_index fn s = fmp_erased_index
    (case lookup_block s.vs_current_bb fn.fn_blocks of
       SOME bb => bb.bb_instructions | NONE => []) s.vs_inst_idx
End

Definition source_live_def[local]:
  source_live fn s = live_vars_at (liveness_analyze (strip_dalloca_restores fn))
    s.vs_current_bb (source_index fn s)
End

Definition source_live_sites_def[local]:
  source_live_sites (lo:num) hi live G <=>
    !v b z. MEM v live /\ FLOOKUP G v = SOME (b,z) /\ 0 < z ==>
            lo <= b /\ b + z <= hi
End

Definition source_frame_sites_def:
  source_frame_sites lo stk PG G fn s <=>
    let eb = fmp_frame_base lo stk in
    lo <= eb /\ eb <= w2n s.vs_fmp /\
    EVERY (\f. w2n f.cf_state.vs_fmp <= w2n s.vs_fmp) stk /\
    source_live_sites lo (w2n s.vs_fmp) (source_live fn s) G /\
    param_sites (\(b,z). 0 < z ==> lo <= b /\ b + z <= eb) PG /\
    (!infos env states.
       fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
       fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states ==>
       ?a. df_at NONE states s.vs_current_bb (source_index fn s) = SOME a /\
           fmp_source_site_cuts (strip_dalloca_restores fn) env eb
             (source_live fn s) G s a.frs_stack)
End

Theorem source_frame_sites_readings[simp]:
  source_frame_sites lo stk PG G fn (s with vs_gas_readings := gs) <=>
    source_frame_sites lo stk PG G fn s
Proof
  simp[source_frame_sites_def, source_index_def, source_live_def,
       fmp_source_site_cuts_def, lookup_var_def]
QED

Definition source_saved_sites_def[local]:
  source_saved_sites lo stk <=>
    !pre f rest. stk = pre ++ f::rest ==>
      active_inst f.cf_fn f.cf_inst f.cf_state /\ f.cf_inst.inst_opcode = INVOKE /\
      source_frame_sites lo rest f.cf_params f.cf_prov f.cf_fn f.cf_state
End

Theorem source_sites_static[local]:
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\ MEM fn C.ctx_functions ==>
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ all_reachable fn /\
  first_block_no_phi fn /\ pre_fmp_syntax_ok fn /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn)
Proof
  simp[o1_ctx_shape_def, o1_fn_shape_def, o1_fn_row_def, EVERY_MEM] >>
  rpt strip_tac >> res_tac >> fs[make_ssa_input_ok_def] >> metis_tac[]
QED

Theorem source_sites_active_member[local]:
  o1_ctx_shape C /\
  frame_reachable vs C stk PG G tn fn inst s ==> MEM fn C.ctx_functions
Proof
  strip_tac >> drule_all frame_reachable_raw_certificate >> simp[]
QED

Theorem source_sites_erased_static:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ all_reachable fn ==>
  wf_function (strip_dalloca_restores fn) /\ fn_inst_wf (strip_dalloca_restores fn) /\
  ssa_form (strip_dalloca_restores fn) /\ all_reachable (strip_dalloca_restores fn)
Proof
  strip_tac >> simp[fmp_strip_wf_function] >> rpt conj_tac
  >- fs[fn_inst_wf_fn_insts, EVERY_MEM, strip_dalloca_restores_insts, MEM_FILTER]
  >- (irule ssa_form_sublist >> qexists_tac `fn` >>
      simp[strip_dalloca_restores_insts, FILTER_sublist])
  >> fs[all_reachable_def, fn_reachable_def, fmp_strip_cfg] >>
  simp[fmpRestoreEraseTheory.strip_dalloca_restores_def, MEM_MAP] >>
  rpt strip_tac >> gvs[] >> first_x_assum drule >> simp[]
QED

Theorem source_live_sites_restrict[local]:
  prov_sites (\(b,z). 0 < z ==> lo <= b /\ b + z <= hi) (DRESTRICT G (set live)) <=>
  source_live_sites lo hi live G
Proof
  simp[prov_sites_def, source_live_sites_def, FLOOKUP_DRESTRICT] >>
  eq_tac
  >- (strip_tac >> rpt gen_tac >> strip_tac >> first_x_assum drule_all >> simp[]) >>
  strip_tac >> qx_gen_tac `v` >> Cases >> simp[] >> metis_tac[]
QED

Theorem source_saved_sites_cons[local]:
  source_saved_sites lo (f::stk) <=>
  (active_inst f.cf_fn f.cf_inst f.cf_state /\ f.cf_inst.inst_opcode = INVOKE /\
   source_frame_sites lo stk f.cf_params f.cf_prov f.cf_fn f.cf_state) /\
  source_saved_sites lo stk
Proof
  simp[source_saved_sites_def] >> eq_tac >> strip_tac
  >- (conj_tac >- (first_x_assum (qspec_then `[]` mp_tac) >> simp[]) >>
      rpt strip_tac >> first_x_assum (qspec_then `f::pre` mp_tac) >> simp[]) >>
  qx_gen_tac `pre` >> Cases_on `pre` >> simp[] >> metis_tac[]
QED

(* The step uses the erased position for both liveness and mark popping. *)
Theorem source_analysis_step[local]:
  wf_function fn /\ lookup_block l fn.fn_blocks = SOME bb /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i /\
  fmp_reclaim_states infos fn = SOME states /\
  fmp_base_analyze (fn_insts fn) = SOME env /\ df_at NONE states l k = SOME a ==>
  df_at NONE states l (SUC k) =
    fmp_transfer infos fn (liveness_analyze fn) env (l,k) i (SOME a)
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    fs[wf_function_def, fn_labels_def] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = l` by
    metis_tac[lookup_block_mem, lookup_block_label] >>
  drule_all fmp_reclaim_states_df_at_suc >> simp[]
QED

Theorem source_analysis_pop[local]:
  fmp_base_analyze (fn_insts fn) = SOME env /\
  fmp_source_site_cuts fn env eb (live_vars_at (liveness_analyze fn) l k) G s a.frs_stack /\
  fmp_pop_at infos fn (liveness_analyze fn) env (l,k) i a = (popped,kept) ==>
  fmp_source_site_cuts fn env eb (live_vars_at (liveness_analyze fn) l k) G s kept
Proof
  strip_tac >>
  `a.frs_stack = popped ++ kept /\
   EVERY (fmp_mark_dead (fn_insts fn) env (live_vars_at (liveness_analyze fn) l k)) popped` by
    (fs[fmp_pop_at_def, AllCaseEqs()] >>
     metis_tac[fmp_pop_prefix_decomposition, fmp_pop_prefix_dead, FST, SND]) >>
  irule fmp_source_cuts_drop_dead >> simp[] >> qexists_tac `popped` >> fs[]
QED

Theorem source_phi_analysis_prefix[local]:
  !n a. wf_function fn /\ lookup_block l fn.fn_blocks = SOME bb /\
  fmp_reclaim_states infos fn = SOME states /\ fmp_base_analyze (fn_insts fn) = SOME env /\
  n <= phi_prefix_length bb.bb_instructions /\ df_at NONE states l 0 = SOME a ==>
  ?b. df_at NONE states l n = SOME b /\ b.frs_stack = a.frs_stack
Proof
  Induct >> rpt gen_tac >> strip_tac >- metis_tac[] >>
  `n <= phi_prefix_length bb.bb_instructions` by simp[] >>
  first_x_assum drule_all >> strip_tac >>
  `n < LENGTH bb.bb_instructions` by
    (mp_tac (Q.SPEC `bb.bb_instructions` phi_prefix_length_le) >> decide_tac) >>
  `(EL n bb.bb_instructions).inst_opcode = PHI` by simp[phi_prefix_length_el_phi] >>
  `EL n bb.bb_instructions = EL n bb.bb_instructions` by simp[] >>
  drule_all source_analysis_step >> strip_tac >>
  simp[fmp_transfer_def, fmp_reclaim_step_def, fmp_pop_at_def,
     fmp_is_reclaim_point_def, fmp_clears_marks_def, fmp_callee_info_def,
     fmp_invoke_target_def, fmp_apply_effect_def]
QED

Theorem source_erased_active_step[local]:
  wf_function fn /\ active_inst fn i s ==>
  ?bb eb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i /\
    lookup_block s.vs_current_bb (strip_dalloca_restores fn).fn_blocks = SOME eb /\
    (i.inst_opcode <> SETFMP ==>
      source_index fn s < LENGTH eb.bb_instructions /\
      EL (source_index fn s) eb.bb_instructions = i /\
      MEM i (fn_insts (strip_dalloca_restores fn))) /\
    (!t. t.vs_current_bb = s.vs_current_bb ==>
      source_index fn (t with vs_inst_idx := SUC s.vs_inst_idx) =
      source_index fn s + (if i.inst_opcode = SETFMP then 0 else 1))
Proof
  strip_tac >> drule_all fmp_source_erased_active >> strip_tac >>
  goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
  simp[source_index_def] >> conj_tac
  >- (strip_tac >> fs[] >>
      metis_tac[MEM_EL, fn_insts_def, lookup_block_mem, fmp_fn_insts_blocks_intro]) >>
  rpt strip_tac >> drule fmp_erased_index_suc >> simp[]
QED

Theorem source_erased_entry_marks[local]:
  wf_function fn /\ enters_block fn s t /\ fn_entry_label fn = SOME s.vs_current_bb /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env ==>
  ?a. df_at NONE states t.vs_current_bb (source_index fn t) = SOME a /\ a.frs_stack = []
Proof
  strip_tac >> drule_all fmp_source_erased_entry >> strip_tac >>
  `t.vs_current_bb = s.vs_current_bb` by metis_tac[frameCfgBoundaryTheory.enters_block_control_labels] >>
  `fn_entry_label (strip_dalloca_restores fn) = SOME t.vs_current_bb` by simp[] >>
  `?ebb. entry_block (strip_dalloca_restores fn) = SOME ebb /\ ebb.bb_label = t.vs_current_bb` by
    (qpat_x_assum `fn_entry_label (strip_dalloca_restores fn) = _` mp_tac >>
     pure_rewrite_tac[fn_entry_label_def] >> simp[AllCaseEqs()] >> metis_tac[]) >>
  `wf_function (strip_dalloca_restores fn)` by simp[fmp_strip_wf_function] >>
  drule_all reclaim_fresh_entry >> strip_tac >>
  `source_index fn t = phi_prefix_length eb.bb_instructions` by
    gvs[source_index_def] >>
  `df_at NONE states t.vs_current_bb 0 = SOME s'` by metis_tac[] >>
  `phi_prefix_length eb.bb_instructions <= phi_prefix_length eb.bb_instructions` by simp[] >>
  drule_all source_phi_analysis_prefix >> simp[]
QED

Theorem source_liveness_before:
  wf_function fn /\ MEM l (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block l fn.fn_blocks = SOME bb /\ k < LENGTH bb.bb_instructions /\
  EL k bb.bb_instructions = i ==>
  (!u. MEM (Var u) i.inst_operands ==> MEM u (live_vars_at (liveness_analyze fn) l k)) /\
  (!v. MEM v (live_vars_at (liveness_analyze fn) l (SUC k)) /\ ~MEM v i.inst_outputs ==>
       MEM v (live_vars_at (liveness_analyze fn) l k))
Proof
  strip_tac >> conj_tac >> rpt strip_tac
  >- (drule live_vars_at_uses >> simp[LET_THM] >>
      disch_then irule >> goal_assum (drule_at Any) >>
      simp[inst_uses_def, MEM_operand_vars_eq_Var]) >>
  drule live_vars_at_propagate >> simp[LET_THM] >>
  disch_then irule >> goal_assum (drule_at Any) >> simp[inst_defs_def]
QED

Theorem source_step_live_origin:
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fn_static_ptr_ok P fn /\ fn_inst_wf fn /\ pre_fmp_syntax_ok fn /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) /\
  MEM i (fn_insts (strip_dalloca_restores fn)) /\
  (!u. MEM (Var u) i.inst_operands ==> MEM u live) /\
  (~MEM v i.inst_outputs ==> MEM v live) /\
  FLOOKUP (step_prov PG G i t) v = SOME (b,z) ==>
  (i.inst_opcode = DALLOCA /\ i.inst_outputs = [v] /\ out_prov PG G i t = SOME (b,z)) \/
  (i.inst_opcode = PARAM /\ MEM (SOME (b,z)) PG) \/
  (?u. MEM u live /\ FLOOKUP G u = SOME (b,z) /\
       !id. MEM id (fmp_bases env u) ==> MEM id (fmp_bases env v))
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI`
  >- (fs[step_prov_def, out_prov_def, FLOOKUP_set_prov, AllCaseEqs()] >> metis_tac[]) >>
  drule_all fmp_source_step_live_origin >> simp[]
QED

(* Transport only sites above the frame base: parameters never need an
   allocation witness in this frame. *)
Theorem source_cuts_move[local]:
  fmp_source_site_cuts fn env eb live G s marks /\
  (!m. MEM m marks ==> lookup_var m t = lookup_var m s) /\
  (!v b z. MEM v live' /\ FLOOKUP G' v = SOME (b,z) /\ 0 < z /\ eb < b+z ==>
     ?u. MEM u live /\ FLOOKUP G u = SOME (b,z) /\
         !id. MEM id (fmp_bases env u) ==> MEM id (fmp_bases env v)) ==>
  fmp_source_site_cuts fn env eb live' G' t marks
Proof
  simp[fmp_source_site_cuts_def, EVERY_MEM] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `MEM m marks` by simp[] >>
  `lookup_var m s = SOME a /\ eb <= w2n a` by
    (qpat_assum `!x. MEM x marks ==> lookup_var x t = _` drule >>
     qpat_assum `!x. MEM x marks ==> (?i. _) /\ _` drule >>
     strip_tac >> strip_tac >> gvs[]) >>
  `eb < b+z` by decide_tac >>
  qpat_x_assum `!v b z. _` drule_all >> strip_tac >>
  qpat_x_assum `!pre m rest a v b z. _`
    (qspecl_then [`pre`, `m`, `rest`, `a`, `u`, `b`, `z`] mp_tac) >>
  simp[] >> rpt strip_tac >> metis_tac[]
QED

Theorem source_cuts_push[local]:
  fmp_source_site_cuts fn env eb live (DRESTRICT G (COMPL {out})) s kept /\
  MEM i (fn_insts fn) /\ i.inst_opcode = DALLOCA /\ i.inst_outputs = [out] /\
  MEM i.inst_id (fmp_bases env out) /\ lookup_var out s = SOME a /\ eb <= w2n a /\
  (!v b z. v <> out /\ MEM v live /\ FLOOKUP G v = SOME (b,z) /\ 0 < z ==>
           b+z <= w2n a) ==>
  fmp_source_site_cuts fn env eb live G s (out::kept)
Proof
  simp[fmp_source_site_cuts_def, FLOOKUP_DRESTRICT] >> strip_tac >>
  conj_tac >- (qexists_tac `i` >> simp[]) >>
  rpt gen_tac >> strip_tac >> Cases_on `pre`
  >- (gvs[] >> rename1 `i.inst_outputs = [head]` >>
      `v = head` by
        (CCONTR_TAC >> qpat_x_assum `!u b z. u <> head /\ _ ==> _` drule_all >> decide_tac) >>
      qexists_tac `i` >> simp[]) >>
  gvs[] >> rename1 `i.inst_outputs = [head]` >> Cases_on `v = head`
  >- (qexistsl_tac [`head`,`i`] >> simp[]) >>
  qpat_x_assum `!pre m rest a v b z. _`
    (qspecl_then [`t`, `m`, `rest`, `a'`, `v`, `b`, `z`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem source_dalloca_bases[local]:
  fmp_base_analyze (fn_insts fn) = SOME env /\ MEM i (fn_insts fn) /\
  i.inst_opcode = DALLOCA /\ i.inst_outputs = [out] ==>
  MEM i.inst_id (fmp_bases env out)
Proof
  strip_tac >> irule fmp_base_analyze_propagates >>
  qexistsl_tac [`i`, `fn_insts fn`] >>
  simp[fmp_base_output_def, fmp_single_output_def, fmp_generated_bases_def]
QED

Theorem source_sites_origin_bounds[local]:
  source_live_sites lo hi live G /\
  param_sites (\(b,z). 0 < z ==> lo <= b /\ b+z <= eb) PG /\ eb <= hi /\
  (MEM (SOME (b,z)) PG \/ ?v. MEM v live /\ FLOOKUP G v = SOME (b,z)) /\ 0 < z ==>
  lo <= b /\ b+z <= hi
Proof
  rw[source_live_sites_def, param_sites_def] >> first_x_assum drule_all >> simp[] >> decide_tac
QED

Theorem source_sites_param_cut[local]:
  param_sites (\(b,z). 0 < z ==> (lo:num) <= b /\ b+z <= eb) PG /\
  MEM (SOME (b,z)) PG /\ 0 < z ==> b+z <= eb
Proof
  rw[param_sites_def] >> first_x_assum drule >> simp[]
QED

Theorem source_marks_not_written[local]:
  ssa_form fn /\ MEM i (fn_insts fn) /\
  fmp_source_site_cuts fn env eb live G s marks /\ MEM m marks /\
  (i.inst_opcode <> DALLOCA \/ ~MEM m i.inst_outputs) ==>
  ~MEM m i.inst_outputs
Proof
  rw[fmp_source_site_cuts_def, EVERY_MEM] >>
  qpat_x_assum `!x. _` drule >> rpt strip_tac >>
  gvs[fn_insts_def] >> metis_tac[ssa_outputs_same_inst, MEM]
QED

Theorem source_retained_hits[local]:
  wf_function (strip_dalloca_restores fn) /\
  lookup_block l (strip_dalloca_restores fn).fn_blocks = SOME bb /\
  MEM l (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i /\
  MEM i (fn_insts (strip_dalloca_restores fn)) /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fn_static_ptr_ok P fn /\ fn_inst_wf fn /\ pre_fmp_syntax_ok fn /\
  EVERY (\j. j.inst_opcode <> ALLOCA) (fn_insts fn) ==>
  !v b z. MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) l (SUC k)) /\
    FLOOKUP (step_prov PG G i t) v = SOME (b,z) ==>
    (i.inst_opcode = DALLOCA /\ i.inst_outputs = [v] /\ out_prov PG G i t = SOME (b,z)) \/
    MEM (SOME (b,z)) PG \/
    (?u. MEM u (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) l k) /\
         FLOOKUP G u = SOME (b,z) /\
         !id. MEM id (fmp_bases env u) ==> MEM id (fmp_bases env v))
Proof
  strip_tac >> drule_all source_liveness_before >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `~MEM v i.inst_outputs ==> MEM v (live_vars_at
    (liveness_analyze (strip_dalloca_restores fn)) l k)` by metis_tac[] >>
  drule_all source_step_live_origin >> metis_tac[]
QED

Theorem source_next_bounds[local]:
  source_live_sites lo hi live G /\
  param_sites (\(b,z). 0 < z ==> lo <= b /\ b+z <= eb) PG /\ lo <= eb /\ eb <= hi /\ hi <= hi' /\
  (!v b z. MEM v live' /\ FLOOKUP G' v = SOME (b,z) /\ 0 < z ==>
    b = hi /\ b+z = hi' \/ MEM (SOME (b,z)) PG \/
    ?u. MEM u live /\ FLOOKUP G u = SOME (b,z)) ==>
  source_live_sites lo hi' live' G'
Proof
  strip_tac >> simp[source_live_sites_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum drule_all >> strip_tac >- decide_tac >>
  `lo <= b /\ b+z <= hi` by (irule source_sites_origin_bounds >> simp[] >> metis_tac[]) >>
  decide_tac
QED

(* With a fresh singleton output the existing cuts move on the restricted
   map. Restoring that output to the map requires the newly pushed mark. *)
Theorem source_retained_cut_effect[local]:
  ssa_form fn /\ MEM i (fn_insts fn) /\
  fmp_base_analyze (fn_insts fn) = SOME env /\
  fmp_source_site_cuts fn env eb live G s kept /\
  (!m. ~MEM m i.inst_outputs ==> lookup_var m t = lookup_var m s) /\
  eb <= w2n s.vs_fmp /\
  source_live_sites lo (w2n s.vs_fmp) live G /\
  param_sites (\(b,z). 0 < z ==> lo <= b /\ b+z <= eb) PG /\
  (!v b z. MEM v live' /\ FLOOKUP G' v = SOME (b,z) /\ 0 < z ==>
     (i.inst_opcode = DALLOCA /\ i.inst_outputs = [v]) \/ MEM (SOME (b,z)) PG \/
     (?u. MEM u live /\ FLOOKUP G u = SOME (b,z) /\
          !id. MEM id (fmp_bases env u) ==> MEM id (fmp_bases env v))) /\
  (i.inst_opcode = DALLOCA ==>
     ?out. i.inst_outputs = [out] /\ ~MEM out kept /\ lookup_var out t = SOME s.vs_fmp) ==>
  fmp_source_site_cuts fn env eb live' G' t
    (fmp_apply_effect infos i (a with frs_stack := kept)).frs_stack
Proof
  strip_tac >> Cases_on `fmp_clears_marks infos i`
  >- simp[fmp_apply_effect_def, fmp_empty_reclaim_state_def] >>
  Cases_on `i.inst_opcode = DALLOCA`
  >- (fs[] >> simp[fmp_apply_effect_def, fmp_single_output_def] >>
      irule source_cuts_push >> conj_tac
      >- (qexists_tac `s.vs_fmp` >> simp[] >> rpt strip_tac >>
          qpat_assum `!v b z. MEM v live' /\ _ ==> _` drule_all >>
          strip_tac >> fs[] >> metis_tac[source_sites_origin_bounds]) >>
      conj_tac >- (qexists_tac `i` >> simp[] >> metis_tac[source_dalloca_bases]) >>
      irule source_cuts_move >> qexistsl_tac [`G`, `live`, `s`] >> simp[] >>
      reverse conj_tac >- (rpt strip_tac >> first_x_assum irule >> simp[] >> metis_tac[]) >>
      simp[FLOOKUP_DRESTRICT] >> rpt strip_tac >>
      qpat_assum `!v b z. MEM v live' /\ _ ==> _` drule_all >>
      strip_tac >> fs[]
  >- (drule_all source_sites_param_cut >> strip_tac >> `F` by decide_tac >> simp[]) >>
  qexists_tac `u` >> simp[]) >>
  simp[fmp_apply_effect_def] >> irule source_cuts_move >>
  qexistsl_tac [`G`, `live`, `s`] >> simp[] >> reverse conj_tac
  >- (rpt strip_tac >> first_x_assum irule >> metis_tac[source_marks_not_written]) >>
  rpt strip_tac >> qpat_assum `!v b z. MEM v live' /\ _ ==> _` drule_all >>
  strip_tac >> fs[]
  >- (drule_all source_sites_param_cut >> strip_tac >> `F` by decide_tac >> simp[]) >>
  qexists_tac `u` >> simp[]
QED

Theorem source_saved_sites_floor[local]:
  source_saved_sites lo stk /\ fmp_frame_base lo stk <= hi ==>
  EVERY (\f. w2n f.cf_state.vs_fmp <= hi) stk
Proof
  Cases_on `stk` >> simp[source_saved_sites_cons, fmp_frame_base_def] >>
  simp[source_frame_sites_def, EVERY_MEM] >> metis_tac[LESS_EQ_TRANS]
QED

Theorem fmp_ledger_source_marks_nil[simp]:
  fmp_ledger_source_marks seed raw_base s []
Proof
  simp[fmp_ledger_source_marks_def]
QED

Theorem fmp_ledger_source_marks_frame:
  fmp_ledger_source_marks seed raw_base s regions /\
  (!r. MEM r kept ==> MEM r regions /\
                     lookup_var r.fr_mark t = lookup_var r.fr_mark s) ==>
  fmp_ledger_source_marks seed raw_base t kept
Proof
  simp[fmp_ledger_source_marks_def] >> metis_tac[]
QED

Theorem fmp_ledger_source_marks_push:
  fmp_ledger_source_marks seed raw_base t kept /\
  lookup_var out t = SOME s.vs_fmp /\
  fmp_frontier_rel seed raw_base lo s.vs_fmp ==>
  fmp_ledger_source_marks seed raw_base t
    (<| fr_mark := out; fr_site := site; fr_lo := lo; fr_hi := hi |> :: kept)
Proof
  rw[fmp_ledger_source_marks_def]
  >- (qexists_tac `s.vs_fmp` >> simp[fmpLedgerPropsTheory.fmp_region_accessors]) >>
  first_x_assum drule >> simp[]
QED

Theorem source_restore_state[local]:
  i.inst_opcode = SETFMP /\ i.inst_operands = [Var m] /\ i.inst_outputs = [] /\
  lookup_var m s = SOME a /\ step_inst fuel C i s = OK t ==>
  t = s with vs_fmp := a /\ step_prov PG G i t = G
Proof
  strip_tac >> gvs[step_inst_non_invoke, step_inst_base_def, eval_operand_def,
     step_prov_def, set_prov_def, DRESTRICT_UNIV]
QED

Theorem fmp_source_restore_effect:
  i.inst_opcode = SETFMP /\ i.inst_operands = [Var m] /\ i.inst_outputs = [] /\
  lookup_var m s = SOME a /\ step_inst fuel C i s = OK t ==>
  t = s with vs_fmp := a /\ step_prov PG G i t = G /\
  (step_taint i s t tn).t_var = tn.t_var /\
  (step_taint i s t tn).t_stor = tn.t_stor /\
  (step_taint i s t tn).t_trans = tn.t_trans /\
  (step_taint i s t tn).t_imm = tn.t_imm /\
  tn.t_mem SUBSET (step_taint i s t tn).t_mem
Proof
  strip_tac >> drule_all source_restore_state >> strip_tac >>
  simp[step_taint_def, set_var_taint_def, DRESTRICT_UNIV, adopt_reset_def,
       store_taint_def, imm_taint_def, mem_taint_def, step_writes_def,
       codegenRelTheory.source_memory_write_ranges_def, range_bytes_def,
       written_taint_def] >>
  simp[pred_setTheory.SUBSET_DEF]
QED

Theorem fmp_source_restore_mark:
  fmp_ledger_source_marks seed raw_base s (r::rs) /\
  i.inst_opcode = SETFMP /\ i.inst_operands = [Var r.fr_mark] /\
  i.inst_outputs = [] /\ step_inst fuel C i s = OK t ==>
  fmp_frontier_rel seed raw_base r.fr_lo t.vs_fmp /\
  fmp_ledger_source_marks seed raw_base (t with vs_inst_idx := SUC s.vs_inst_idx) (r::rs)
Proof
  strip_tac >>
  `?a. lookup_var r.fr_mark s = SOME a /\ fmp_frontier_rel seed raw_base r.fr_lo a` by
    (qpat_assum `fmp_ledger_source_marks _ _ _ _`
       (qspec_then `r` mp_tac o REWRITE_RULE [fmp_ledger_source_marks_def]) >>
     simp[]) >>
  drule_all source_restore_state >> strip_tac >> simp[] >>
  irule fmp_ledger_source_marks_frame >> qexistsl_tac [`r::rs`, `s`] >>
  simp[lookup_var_def]
QED

Theorem source_restore_sites_from_floor:
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  erase_dalloca_restores infos fn = strip_dalloca_restores fn /\
  wf_function fn /\ active_inst fn i s /\
  source_frame_sites lo stk PG G fn s /\ EVERY (\f. w2n f.cf_state.vs_fmp <= fmp_frame_base lo stk) stk /\
  i.inst_opcode = SETFMP /\ step_inst fuel C i s = OK t ==>
  source_frame_sites lo stk PG (step_prov PG G i t) fn
    (t with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  drule_all source_erased_active_step >> strip_tac >>
  rename1 `EL s.vs_inst_idx bb.bb_instructions = i` >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = SETFMP` by simp[] >>
  drule_all fmp_source_restore_head >> strip_tac >>
  `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_label] >>
  qpat_x_assum `source_frame_sites _ _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[source_frame_sites_def, LET_THM] >> BETA_TAC >> strip_tac >>
  qpat_assum `!infos env states. _` drule_all >> strip_tac >>
  `source_index fn s = fmp_erased_index bb.bb_instructions s.vs_inst_idx` by simp[source_index_def] >>
  `fmp_source_site_cuts (strip_dalloca_restores fn) env (fmp_frame_base lo stk)
     (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) s.vs_current_bb
      (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) G s (m::ms)` by gvs[source_live_def] >>
  `?a. lookup_var m s = SOME a /\ fmp_frame_base lo stk <= w2n a /\
       !v b z. MEM v (source_live fn s) /\ FLOOKUP G v = SOME (b,z) /\ 0 < z ==>
               b+z <= w2n a` by
    (simp[source_live_def] >> irule fmp_source_cuts_dead_head >> metis_tac[]) >>
  rename1 `lookup_var m s = SOME addr` >>
  `i.inst_operands = [Var m] /\ i.inst_outputs = []` by metis_tac[] >>
  drule_all source_restore_state >> strip_tac >>
  `source_index fn (t with vs_inst_idx := SUC s.vs_inst_idx) = source_index fn s` by simp[] >>
  simp[source_frame_sites_def, source_live_def] >>
  `EVERY (\f. w2n f.cf_state.vs_fmp <= w2n addr) stk` by (fs[EVERY_MEM] >> metis_tac[LESS_EQ_TRANS]) >>
  simp[] >> conj_tac
  >- (fs[source_live_sites_def, source_live_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!infos env states. _` (qspecl_then [`infos'`, `env`, `states'`] mp_tac) >>
  simp[source_live_def, fmp_source_site_cuts_def, lookup_var_def]
QED

Theorem source_restore_sites[local]:
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  erase_dalloca_restores infos fn = strip_dalloca_restores fn /\
  wf_function fn /\ active_inst fn i s /\
  source_frame_sites lo stk PG G fn s /\ source_saved_sites lo stk /\
  i.inst_opcode = SETFMP /\ step_inst fuel C i s = OK t ==>
  source_frame_sites lo stk PG (step_prov PG G i t) fn
    (t with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  `EVERY (\f. w2n f.cf_state.vs_fmp <= fmp_frame_base lo stk) stk` by
    metis_tac[source_saved_sites_floor, LESS_EQ_REFL] >>
  drule_all source_restore_sites_from_floor >> simp[]
QED

Theorem source_analysis_fresh_output[local]:
  wf_function fn /\ ssa_form fn /\ all_reachable fn /\
  fmp_reclaim_states infos fn = SOME states /\
  lookup_block l fn.fn_blocks = SOME bb /\ k < LENGTH bb.bb_instructions /\
  EL k bb.bb_instructions = i /\ i.inst_opcode = DALLOCA /\ i.inst_outputs = [out] /\
  df_at NONE states l k = SOME a /\ fmp_pop_at infos fn live env (l,k) i a = (popped,kept) ==>
  ~MEM out kept
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = l` by metis_tac[lookup_block_mem, lookup_block_label] >>
  `~MEM out a.frs_stack` by (irule fmp_stage_out_not_kept >> metis_tac[]) >>
  drule fmp_pop_at_kept >> strip_tac >> fs[MEM_APPEND]
QED

Theorem source_advance_cuts[local]:
  wf_function fn /\ lookup_block l fn.fn_blocks = SOME bb /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i /\
  fmp_reclaim_states infos fn = SOME states /\ fmp_base_analyze (fn_insts fn) = SOME env /\
  df_at NONE states l k = SOME a /\
  fmp_source_site_cuts fn env eb (live_vars_at (liveness_analyze fn) l k) G s a.frs_stack /\
  (!kept. fmp_source_site_cuts fn env eb (live_vars_at (liveness_analyze fn) l k) G s kept /\
      (?popped. fmp_pop_at infos fn (liveness_analyze fn) env (l,k) i a = (popped,kept)) ==>
      fmp_source_site_cuts fn env eb live' G' t
        (fmp_apply_effect infos i (a with frs_stack := kept)).frs_stack) ==>
  ?b. df_at NONE states l (SUC k) = SOME b /\
      fmp_source_site_cuts fn env eb live' G' t b.frs_stack
Proof
  strip_tac >> drule_all source_analysis_step >> strip_tac >>
  Cases_on `fmp_pop_at infos fn (liveness_analyze fn) env (l,k) i a` >>
  drule_all source_analysis_pop >> strip_tac >>
  simp[fmp_transfer_def, fmp_reclaim_step_def] >> metis_tac[]
QED

Theorem source_retained_dalloca[local]:
  i.inst_opcode = DALLOCA /\ dalloca_no_wrap i s /\ step_inst fuel C i s = OK t ==>
  ?out. i.inst_outputs = [out] /\ lookup_var out t = SOME s.vs_fmp /\
        (!b z. out_prov PG G i t = SOME (b,z) ==> b = w2n s.vs_fmp /\ b+z = w2n t.vs_fmp)
Proof
  strip_tac >> drule_all fmp_source_dalloca >> strip_tac >>
  qexists_tac `out` >> simp[out_prov_def] >> decide_tac
QED

Theorem source_retained_sites:
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ all_reachable fn /\
  pre_fmp_syntax_ok fn /\ EVERY (\j. j.inst_opcode <> ALLOCA) (fn_insts fn) /\
  fn_static_ptr_ok P fn /\ active_inst fn i s /\
  i.inst_opcode <> SETFMP /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  i.inst_opcode <> ALLOCA /\ pre_fmp_opcode i.inst_opcode /\ dalloca_no_wrap i s /\
  step_inst fuel C i s = OK t /\ source_frame_sites lo stk PG G fn s /\
  (?env. fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env) ==>
  source_frame_sites lo stk PG (step_prov PG G i t) fn (t with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >> drule_all source_erased_active_step >> strip_tac >>
  drule_all source_sites_erased_static >> strip_tac >>
  `t.vs_current_bb = s.vs_current_bb /\
   !m. ~MEM m i.inst_outputs ==> lookup_var m (t with vs_inst_idx := SUC s.vs_inst_idx) = lookup_var m s` by
    (`step_inst_base i s = OK t` by metis_tac[step_inst_non_invoke] >>
     drule_all venomInstProofs1Theory.step_inst_base_preserves_all >> simp[lookup_var_def]) >>
  `source_index fn (t with vs_inst_idx := SUC s.vs_inst_idx) = SUC (source_index fn s)` by simp[ADD1] >>
  `MEM s.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre` by
    (irule fn_reachable_in_cfg_dfs_pre >> simp[] >> metis_tac[all_reachable_def, lookup_block_label, lookup_block_mem]) >>
  drule_all fmp_source_step_frontier >> strip_tac >>
  `i.inst_opcode = DALLOCA ==>
    ?out. i.inst_outputs = [out] /\ lookup_var out t = SOME s.vs_fmp /\
          !b z. out_prov PG G i t = SOME (b,z) ==> b = w2n s.vs_fmp /\ b+z = w2n t.vs_fmp` by
    (strip_tac >> drule_all source_retained_dalloca >> simp[]) >>
  qpat_x_assum `i.inst_opcode <> SETFMP ==> _` (drule_then strip_assume_tac) >>
  qpat_x_assum `source_frame_sites _ _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[source_frame_sites_def, LET_THM] >> BETA_TAC >> strip_tac >>
  simp[source_live_def] >>
  `fmp_frame_base lo stk <= w2n t.vs_fmp /\ EVERY (\f. w2n f.cf_state.vs_fmp <= w2n t.vs_fmp) stk` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `EVERY _ stk` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then drule >> BETA_TAC >> decide_tac) >>
  `!env. fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env ==>
    !v b z. MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
                      s.vs_current_bb (SUC (source_index fn s))) /\
      FLOOKUP (step_prov PG G i t) v = SOME (b,z) ==>
      (i.inst_opcode = DALLOCA /\ i.inst_outputs = [v] /\ out_prov PG G i t = SOME (b,z)) \/
      MEM (SOME (b,z)) PG \/
      (?u. MEM u (source_live fn s) /\ FLOOKUP G u = SOME (b,z) /\
           !id. MEM id (fmp_bases env u) ==> MEM id (fmp_bases env v))` by
    (simp[source_live_def] >> rpt gen_tac >> strip_tac >> irule source_retained_hits >>
     goal_assum (drule_at Any) >> simp[] >> qexists_tac `P` >> simp[]) >>
  simp[] >> conj_tac
  >- (irule (INST_TYPE [``:'a`` |-> ``:string``] source_next_bounds) >>
      qexistsl_tac [`G`, `PG`, `fmp_frame_base lo stk`, `w2n s.vs_fmp`, `source_live fn s`] >> simp[] >>
      qpat_assum `!env. fmp_base_analyze _ = SOME env ==> _` drule >> strip_tac >>
      rpt gen_tac >> strip_tac >> qpat_assum `!v b z. _` drule_all >> strip_tac >> simp[]
      >- (qpat_assum `i.inst_opcode = DALLOCA ==> _` drule >> strip_tac >>
          qpat_assum `!b z. out_prov _ _ _ _ = _ ==> _` drule >> simp[]) >>
      disj2_tac >> disj2_tac >> qexists_tac `u` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!infos env states. _` drule_all >> strip_tac >>
  qpat_assum `!env. fmp_base_analyze _ = SOME env ==> _` drule >> strip_tac >>
  irule source_advance_cuts >> simp[source_live_def] >>
  qexistsl_tac [`G`, `infos`, `s`] >> fs[source_live_def] >>
  rpt gen_tac >> strip_tac >>
  irule source_retained_cut_effect >> simp[] >>
  qexistsl_tac [`G`, `PG`, `source_live fn s`, `lo`, `s`] >> simp[source_live_def] >>
  conj_tac
  >- (strip_tac >> qpat_assum `i.inst_opcode = DALLOCA ==> _` drule >> strip_tac >>
      qexists_tac `out` >> simp[] >>
      conj_tac
      >- (drule_all source_analysis_fresh_output >> simp[])
      >> fs[lookup_var_def]) >>
  rpt gen_tac >> strip_tac >> qpat_assum `!v b z. _` drule_all >> strip_tac >> simp[] >>
  disj2_tac >> disj2_tac >> qexists_tac `u` >> simp[]
QED

Theorem source_advance_no_push[local]:
  wf_function fn /\ lookup_block l fn.fn_blocks = SOME bb /\
  k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i /\ i.inst_opcode <> DALLOCA /\
  fmp_reclaim_states infos fn = SOME states /\ fmp_base_analyze (fn_insts fn) = SOME env /\
  df_at NONE states l k = SOME a /\
  fmp_source_site_cuts fn env eb (live_vars_at (liveness_analyze fn) l k) G s a.frs_stack ==>
  ?b. df_at NONE states l (SUC k) = SOME b /\
      fmp_source_site_cuts fn env eb (live_vars_at (liveness_analyze fn) l k) G s b.frs_stack
Proof
  strip_tac >> irule source_advance_cuts >> simp[] >>
  qexistsl_tac [`G`,`infos`,`s`] >> simp[] >> rpt strip_tac >>
  Cases_on `fmp_clears_marks infos i` >>
  simp[fmp_apply_effect_def, fmp_empty_reclaim_state_def]
QED

Theorem source_label_reachable[local]:
  wf_function fn /\ all_reachable fn /\ lookup_block l fn.fn_blocks = SOME bb ==>
  MEM l (cfg_analyze fn).cfg_dfs_pre
Proof
  strip_tac >> irule fn_reachable_in_cfg_dfs_pre >> simp[] >>
  metis_tac[all_reachable_def, lookup_block_label, lookup_block_mem]
QED

Theorem source_call_params[local]:
  wf_function fn /\ wf_function (strip_dalloca_restores fn) /\ all_reachable (strip_dalloca_restores fn) /\
  active_inst fn i s /\ i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
  source_live_sites lo (w2n s.vs_fmp) (source_live fn s) G ==>
  param_sites (\(b,z). 0 < z ==> lo <= b /\ b+z <= w2n s.vs_fmp) (MAP (op_prov G) ops)
Proof
  strip_tac >> drule_all source_erased_active_step >> strip_tac >>
  `i.inst_opcode <> SETFMP` by simp[] >>
  qpat_x_assum `i.inst_opcode <> SETFMP ==> _` (drule_then strip_assume_tac) >>
  `MEM s.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre` by
    (drule_all source_label_reachable >> simp[]) >>
  drule_all source_liveness_before >> strip_tac >>
  simp[param_sites_def] >> Cases >> rpt strip_tac >>
  drule_all decode_invoke_prov_mem >> strip_tac >>
  fs[source_live_sites_def, source_live_def] >> metis_tac[]
QED

Theorem source_return_adopt_none[local]:
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  frame_reachable vs C stk PG G tn fn i s /\ active_inst fn i s /\
  step_inst fuel C i s = IntRet ret se ==> ret.iret_adopt_fmp = NONE
Proof
  strip_tac >>
  `i.inst_opcode <> INVOKE` by metis_tac[ptrSafeRunTheory.step_inst_intret_not_invoke] >>
  `step_inst_base i s = IntRet ret se` by metis_tac[step_inst_non_invoke] >>
  `i.inst_opcode <> SETFMP` by (drule step_inst_base_intret_opcodes >> strip_tac >> simp[]) >>
  `pre_fmp_opcode i.inst_opcode` by (drule_all fmp_source_opcodes >> simp[]) >>
  drule_all fmp_source_return >> simp[]
QED

Theorem source_return_vars:
  ret.iret_adopt_fmp = NONE /\
  bind_outputs outs ret.iret_values (adopt_return_fmp ret (merge_callee_state s se)) = SOME t ==>
  t.vs_current_bb = s.vs_current_bb /\
  !m. ~MEM m outs ==> lookup_var m (t with vs_inst_idx := k) = lookup_var m s
Proof
  strip_tac >> drule inv_bind_outputs_frame >> strip_tac >>
  conj_tac >- gvs[adopt_return_fmp_def, merge_callee_state_def] >>
  rpt strip_tac >> drule_all inv_bind_outputs_lookup_outside >>
  simp[adopt_return_fmp_def, merge_callee_state_def, lookup_var_def]
QED

(* Returning to a caller advances its saved INVOKE; provenance from that
   point is retained only outside the bound outputs. *)
Theorem source_resumed_sites:
  wf_function fn /\ wf_function (strip_dalloca_restores fn) /\
  all_reachable (strip_dalloca_restores fn) /\ ssa_form (strip_dalloca_restores fn) /\
  active_inst fn i s /\ i.inst_opcode = INVOKE /\
  t.vs_inst_idx = SUC s.vs_inst_idx /\ t.vs_fmp = s.vs_fmp /\
  t.vs_current_bb = s.vs_current_bb /\
  (!m. ~MEM m i.inst_outputs ==> lookup_var m t = lookup_var m s) /\
  source_frame_sites lo stk PG G fn s ==>
  source_frame_sites lo stk PG (DRESTRICT G (COMPL (set i.inst_outputs))) fn t
Proof
  strip_tac >> drule_all source_erased_active_step >> strip_tac >>
  `i.inst_opcode <> SETFMP` by simp[] >>
  qpat_x_assum `i.inst_opcode <> SETFMP ==> _` (drule_then strip_assume_tac) >>
  `MEM s.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre` by
    (drule_all source_label_reachable >> simp[]) >>
  drule_all source_liveness_before >> strip_tac >>
  `source_index fn t = SUC (source_index fn s)` by
    (qpat_x_assum `!t. t.vs_current_bb = _ ==> _` (qspec_then `t` mp_tac) >>
     `t with vs_inst_idx := SUC s.vs_inst_idx = t` by
       simp[venom_state_component_equality] >> simp[]) >>
  `!v site. MEM v (source_live fn t) /\
     FLOOKUP (DRESTRICT G (COMPL (set i.inst_outputs))) v = SOME site ==>
     MEM v (source_live fn s) /\ FLOOKUP G v = SOME site` by
    (simp[source_live_def, FLOOKUP_DRESTRICT] >> metis_tac[]) >>
  qpat_x_assum `source_frame_sites _ _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[source_frame_sites_def, LET_THM] >> BETA_TAC >> strip_tac >>
  simp[] >> conj_tac
  >- (fs[source_live_sites_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!infos env states. _` drule_all >> strip_tac >>
  `i.inst_opcode <> DALLOCA` by simp[] >>
  `fmp_source_site_cuts (strip_dalloca_restores fn) env (fmp_frame_base lo stk)
     (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) s.vs_current_bb
       (source_index fn s)) G s a.frs_stack` by fs[source_live_def] >>
  drule_all source_advance_no_push >> strip_tac >>
  qexists_tac `b` >> simp[] >>
  irule source_cuts_move >> goal_assum (drule_at Any) >> simp[GSYM source_live_def] >>
  conj_tac
  >- (rpt strip_tac >> qexists_tac `v` >> metis_tac[]) >>
  rpt strip_tac >> first_x_assum irule >>
  irule source_marks_not_written >> simp[] >> metis_tac[]
QED

(* A CFG join retains a newest-first prefix of the predecessor's exit
   marks. The successor PHIs leave that prefix unchanged. *)
Theorem source_edge_marks[local]:
  wf_function fn /\ fmp_base_analyze (fn_insts fn) = SOME env /\
  fmp_reclaim_states infos fn = SOME states /\
  lookup_block pl fn.fn_blocks = SOME pb /\ lookup_block sl fn.fn_blocks = SOME sb /\
  MEM sl (cfg_succs_of (cfg_analyze fn) pl) /\ pb.bb_instructions <> [] /\
  EL (PRE (LENGTH pb.bb_instructions)) pb.bb_instructions = i /\ i.inst_opcode <> DALLOCA /\
  df_at NONE states pl (PRE (LENGTH pb.bb_instructions)) = SOME a /\
  fmp_source_site_cuts fn env eb
    (live_vars_at (liveness_analyze fn) pl (PRE (LENGTH pb.bb_instructions))) G s a.frs_stack ==>
  ?b. df_at NONE states sl (phi_prefix_length sb.bb_instructions) = SOME b /\
      fmp_source_site_cuts fn env eb
        (live_vars_at (liveness_analyze fn) pl (PRE (LENGTH pb.bb_instructions))) G s b.frs_stack
Proof
  strip_tac >>
  `SUC (PRE (LENGTH pb.bb_instructions)) = LENGTH pb.bb_instructions /\
   PRE (LENGTH pb.bb_instructions) < LENGTH pb.bb_instructions` by
    (Cases_on `pb.bb_instructions` >> fs[]) >>
  drule_all source_advance_no_push >> strip_tac >>
  `MEM pb fn.fn_blocks /\ MEM sb fn.fn_blocks /\ pb.bb_label = pl /\ sb.bb_label = sl` by
    metis_tac[lookup_block_mem, lookup_block_label] >>
  `MEM sb.bb_label (cfg_succs_of (cfg_analyze fn) pb.bb_label) /\
   df_at NONE states pb.bb_label (LENGTH pb.bb_instructions) = SOME b` by metis_tac[] >>
  drule_all reclaim_fresh_edge >> strip_tac >>
  `df_at NONE states sl 0 = SOME s'` by metis_tac[] >>
  `phi_prefix_length sb.bb_instructions <= phi_prefix_length sb.bb_instructions` by simp[] >>
  drule_all source_phi_analysis_prefix >> strip_tac >>
  goal_assum (drule_at Any) >> metis_tac[fmp_source_cuts_take_prefix]
QED

Theorem source_phi_marks_unchanged[local]:
  ssa_form (strip_dalloca_restores fn) /\ enters_block fn post t /\
  fmp_source_site_cuts (strip_dalloca_restores fn) env eb live G s marks /\ MEM m marks ==>
  lookup_var m t = lookup_var m post
Proof
  rw[enters_block_def, lookup_var_def] >> simp[] >>
  irule eval_phis_flookup_not_phi_output >> qexists_tac `bb.bb_instructions` >> simp[] >>
  gen_tac >> ntac 2 disch_tac >>
  `MEM inst (fn_insts (strip_dalloca_restores fn))` by
    (simp[strip_dalloca_restores_insts, MEM_FILTER] >>
     metis_tac[fn_insts_def, fmp_fn_insts_blocks_intro, lookup_block_mem]) >>
  irule source_marks_not_written >> simp[] >> metis_tac[]
QED

Theorem source_block_origins[local]:
  wf_function (strip_dalloca_restores fn) /\ fn_inst_wf (strip_dalloca_restores fn) /\
  all_reachable (strip_dalloca_restores fn) /\ ssa_form fn /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
  lookup_block s.vs_current_bb (strip_dalloca_restores fn).fn_blocks = SOME pb /\
  lookup_block t.vs_current_bb (strip_dalloca_restores fn).fn_blocks = SOME sb /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME rb /\
  collect_phis sb.bb_instructions = collect_phis rb.bb_instructions /\
  MEM t.vs_current_bb (cfg_succs_of (cfg_analyze (strip_dalloca_restores fn)) s.vs_current_bb) /\
  post.vs_current_bb = t.vs_current_bb /\ post.vs_prev_bb = SOME s.vs_current_bb /\
  pb.bb_instructions <> [] /\ source_index fn s = PRE (LENGTH pb.bb_instructions) /\
  source_index fn t = phi_prefix_length sb.bb_instructions ==>
  !v b z. MEM v (source_live fn t) /\ FLOOKUP (entry_prov fn post G) v = SOME (b,z) ==>
    ?u. MEM u (source_live fn s) /\ FLOOKUP G u = SOME (b,z) /\
        !id. MEM id (fmp_bases env u) ==> MEM id (fmp_bases env v)
Proof
  strip_tac >>
  `MEM s.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre /\
   MEM t.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre` by
    (conj_tac >> irule source_label_reachable >> simp[] >> goal_assum (drule_at Any)) >>
  simp[source_live_def] >> rpt strip_tac >>
  drule_all fmp_stage_live_edge >> strip_tac >>
  irule fmp_source_phi_live_origin >> simp[] >> metis_tac[]
QED

Theorem source_block_sites:
  wf_function fn /\ ssa_form fn /\ wf_function (strip_dalloca_restores fn) /\
  fn_inst_wf (strip_dalloca_restores fn) /\ ssa_form (strip_dalloca_restores fn) /\
  all_reachable (strip_dalloca_restores fn) /\
  active_inst fn i s /\ is_terminator i.inst_opcode /\ i.inst_opcode <> DALLOCA /\
  step_inst fuel C i s = OK post /\ ~post.vs_halted /\ enters_block fn post t /\
  post.vs_fmp = s.vs_fmp /\ source_frame_sites lo stk PG G fn s /\
  (?infos env states. fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
                     fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states) ==>
  source_frame_sites lo stk PG (entry_prov fn post G) fn t
Proof
  strip_tac >> drule_all fmp_source_erased_block_edge >> strip_tac >>
  `source_index fn s = PRE (LENGTH epb.bb_instructions) /\
   source_index fn t = phi_prefix_length esb.bb_instructions` by simp[source_index_def] >>
  drule fmp_enters_block_frontier >> strip_tac >>
  qpat_x_assum `source_frame_sites _ _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[source_frame_sites_def, LET_THM] >> BETA_TAC >> strip_tac >>
  simp[] >> conj_tac
  >- (simp[source_live_sites_def] >> rpt gen_tac >> strip_tac >>
      drule_all source_block_origins >> strip_tac >>
      fs[source_live_sites_def] >>
      qpat_assum `!v b z. MEM v (source_live fn s) /\ _ ==> _` drule_all >> simp[]) >>
  qpat_assum `fmp_base_analyze _ = SOME env` (fn th => simp[th]) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!infos env states. _` drule_all >> strip_tac >>
  `df_at NONE states' s.vs_current_bb (PRE (LENGTH epb.bb_instructions)) = SOME a /\
   fmp_source_site_cuts (strip_dalloca_restores fn) env (fmp_frame_base lo stk)
     (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) s.vs_current_bb
       (PRE (LENGTH epb.bb_instructions))) G s a.frs_stack` by
    (qpat_assum `source_index fn s = _` (fn th => fs[source_live_def, th])) >>
  drule_all source_edge_marks >> strip_tac >>
  qexists_tac `b` >> simp[] >> irule source_cuts_move >> goal_assum (drule_at Any) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all source_block_origins >> fs[source_live_def]) >>
  rpt gen_tac >> strip_tac >>
  `lookup_var m t = lookup_var m post` by
    (drule_all source_phi_marks_unchanged >> simp[]) >>
  drule_all step_terminator_preserves_vars >> simp[]
QED

Theorem fmp_source_active_opcode[local]:
  EVERY (\fn. pre_fmp_syntax_ok fn /\
              EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn)) C.ctx_functions /\
  frame_reachable vs C stk PG G tn fn i s /\ active_inst fn i s ==>
  pre_fmp_syntax_ok fn /\ MEM i (fn_insts fn) /\ i.inst_opcode <> ALLOCA /\
  (pre_fmp_opcode i.inst_opcode \/ i.inst_opcode = SETFMP)
Proof
  strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >>
  drule contextActiveInstPropsTheory.active_inst_mem_fn_insts >>
  fs[pre_fmp_syntax_ok_def, EVERY_MEM] >> metis_tac[]
QED

Theorem fmp_source_single_writer[local]:
  FILTER (\j. MEM v j.inst_outputs) (fn_insts fn) = [d] /\
  MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = d
Proof
  strip_tac >>
  `MEM i (FILTER (\j. MEM v j.inst_outputs) (fn_insts fn))` by simp[MEM_FILTER] >>
  gvs[]
QED

Theorem fmp_source_mark_next[local]:
  pre_fmp_syntax_ok fn /\ MEM i (fn_insts fn) /\ i.inst_opcode <> ALLOCA /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  dalloca_no_wrap i s /\ step_inst fuel C i s = OK t /\
  eb <= w2n s.vs_fmp /\
  (!v d a. FILTER (\j. MEM v j.inst_outputs) (fn_insts fn) = [d] /\
           d.inst_opcode = DALLOCA /\ lookup_var v s = SOME a ==> eb <= w2n a) ==>
  eb <= w2n t.vs_fmp /\
  (!v d a. FILTER (\j. MEM v j.inst_outputs) (fn_insts fn) = [d] /\
           d.inst_opcode = DALLOCA /\ lookup_var v t = SOME a ==> eb <= w2n a)
Proof
  strip_tac >>
  `i.inst_opcode = DALLOCA ==>
     ?out. i.inst_outputs = [out] /\ lookup_var out t = SOME s.vs_fmp /\
           w2n s.vs_fmp <= w2n t.vs_fmp` by
    (strip_tac >> drule_all fmp_source_dalloca >> strip_tac >>
     qexists_tac `out` >> simp[]) >>
  conj_tac
  >- (Cases_on `i.inst_opcode = DALLOCA` >- metis_tac[arithmeticTheory.LESS_EQ_TRANS] >>
      Cases_on `i.inst_opcode = SETFMP`
      >- (drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
          `step_inst_base i s = OK t` by metis_tac[step_inst_non_invoke] >>
          drule_all fmpRestoreRuntimeTheory.setfmp_var_execution >> strip_tac >>
          gvs[] >> metis_tac[]) >>
      `pre_fmp_opcode i.inst_opcode` by
        (fs[pre_fmp_syntax_ok_def, EVERY_MEM] >> metis_tac[]) >>
      drule_all fmp_source_nonalloc_frontier >> simp[]) >>
  rpt strip_tac >>
  Cases_on `MEM v i.inst_outputs`
  >- (`i = d` by metis_tac[fmp_source_single_writer] >> gvs[]) >>
  drule_all venomInstPropsTheory.step_preserves_non_output_vars >>
  metis_tac[]
QED

Theorem fmp_source_mark_enter[local]:
  enters_block fn u t /\
  FILTER (\j. MEM v j.inst_outputs) (fn_insts fn) = [d] /\
  d.inst_opcode = DALLOCA ==> lookup_var v t = lookup_var v u
Proof
  rw[enters_block_def, lookup_var_def] >>
  simp[] >>
  irule eval_phis_flookup_not_phi_output >>
  qexists_tac `bb.bb_instructions` >> simp[] >> rpt strip_tac >>
  `MEM inst (fn_insts fn)` by metis_tac[fn_insts_def, fn_insts_blocks_MEM, lookup_block_mem] >>
  `inst = d` by metis_tac[fmp_source_single_writer] >> gvs[]
QED

Theorem fmp_source_entry_vars[local]:
  enters_block fn u t /\ u.vs_prev_bb = NONE ==> t.vs_vars = u.vs_vars
Proof
  simp[enters_block_def] >> rpt strip_tac >>
  qpat_x_assum `eval_phis _ _ = OK _` mp_tac >>
  Cases_on `bb.bb_instructions` >> simp[eval_phis_def] >>
  Cases_on `h.inst_opcode = PHI` >> simp[eval_phis_def] >>
  strip_tac >> gvs[eval_one_phi_def, AllCaseEqs()]
QED

Theorem fmp_source_reachable_mark_bound[local]:
  !vs C stk PG G tn fn i s.
  frame_reachable vs C stk PG G tn fn i s ==>
  vs.vs_vars = FEMPTY /\
  EVERY (\fn. pre_fmp_syntax_ok fn /\
              EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn)) C.ctx_functions /\
  (!stk PG G tn fn i s. frame_reachable vs C stk PG G tn fn i s ==>
     dalloca_no_wrap i s) ==>
  fmp_frame_base (w2n vs.vs_fmp) stk <= w2n s.vs_fmp /\
  (!v d a. FILTER (\j. MEM v j.inst_outputs) (fn_insts fn) = [d] /\
           d.inst_opcode = DALLOCA /\ lookup_var v s = SOME a ==>
           fmp_frame_base (w2n vs.vs_fmp) stk <= w2n a) /\
  (!pre f rest. stk = pre ++ f::rest ==>
      active_inst f.cf_fn f.cf_inst f.cf_state /\ f.cf_inst.inst_opcode = INVOKE /\
      fmp_frame_base (w2n vs.vs_fmp) rest <= w2n f.cf_state.vs_fmp /\
      (!v d a. FILTER (\j. MEM v j.inst_outputs) (fn_insts f.cf_fn) = [d] /\
               d.inst_opcode = DALLOCA /\ lookup_var v f.cf_state = SOME a ==>
               fmp_frame_base (w2n vs.vs_fmp) rest <= w2n a))
Proof
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac
  >- (rpt strip_tac >>
      drule fmp_enters_block_frontier >> simp[] >> strip_tac >>
      drule fmp_source_entry_vars >> simp[] >> strip_tac >>
      gvs[fmp_frame_base_def, lookup_var_def, FLOOKUP_EMPTY])
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

Resume fmp_source_reachable_mark_bound[next]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `_ ==> _ /\ _ /\ _` (drule_all_then strip_assume_tac) >>
  drule_all fmp_source_active_opcode >> strip_tac >>
  `dalloca_no_wrap i s` by metis_tac[] >>
  drule_all fmp_source_mark_next >> strip_tac >> gvs[lookup_var_def] >> metis_tac[]
QED

Resume fmp_source_reachable_mark_bound[block]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `_ ==> _ /\ _ /\ _` (drule_all_then strip_assume_tac) >>
  drule_all fmp_source_active_opcode >> strip_tac >>
  `i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA /\
   i.inst_opcode <> SETFMP` by
    (Cases_on `i.inst_opcode` >> gvs[is_terminator_def]) >>
  gvs[] >> drule_all fmp_source_nonalloc_frontier >> strip_tac >>
  drule fmp_enters_block_frontier >> strip_tac >> simp[] >>
  conj_tac
  >- (rpt strip_tac >>
      drule_all fmp_source_mark_enter >> strip_tac >>
      drule_all step_terminator_preserves_vars >> metis_tac[]) >>
  metis_tac[]
QED

Resume fmp_source_reachable_mark_bound[call]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `_ ==> _ /\ _ /\ _` (drule_all_then strip_assume_tac) >>
  `cs.vs_prev_bb = NONE /\ cs.vs_vars = FEMPTY /\ cs.vs_fmp = s.vs_fmp` by
    gvs[setup_callee_def, AllCaseEqs()] >>
  drule fmp_enters_block_frontier >> strip_tac >>
  drule_all fmp_source_entry_vars >> strip_tac >>
  simp[fmp_frame_base_def, lookup_var_def, FLOOKUP_EMPTY] >>
  Cases >> gvs[lookup_var_def] >> metis_tac[]
QED

Resume fmp_source_reachable_mark_bound[ret]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `_ ==> _ /\ _ /\ _` (drule_all_then strip_assume_tac) >>
  drule_all fmp_source_active_opcode >> strip_tac >>
  `i.inst_opcode <> INVOKE` by metis_tac[ptrSafeRunTheory.step_inst_intret_not_invoke] >>
  `step_inst_base i s = IntRet ret s_end` by metis_tac[step_inst_non_invoke] >>
  drule opcodeClassTheory.step_inst_base_intret_opcodes >> strip_tac >>
  gvs[pre_fmp_opcode_def] >>
  `ret.iret_adopt_fmp = NONE` by
    (irule (CONJUNCT1 rawReachableFmpTheory.run_defs_adopt_fmp_none) >>
     qpat_assum `step_inst _ _ _ _ = IntRet _ _` (irule_at Any) >> simp[]) >>
  drule_all fmp_return_caller_frontier >> strip_tac >>
  drule_all source_return_vars >> strip_tac >>
  qpat_assum `!pre f rest. _` (qspecl_then [`[]`, `f`, `stk`] mp_tac) >>
  simp[] >> strip_tac >> simp[] >>
  conj_tac
  >- (rpt strip_tac >>
      `~MEM v f.cf_inst.inst_outputs` by
        (strip_tac >>
         `MEM f.cf_inst (fn_insts f.cf_fn)` by
           metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
         `f.cf_inst = d` by metis_tac[fmp_source_single_writer] >> gvs[]) >>
      `lookup_var v f.cf_state = SOME a` by metis_tac[] >>
      metis_tac[]) >>
  rpt strip_tac >>
  qpat_x_assum `!pre f rest. _` (qspec_then `f::pre` mp_tac) >>
  simp[] >> metis_tac[]
QED

Finalise fmp_source_reachable_mark_bound[local]


Theorem fmp_saved_below_frame_base[local]:
  !stk raw0.
  (!pre f rest. stk = pre ++ f::rest ==>
    fmp_frame_base raw0 rest <= w2n f.cf_state.vs_fmp) ==>
  EVERY (\f. w2n f.cf_state.vs_fmp <= fmp_frame_base raw0 stk) stk
Proof
  Induct >> simp[fmp_frame_base_def] >> rpt strip_tac >>
  `fmp_frame_base raw0 stk <= w2n h.cf_state.vs_fmp` by
    (qpat_assum `!pre f rest. _` (qspecl_then [`[]`, `h`, `stk`] mp_tac) >> simp[]) >>
  `EVERY (\f. w2n f.cf_state.vs_fmp <= fmp_frame_base raw0 stk) stk` by
    (first_x_assum irule >> rpt strip_tac >>
     qpat_x_assum `!pre f rest. _` (qspec_then `h::pre` mp_tac) >> simp[] >>
     metis_tac[]) >>
  fs[EVERY_MEM] >> metis_tac[LESS_EQ_TRANS]
QED

Theorem fmp_source_reachable_saved_bound:
  frame_reachable vs C stk PG G tn fn i s /\
  vs.vs_vars = FEMPTY /\
  EVERY (\fn. pre_fmp_syntax_ok fn /\
              EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn)) C.ctx_functions /\
  (!stk PG G tn fn i s. frame_reachable vs C stk PG G tn fn i s ==>
     dalloca_no_wrap i s) ==>
  EVERY (\f. w2n f.cf_state.vs_fmp <= fmp_frame_base (w2n vs.vs_fmp) stk) stk
Proof
  strip_tac >> drule_all fmp_source_reachable_mark_bound >> strip_tac >>
  irule fmp_saved_below_frame_base >> metis_tac[]
QED

Theorem fmp_entry_source_cuts[local]:
  wf_function g /\ fn_entry_state g s /\
  fmp_reclaim_states infos (strip_dalloca_restores g) = SOME states ==>
  ?a. df_at NONE states s.vs_current_bb
         (fmp_erased_index
           (case lookup_block s.vs_current_bb g.fn_blocks of
              SOME bb => bb.bb_instructions | NONE => []) s.vs_inst_idx) = SOME a /\
      fmp_source_site_cuts (strip_dalloca_restores g) env eb
        (live_vars_at (liveness_analyze (strip_dalloca_restores g))
          s.vs_current_bb
          (fmp_erased_index
            (case lookup_block s.vs_current_bb g.fn_blocks of
              SOME bb => bb.bb_instructions | NONE => []) s.vs_inst_idx)) G s a.frs_stack
Proof
  strip_tac >>
  `fn_entry_label (strip_dalloca_restores g) = SOME s.vs_current_bb /\
   s.vs_inst_idx = 0` by fs[fn_entry_state_def, fmp_strip_entry_label] >>
  `?ebb. entry_block (strip_dalloca_restores g) = SOME ebb /\
         ebb.bb_label = s.vs_current_bb` by
    (qpat_assum `fn_entry_label (strip_dalloca_restores g) = SOME s.vs_current_bb` mp_tac >>
     PURE_REWRITE_TAC [fn_entry_label_def] >> simp[NoAsms, AllCaseEqs()] >>
     metis_tac[]) >>
  `wf_function (strip_dalloca_restores g)` by simp[fmp_strip_wf_function] >>
  drule_all reclaim_fresh_entry >> strip_tac >>
  qexists `s'` >> gvs[fmp_erased_index_def]
QED

Theorem source_frame_sites_entry:
  wf_function fn /\ fn_entry_state fn s /\
  lo <= fmp_frame_base lo stk /\ fmp_frame_base lo stk <= w2n s.vs_fmp /\
  EVERY (\f. w2n f.cf_state.vs_fmp <= w2n s.vs_fmp) stk /\
  param_sites (\(b,z). 0 < z ==> lo <= b /\ b + z <= fmp_frame_base lo stk) PG ==>
  source_frame_sites lo stk PG FEMPTY fn s
Proof
  simp[source_frame_sites_def, source_live_sites_def, FLOOKUP_EMPTY,
       source_index_def, source_live_def] >> rpt strip_tac >>
  irule fmp_entry_source_cuts >> simp[] >> metis_tac[]
QED

Theorem fmp_frame_sites_with_cuts[local]:
  !vs C stk PG G tn fn inst s.
  frame_reachable vs C stk PG G tn fn inst s ==>
  !rpolicy C' n.
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\ fmp_free_ctx C /\
  (!stk PG G tn fn inst s. frame_reachable vs C stk PG G tn fn inst s /\
    gas_cut n vs s ==> ?P. fn_static_ptr_ok P fn) /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
                dalloca_no_wrap inst s) /\ gas_cut n vs s ==>
  source_frame_sites (w2n vs.vs_fmp) stk PG G fn s /\ source_saved_sites (w2n vs.vs_fmp) stk
Proof
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac
  >- suspend "entry"
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

Resume fmp_frame_sites_with_cuts[entry]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  simp[source_saved_sites_def] >>
  `MEM fn C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  drule_all source_sites_static >> strip_tac >>
  drule fmp_enters_block_frontier >> strip_tac >>
  simp[source_frame_sites_def, fmp_frame_base_def, source_live_sites_def, param_sites_def] >>
  rpt gen_tac >> strip_tac >>
  `fn_entry_label fn = SOME
     (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>).vs_current_bb` by simp[] >>
  drule_all source_erased_entry_marks >> strip_tac >> qexists_tac `a` >> simp[]
QED

Resume fmp_frame_sites_with_cuts[next]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `gas_cut n vs s` by
    (irule gas_cut_readings_mono >> first_assum (irule_at Any) >> simp[] >>
     irule step_inst_noninvoke_readings_le >> metis_tac[]) >>
  qpat_x_assum `!rpolicy C' n. _` (qspecl_then [`rpolicy`, `C'`, `n`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >> simp[] >>
  drule_all frame_reachable_raw_certificate >> strip_tac >>
  drule_all source_sites_static >> strip_tac >>
  drule_all fmp_source_certified_analysis >> strip_tac >>
  Cases_on `inst.inst_opcode = SETFMP`
  >- (irule source_restore_sites >> simp[] >> metis_tac[]) >>
  drule_all fmp_source_opcodes >> strip_tac >> fs[] >>
  qpat_assum `!fn inst s. raw_reachable _ _ _ _ _ /\ _ ==> _` drule_all >> strip_tac >>
  qpat_assum `!stk PG G tn fn inst s. frame_reachable _ _ _ _ _ _ _ _ _ /\ _ ==> _`
    drule_all >> strip_tac >>
  irule source_retained_sites >> simp[] >> metis_tac[]
QED

Resume fmp_frame_sites_with_cuts[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> DALLOCA /\ inst.inst_opcode <> SETFMP` by
    (conj_tac >- (disch_tac >> fs[is_terminator_def]) >>
     conj_tac >> disch_tac >> fs[is_terminator_def]) >>
  `gas_cut n vs s` by
    (irule gas_cut_readings_mono >> first_assum (irule_at Any) >>
     drule enters_block_readings >> strip_tac >> simp[] >>
     irule step_inst_noninvoke_readings_le >> metis_tac[]) >>
  qpat_x_assum `!rpolicy C' n. _` (qspecl_then [`rpolicy`, `C'`, `n`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >> simp[] >>
  drule_all source_sites_active_member >> strip_tac >>
  drule_all source_sites_static >> strip_tac >>
  drule_all source_sites_erased_static >> strip_tac >>
  drule_all fmp_source_opcodes >> strip_tac >> fs[] >>
  drule_all fmp_source_nonalloc_frontier >> strip_tac >>
  drule_all fmp_source_certified_analysis >> strip_tac >>
  qpat_assum `!stk PG G tn fn inst s. frame_reachable _ _ _ _ _ _ _ _ _ /\ _ ==> _`
    drule_all >> strip_tac >>
  irule source_block_sites >> simp[] >> metis_tac[]
QED

Resume fmp_frame_sites_with_cuts[call]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `gas_cut n vs s` by
    (drule enters_block_readings >> drule gas_setup_callee_readings >>
     rpt strip_tac >> gvs[gas_cut_def]) >>
  qpat_x_assum `!rpolicy C' n. _` (qspecl_then [`rpolicy`, `C'`, `n`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  reverse conj_tac >- simp[source_saved_sites_cons] >>
  drule_all source_sites_active_member >> strip_tac >>
  drule_all source_sites_static >> strip_tac >>
  drule_all source_sites_erased_static >> strip_tac >>
  `MEM fn' C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function fn'` by metis_tac[source_sites_static] >>
  drule setup_callee_frame >> strip_tac >>
  drule fmp_enters_block_frontier >> strip_tac >>
  drule dftRunRelTheory.dft_setup_callee_entry >> strip_tac >>
  qpat_x_assum `source_frame_sites _ _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[source_frame_sites_def, LET_THM] >> BETA_TAC >> strip_tac >>
  `w2n vs.vs_fmp <= w2n s.vs_fmp` by decide_tac >>
  drule_all source_call_params >> strip_tac >>
  simp[fmp_frame_base_def, source_live_sites_def] >>
  rpt gen_tac >> strip_tac >>
  drule_all source_erased_entry_marks >> strip_tac >> qexists_tac `a` >> simp[]
QED

Resume fmp_frame_sites_with_cuts[ret]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `LENGTH s'.vs_gas_readings <= LENGTH s.vs_gas_readings` by
    (drule_all return_readings_le >> simp[]) >>
  `gas_cut n vs s` by
    (irule gas_cut_readings_mono >> qexists `s'` >> gvs[gas_cut_def]) >>
  qpat_x_assum `!rpolicy C' n. _` (qspecl_then [`rpolicy`, `C'`, `n`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  fs[source_saved_sites_cons] >>
  drule_all source_return_adopt_none >> strip_tac >>
  drule_all fmp_return_caller_frontier >> strip_tac >>
  drule_all source_return_vars >> strip_tac >>
  drule_all frame_reachable_raw_certificate >> strip_tac >>
  `MEM f.cf_fn C.ctx_functions` by fs[frame_stack_prefix_def] >>
  drule_all source_sites_static >> strip_tac >>
  drule_all source_sites_erased_static >> strip_tac >>
  irule source_resumed_sites >> simp[] >> qexists_tac `f.cf_state` >> simp[] >>
  qpat_x_assum `!k. s'.vs_current_bb = _ /\ _`
    (qspec_then `SUC f.cf_state.vs_inst_idx` mp_tac) >> simp[]
QED

Finalise fmp_frame_sites_with_cuts[local]

Theorem fmp_frame_sites_invariant_upto:
  !vs C stk PG G tn fn inst s.
  frame_reachable vs C stk PG G tn fn inst s ==>
  !rpolicy C' n.
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\ fmp_free_ctx C /\
  (!stk PG G tn fn inst s. frame_reachable vs C stk PG G tn fn inst s /\
    gas_cut n vs s ==> ?P. fn_static_ptr_ok P fn) /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
                dalloca_no_wrap inst s) /\ gas_cut n vs s ==>
  (w2n vs.vs_fmp <= fmp_frame_base (w2n vs.vs_fmp) stk /\
   fmp_frame_base (w2n vs.vs_fmp) stk <= w2n s.vs_fmp /\
   EVERY (\f. w2n f.cf_state.vs_fmp <= w2n s.vs_fmp) stk /\
   prov_sites (\(b,z). 0 < z ==> w2n vs.vs_fmp <= b /\ b + z <= w2n s.vs_fmp)
     (DRESTRICT G (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
       s.vs_current_bb
       (fmp_erased_index
         (case lookup_block s.vs_current_bb fn.fn_blocks of
            SOME bb => bb.bb_instructions | NONE => []) s.vs_inst_idx)))) /\
   param_sites (\(b,z). 0 < z ==> w2n vs.vs_fmp <= b /\
                  b + z <= fmp_frame_base (w2n vs.vs_fmp) stk) PG) /\
  (!pre f rest. stk = pre ++ f::rest ==>
   w2n vs.vs_fmp <= fmp_frame_base (w2n vs.vs_fmp) rest /\
   fmp_frame_base (w2n vs.vs_fmp) rest <= w2n f.cf_state.vs_fmp /\
   EVERY (\g. w2n g.cf_state.vs_fmp <= w2n f.cf_state.vs_fmp) rest /\
   prov_sites (\(b,z). 0 < z ==> w2n vs.vs_fmp <= b /\
                     b + z <= w2n f.cf_state.vs_fmp)
     (DRESTRICT f.cf_prov (set (live_vars_at (liveness_analyze (strip_dalloca_restores f.cf_fn))
       f.cf_state.vs_current_bb
       (fmp_erased_index
         (case lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks of
            SOME bb => bb.bb_instructions | NONE => []) f.cf_state.vs_inst_idx)))) /\
   param_sites (\(b,z). 0 < z ==> w2n vs.vs_fmp <= b /\
                  b + z <= fmp_frame_base (w2n vs.vs_fmp) rest) f.cf_params)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule fmp_frame_sites_with_cuts >>
  disch_then (qspecl_then [`rpolicy`, `C'`, `n`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  simp[source_live_sites_restrict] >> conj_tac
  >- fs[source_frame_sites_def, source_live_def, source_index_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `source_saved_sites _ _` (mp_tac o REWRITE_RULE [source_saved_sites_def]) >>
  disch_then (qspecl_then [`pre`,`f`,`rest`] mp_tac) >>
  simp[source_frame_sites_def, source_live_def, source_index_def]
QED

Theorem fmp_stage_site_inputs[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom ==>
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\ fmp_free_ctx C /\ vs.vs_fmp = fmp /\
  (!stk PG G tn fn inst s. frame_reachable vs C stk PG G tn fn inst s ==>
       ?P. fn_static_ptr_ok P fn) /\
  (!fn inst s. raw_reachable vs C fn inst s ==> dalloca_no_wrap inst s)
Proof
  strip_tac >>
  gvs[fmp_stage_ctx_def, o1_pre_def, o1_inv_def, o1_static_inv_def] >>
  conj_tac
  >- (rpt strip_tac >> drule_all frame_reachable_raw_certificate >> strip_tac >>
      fs[EVERY_MEM] >> metis_tac[]) >>
  fs[mem_inv_raw_reachable, static_mem_ok_def] >> metis_tac[]
QED

Theorem fmp_frame_sites_invariant[local]:
  !vs C stk PG G tn fn inst s.
  frame_reachable vs C stk PG G tn fn inst s ==>
  !rpolicy D C' vs' fmp eom.
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom ==>
  (w2n fmp <= fmp_frame_base (w2n fmp) stk /\
   fmp_frame_base (w2n fmp) stk <= w2n s.vs_fmp /\
   EVERY (\f. w2n f.cf_state.vs_fmp <= w2n s.vs_fmp) stk /\
   prov_sites (\(b,z). 0 < z ==> w2n fmp <= b /\ b + z <= w2n s.vs_fmp)
     (DRESTRICT G (set (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
       s.vs_current_bb
       (fmp_erased_index
         (case lookup_block s.vs_current_bb fn.fn_blocks of
            SOME bb => bb.bb_instructions | NONE => []) s.vs_inst_idx)))) /\
   param_sites (\(b,z). 0 < z ==> w2n fmp <= b /\
                  b + z <= fmp_frame_base (w2n fmp) stk) PG) /\
  (!pre f rest. stk = pre ++ f::rest ==>
   w2n fmp <= fmp_frame_base (w2n fmp) rest /\
   fmp_frame_base (w2n fmp) rest <= w2n f.cf_state.vs_fmp /\
   EVERY (\g. w2n g.cf_state.vs_fmp <= w2n f.cf_state.vs_fmp) rest /\
   prov_sites (\(b,z). 0 < z ==> w2n fmp <= b /\
                     b + z <= w2n f.cf_state.vs_fmp)
     (DRESTRICT f.cf_prov (set (live_vars_at (liveness_analyze (strip_dalloca_restores f.cf_fn))
       f.cf_state.vs_current_bb
       (fmp_erased_index
         (case lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks of
            SOME bb => bb.bb_instructions | NONE => []) f.cf_state.vs_inst_idx)))) /\
   param_sites (\(b,z). 0 < z ==> w2n fmp <= b /\
                  b + z <= fmp_frame_base (w2n fmp) rest) f.cf_params)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule fmp_stage_site_inputs >> strip_tac >>
  drule fmp_frame_sites_invariant_upto >>
  disch_then (qspecl_then [`rpolicy`, `C'`, `SUC (LENGTH vs.vs_gas_readings)`] mp_tac) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  asm_rewrite_tac[]
QED


Theorem source_frame_sites_bounds:
  source_frame_sites lo stk PG G fn s ==>
  lo <= fmp_frame_base lo stk /\ fmp_frame_base lo stk <= w2n s.vs_fmp /\
  EVERY (\h. !b z. h = SOME (b,z) /\ 0 < z ==> b + z <= fmp_frame_base lo stk) PG /\
  (!bb v b z. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
           s.vs_current_bb (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) /\
    FLOOKUP G v = SOME (b,z) /\ 0 < z ==> b + z <= w2n s.vs_fmp)
Proof
  simp[source_frame_sites_def, source_live_sites_def, source_live_def, source_index_def,
       EVERY_MEM, param_sites_def, FORALL_PROD] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem source_frame_sites_cuts:
  source_frame_sites lo stk PG G fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states ==>
  ?st. df_at NONE states s.vs_current_bb
         (fmp_erased_index bb.bb_instructions s.vs_inst_idx) = SOME st /\
       fmp_source_site_cuts (strip_dalloca_restores fn) env (fmp_frame_base lo stk)
         (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) s.vs_current_bb
           (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) G s st.frs_stack
Proof
  simp[source_frame_sites_def, source_live_def, source_index_def] >>
  strip_tac >> first_x_assum drule_all >> simp[]
QED

Theorem fmp_source_frame_cut_witness_upto:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row 3) C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\ fmp_free_ctx C /\
  (!stk PG G tn fn inst s. frame_reachable vs C stk PG G tn fn inst s /\
    gas_cut n vs s ==> ?P. fn_static_ptr_ok P fn) /\
  (!fn inst s. raw_reachable vs C fn inst s /\ gas_cut n vs s ==>
                dalloca_no_wrap inst s) /\
  frame_reachable vs C stk PG G tn fn inst s /\ gas_cut n vs s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states ==>
  ?st.
    df_at NONE states s.vs_current_bb
      (fmp_erased_index bb.bb_instructions s.vs_inst_idx) = SOME st /\
    fmp_source_site_cuts (strip_dalloca_restores fn) env
      (fmp_frame_base (w2n vs.vs_fmp) stk)
      (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) s.vs_current_bb
        (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) G s st.frs_stack
Proof
  strip_tac >> drule fmp_frame_sites_with_cuts >>
  disch_then (qspecl_then [`rpolicy`, `C'`, `n`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  drule_all source_frame_sites_cuts >> simp[]
QED

Theorem fmp_source_frame_cut_witness:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
  fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states ==>
  ?st.
    df_at NONE states s.vs_current_bb
      (fmp_erased_index bb.bb_instructions s.vs_inst_idx) = SOME st /\
    fmp_source_site_cuts (strip_dalloca_restores fn) env
      (fmp_frame_base (w2n fmp) stk)
      (live_vars_at (liveness_analyze (strip_dalloca_restores fn)) s.vs_current_bb
        (fmp_erased_index bb.bb_instructions s.vs_inst_idx)) G s st.frs_stack
Proof
  strip_tac >> drule fmp_stage_site_inputs >> strip_tac >>
  mp_tac (Q.INST [`n` |-> `SUC (LENGTH vs.vs_gas_readings)`]
    fmp_source_frame_cut_witness_upto) >>
  simp[] >> metis_tac[]
QED

Theorem fmp_stage_frame_sites:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s ==>
  w2n fmp <= fmp_frame_base (w2n fmp) stk /\
  fmp_frame_base (w2n fmp) stk <= w2n s.vs_fmp /\
  EVERY (\f. w2n f.cf_state.vs_fmp <= w2n s.vs_fmp) stk /\
  (!v b z. FLOOKUP G v = SOME (b,z) /\ 0 < z /\
     MEM v (live_vars_at (liveness_analyze (strip_dalloca_restores fn))
     s.vs_current_bb
     (fmp_erased_index
       (case lookup_block s.vs_current_bb fn.fn_blocks of
          SOME bb => bb.bb_instructions | NONE => []) s.vs_inst_idx)) ==>
     w2n fmp <= b /\ b + z <= w2n s.vs_fmp) /\
  EVERY (\h. !b z. h = SOME (b,z) /\ 0 < z ==>
               b + z <= fmp_frame_base (w2n fmp) stk) PG
Proof
  strip_tac >> drule fmp_frame_sites_invariant >>
  disch_then drule >> strip_tac >>
  qpat_x_assum `!pre f rest. _` kall_tac >>
  fs[source_live_sites_restrict, source_live_sites_def, param_sites_def, EVERY_MEM] >>
  conj_tac >- metis_tac[] >> rpt strip_tac >> gvs[] >>
  first_x_assum drule >> simp[]
QED
