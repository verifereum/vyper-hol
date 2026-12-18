(* Sufficient gas for the identity finalizer: the cases from which the
 * sufficient-gas companions of vyper_call_correct_guarded and e2e_deploy_correctness
 * are joined.  The companions themselves are stated separately.
 *
 * vyper_call_correct_guarded holds for any gas, so it lets the frame run out of gas.
 * Here, sufficient extra gas prevents OutOfGas at the entry frame's depth.
 * The bound charges revert-data copying and the following steps.
 *
 * Contents:
 *   vyper_call_gas_sufficient_identity -- the call case, identity finalizer
 *   e2e_deploy_gas_sufficient_identity -- the deployment case
 *
 * Only gas starvation is ruled out: a StackOverflow outcome, which
 * frame_resource_starved also allows, does not depend on gas.
 *
 * The call case joins uniform runtime-unit fuel, the dispatch rejection
 * or selected-call certificate, the O1 bound, and codegen gas sufficiency.
 *
 * A code deposit larger than max_code_size causes OutOfGas at any gas.
 *
 * The call theorem, S1b and S6b rely on the lowering's bounded ABI decoder
 * checking each range before it loads from it, as it does today.
 *)
Theory e2eGasSufficient
Ancestors
  e2eModsSourceBoundary
  createSizeExit e2eModsDefs e2eDeployModsDefs e2eDefs e2eProducers e2eEntry e2eOptEntry unitTransformDefs ctorDeployNoCreate
  stackPlanGen[qualified,ignore_grammar] loweringCreateSource
  contextRawReachable venomLayout ctorCallFreeExpr
  ptrDiscipline lowerDloadDefs e2eComposition sourceUnitExitSafe
  sourceUnitExecution sourceUnitCreateSizeRun exprSimHypsDefs
  entryCreateExit entryCreateReject o1CreateSizeTransport
  o1PipelineCorrect o1PipelineCompose o1PassContract contextCodegenRel
  o1StaticPipelineCorrect o1ComposeSupport runtimeLabelReadiness
  linkedDeployGasTail frameJointTrace frameJointTransition frameRawProjection dftGasInvOracleFrame staticAbortDefs
  requestCutGasCount createExcuseGasBound createExitCorrectness
  fnFrameSymbolicPrefix createHaltWindowInduction asmOptOwnReadTraceRecordingExit
  asmDataEnv asmSymOwnStep asmOwnReadTrace asmFinalizerPrefixStatic
  fnPlanPlaceRevertPostamble decodeAbortDefs codegenEntryRel codegenSymRel
  codegenRel ownSymSrcUnit deployFrameReplay
  asmFrameRel asmSymSem asmIR asmWf frameStep vfmDecreasesGas finite_map venomWf venomExecProofs
  vyperLoweringCorrect loweringRuntimeCorrect loweringMemCorrect
  loweringShapeProps loweringShapeSource passSimulationDefs contextCodegenRel
  codegenCorrectness codegenGasAsmOpt immutableCodeLayout frameOutcome frameGas
  asmOptNonemptyFinalizer codegenLabelDisciplined frameRel gasFocusOptLabelFlow[qualified,ignore_grammar] codegenSymOwnRel
  venomRunBounded unitMemInv o1OpcodeAbsence
  loweringRuntimeNoCreate venomPipelineDriverProps fragFuelUnit
  e2eCorrectness loweringCalldataCorrect dispatchedValueSelection callPremiseDispatch entryStateRel
  callRawVariant callDynamicMemory[qualified,ignore_grammar] vyperTypeContract
  asmOptimizer callTrace
  e2eDeployAtMarks e2eDeployDefs e2eDeployRawFmp ctorDeployDefs ctorDeployBodyJoint
  ctorDeployFrame ctorDeployShape ctorDeployDefsReach ctorDeployInitcode
  ctorDeployEntry ctorDeployDead ctorDeployRunBounded ctorDeployImmBudget
  ctorDeployMemoryFrontier deployUnitExecution deployUnitExitSafe deployUnitProducers o1SafeUpto
  ctorDeployLoweringSource deployDynamicMemory
  vfmExecution vfmExecutionProp vfmContext list rich_list pair
  ctorDeployRawEntryFacts deployUnitCreateSizeRun entryCreateExit
  o1CreateSizeTransport unitShapeDefs venomState venomInst
  acceptedContextPhi[qualified,ignore_grammar]
  createHaltDefs createHaltRun venomCompilerWf
  fcgPruning fcgDefs irSupply extCallOracle arithmetic

val _ = Parse.hide "tops";
val _ = Parse.hide "body";

(* ===== Entry facts preserved by add_frame_gas ===== *)

(* Only gas fields change, so the account maps and the return data the
   two bounds range over are the same. *)
Theorem add_frame_gas_bounded:
  !B g es.
    (balance_bounded B (add_frame_gas g es) <=> balance_bounded B es) /\
    (returndata_bounded (add_frame_gas g es) <=> returndata_bounded es)
Proof
  rpt gen_tac >> Cases_on `es.contexts`
  >- simp[add_frame_gas_def]
  >> PairCases_on `h` >>
  drule add_frame_gas_contexts >> disch_then (qspec_then `g` assume_tac) >>
  simp[vfmTotalBalanceTheory.balance_bounded_def,
       vfmExecutionPropTheory.all_accounts_def,
       vfmReturndataBoundTheory.returndata_bounded_def,
       add_frame_gas_fields, MAP_MAP_o, combinTheory.o_DEF, EVERY_MAP]
QED

Theorem entry_venom_state_add_frame_gas:
  !prog cp g es.
    entry_venom_state prog cp (add_frame_gas g es) =
    entry_venom_state prog cp es with
      <| vs_outcomes := MAP SND (call_trace (add_frame_gas g es));
         vs_gas_readings := gas_readings (add_frame_gas g es) |>
Proof
  rpt gen_tac >> Cases_on `es.contexts`
  >- simp[add_frame_gas_def, entry_venom_state_def] >>
  PairCases_on `h` >> simp[add_frame_gas_def, entry_venom_state_def]
QED

Theorem initial_ctx_rel_add_frame_gas[local]:
  !cp prog ctx vs es g.
    initial_ctx_rel cp prog ctx vs es ==>
    initial_ctx_rel cp prog ctx
      (vs with
        <| vs_outcomes := MAP SND (call_trace (add_frame_gas g es));
           vs_gas_readings := gas_readings (add_frame_gas g es) |>)
      (add_frame_gas g es)
Proof
  rpt gen_tac >> strip_tac >>
  `wf_state (add_frame_gas g es)` by
    (irule add_frame_gas_wf_state >> fs[initial_ctx_rel_def]) >>
  fs[initial_ctx_rel_def] >>
  drule add_frame_gas_contexts >>
  disch_then (qspec_then `g` assume_tac) >>
  `(add_frame_gas g es).originalAccounts = es.originalAccounts` by
    simp[add_frame_gas_def] >>
  qexistsl_tac [
    `ctxt with msgParams updated_by (\p. p with gasLimit updated_by $+ g)`,
    `rb`,
    `MAP (\x. (FST x with <| gasUsed updated_by $+ g;
                msgParams updated_by (\p. p with gasLimit updated_by $+ g) |>,
              SND x)) rest`] >>
  gvs[initial_state_rel_def, initial_codegen_state_rel_def,
     stack_params_rel_def, msg_ctx_rel_def, blockhash_rel_def,
     add_frame_gas_fields]
QED

(* The source boundary and code layout ignore the two traced streams.
   The codegen boundary keeps the streams of the raised state itself. *)
Theorem call_gas_entry_rel[local]:
  !tops prog am tx es u cp policy g.
    call_state_rel tops (assemble prog) am tx es /\
    codegen_assembly policy u = SOME prog /\ unit_shape_ok u ==>
    initial_venom_state_rel tops am tx
      (entry_venom_state prog cp (add_frame_gas g es)) /\
    initial_ctx_rel cp prog u.cu_context
      (entry_venom_state prog cp (add_frame_gas g es)) (add_frame_gas g es) /\
    code_layout_valid (entry_venom_state prog cp (add_frame_gas g es))
Proof
  rpt strip_tac >> rename1 `entry_venom_state prog cplan (add_frame_gas g es)`
  >- (drule entry_venom_state_initial_venom_state_rel >>
      disch_then (qspec_then `cplan` mp_tac) >>
      simp[entry_venom_state_add_frame_gas, initial_venom_state_rel_def,
           venom_env_rel_def])
  >- (drule_all entry_venom_state_initial_ctx_rel >>
      disch_then (qspec_then `cplan` assume_tac) >>
      drule initial_ctx_rel_add_frame_gas >>
      disch_then (qspec_then `g` mp_tac) >>
      simp[entry_venom_state_add_frame_gas]) >>
  drule_all generated_entry_code_layout_shape >>
  disch_then (qspec_then `cplan` mp_tac) >>
  simp[entry_venom_state_add_frame_gas, code_layout_valid_def]
QED

(* The creation frame's relation at the new gas: only gas fields change. *)
Theorem deploy_state_rel_add_frame_gas:
  !tops bc am tx g es.
    deploy_state_rel tops bc am tx es ==>
    deploy_state_rel tops bc am tx (add_frame_gas g es)
Proof
  rpt gen_tac >> rewrite_tac[deploy_state_rel_def] >> strip_tac >>
  drule add_frame_gas_contexts >> disch_then (qspec_then `g` assume_tac) >>
  `(add_frame_gas g es).originalAccounts = es.originalAccounts` by
    simp[add_frame_gas_def] >>
  qexistsl_tac [
    `ctxt with msgParams updated_by (\p. p with gasLimit updated_by $+ g)`,
    `rb`,
    `MAP (\x. (FST x with <| gasUsed updated_by $+ g;
                msgParams updated_by (\p. p with gasLimit updated_by $+ g) |>,
              SND x)) rest`,
    `args_bytes`] >>
  simp[add_frame_gas_wf_state, add_frame_gas_fields, add_frame_gas_bounded]
QED

(* ===== The gas theorems' exemptions ===== *)

(* The correctness exemptions, plus a source run that stops on an oversized
   CREATE initcode: the EVM answers that CREATE with OutOfGas at every gas
   limit (EIP-3860), so no gas is enough. *)
Definition gas_source_exempt_def:
  gas_source_exempt tops tx
    (src : (value + exception) # abstract_machine # call_request list) <=>
    source_exempt tops src \/
    FST src = INR (Error (RuntimeError "create initcode too large")) \/
    (tx.is_static /\
     ((?m. m <> "msg.gas: no gas reading" /\
           FST src = INR (Error (RuntimeError m))) \/
      FST src = INR (AssertException "UNREACHABLE")))
End

Definition deploy_gas_source_exempt_def:
  deploy_gas_source_exempt tops
    (src : (abstract_machine # call_request list) + exception) <=>
    deploy_source_exempt tops src \/
    src = INR (Error (RuntimeError "create initcode too large"))
End

Theorem gas_source_exempt_mods_singleton:
  gas_source_exempt_mods [(NONE, tops)] tx src <=> e2eGasSufficient$gas_source_exempt tops tx src
Proof
  simp[gas_source_exempt_mods_def, gas_source_exempt_def,
       source_exempt_mods_singleton]
QED

Theorem deploy_gas_source_exempt_mods_singleton:
  deploy_gas_source_exempt_mods [(NONE, tops)] src <=>
  e2eGasSufficient$deploy_gas_source_exempt tops src
Proof
  simp[deploy_gas_source_exempt_mods_def, deploy_gas_source_exempt_def,
       deploy_source_exempt_mods_singleton]
QED

Theorem opt_entry_state_identity_add_frame_gas:
  !tops am tx prog cp es g.
    call_state_rel tops (assemble prog) am tx es ==>
    opt_entry_state prog prog cp (add_frame_gas g es) =
    entry_venom_state prog cp (add_frame_gas g es)
Proof
  rpt strip_tac >>
  `(FST (HD (add_frame_gas g es).contexts)).msgParams.code =
     (FST (HD es.contexts)).msgParams.code` by
    (Cases_on `es.contexts` >- simp[add_frame_gas_def] >>
     PairCases_on `h` >> drule add_frame_gas_contexts >>
     disch_then (qspec_then `g` mp_tac) >> simp[]) >>
  qspecl_then [`tops`, `am`, `tx`, `prog`, `cp'`, `es`]
    mp_tac opt_entry_state_identity >>
  simp[] >>
  simp[opt_entry_state_def, entry_venom_state_add_frame_gas,
       venomStateTheory.venom_state_component_equality] >>
  metis_tac[opt_entry_state_identity, opt_entry_state_def,
            venomStateTheory.venom_state_component_equality]
QED

(* CREATE and CREATE2 are absent from the lowered unit, so the size
   invariant holds for every entry state. *)
Theorem deploy_entry_create_size_ok:
  deploy_phases policy tops (deploy_bc, runtime_bc)
    (rpolicy, dunit, dout, prog, cplan) /\
  deploy_source_ok tops am tx /\
  ~deploy_dalloca_form_occurs expr_create_root tops ==>
  mem_inv (\ctx fn inst s. inst_create_size_ok inst s)
    dout.po_unit.cu_context vs
Proof
  rpt strip_tac >>
  `lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit /\
   o1PipelineCorrect$o1_pipeline rpolicy dunit = SOME dout` by
    fs[deploy_phases_def] >>
  match_mp_tac mem_inv_create_size_ok_no_create >>
  conj_tac
  >- (qpat_x_assum `o1PipelineCorrect$o1_pipeline _ _ = _` mp_tac >>
      simp[o1PipelineCorrectTheory.o1_pipeline_def] >>
      disch_then (assume_tac o MATCH_MP run_venom_pipeline_success_unit_wf) >>
      fs[venomCompilerWfTheory.unit_wf_def]) >>
  qspecl_then [`tops`, `am`, `tx`, `rpolicy`, `runtime_bc`, `dunit`] mp_tac
    lower_vyper_deploy_unit_no_create >>
  impl_tac >- simp[] >> disch_tac >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- (qspecl_then [`rpolicy`, `dunit`, `dout`, `CREATE`] mp_tac
        o1_pipeline_opcode_absence >>
      impl_tac >- (fs[] >> metis_tac[]) >> disch_then drule_all >> simp[]) >>
  qspecl_then [`rpolicy`, `dunit`, `dout`, `CREATE2`] mp_tac
    o1_pipeline_opcode_absence >>
  impl_tac >- (fs[] >> metis_tac[]) >> disch_then drule_all >> simp[]
QED

Theorem call_static_abort_gas_source_exempt:
  !H tops ret tx src u.
    tx.is_static /\
    FST src <> INR (Error (RuntimeError "msg.gas: no gas reading")) /\
    external_call_result_rel H tops ret tx src (Abort ExHalt_abort u) ==>
    gas_source_exempt tops tx src
Proof
  rpt gen_tac >> PairCases_on `src` >>
  Cases_on `src0` >> simp[external_call_result_rel_def] >>
  rename1 `INR ex` >> Cases_on `ex` >>
  simp[external_call_result_rel_def, gas_source_exempt_def] >>
  rename1 `Error e` >> Cases_on `e` >>
  simp[external_call_result_rel_def, gas_source_exempt_def]
QED

Theorem call_gas_static_no_abort:
  !tops ret am tx unit vs marks.
    tx.is_static /\ o1_source_unit_ok unit /\
    source_unit_execution_correct_at marks tops ret am tx unit vs /\
    call_storage_ok am tx vs.vs_outcomes
      (gas_explicit marks vs.vs_gas_readings) /\
    ~gas_source_exempt tops tx
      (call_external (SOME vs.vs_outcomes)
        (gas_explicit marks vs.vs_gas_readings) am tx) /\
    FST (call_external (SOME vs.vs_outcomes)
      (gas_explicit marks vs.vs_gas_readings) am tx) <>
      INR (Error (RuntimeError "msg.gas: no gas reading")) ==>
    ~(!fuel. terminates (run_context fuel unit.cu_context vs) ==>
       ?u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u)
Proof
  rpt strip_tac >>
  qpat_x_assum `source_unit_execution_correct_at _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [source_unit_execution_correct_at_def,
                                      source_unit_execution_correct_with_def])
  >- (qpat_x_assum `!tail. ~_` (qspec_then `[]` mp_tac) >> simp[]) >>
  qpat_x_assum `!tail. call_external_trace _ _ _ _ = _`
    (qspec_then `[]` assume_tac) >> fs[] >>
  drule vyperInterpreterTheory.call_external_trace_result >> strip_tac >>
  drule_all e2eCorrectnessTheory.selected_run >> strip_tac >>
  `terminates (run_context fuel unit.cu_context vs)` by
    (Cases_on `run_context fuel unit.cu_context vs` >>
     gvs[terminates_def, fragExecTheory.exit_result_def]) >>
  qpat_x_assum `!n. terminates _ ==> _` drule >> strip_tac >>
  `external_call_result_rel (storage_trace_horizon obs) tops ret tx
     (res, am', rqs) (Abort ExHalt_abort u)` by
    gvs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qspecl_then [`storage_trace_horizon obs`, `tops`, `ret`, `tx`,
               `(res, am', rqs)`, `u`] mp_tac
    call_static_abort_gas_source_exempt >> gvs[]
QED

(* ===== The call cases ===== *)

(* With no creation forms, lowering and O1 both preserve opcode absence. *)
Theorem o1_runtime_unit_create_size_ok:
  !tops rpolicy unit out vs am tx.
    source_typing_ok tops am tx /\
    ~EXISTS (top_body_has expr_create_root) tops /\
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out
    ==>
    mem_inv (\ctx fn inst s. inst_create_size_ok inst s) out.po_unit.cu_context vs
Proof
  rpt strip_tac >>
  `?art. check_contract F am.layouts tx.target [(NONE,tops)] = SOME art` by
    fs[source_typing_ok_def] >>
  `!vis mut nr rr name args dflts ret body.
    MEM (FunctionDecl vis mut nr rr name args dflts ret body) tops ==>
      ~supported_stmts_expr_exists expr_create_root body /\
      ~EXISTS (supported_expr_exists expr_create_root) dflts` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `~EXISTS (top_body_has expr_create_root) tops` mp_tac >>
     simp[EXISTS_MEM, EVERY_MEM] >>
     disch_then (qspec_then `FunctionDecl vis mut nr rr name args dflts ret body` mp_tac) >>
     simp[top_body_has_def, EVERY_MEM, combinTheory.o_DEF]) >>
  `runtime_bodies_avoid_create tops` by
    (drule_all (INST_TYPE [alpha |-> ``:160 word``]
       check_contract_runtime_bodies_avoid_create) >> simp[]) >>
  match_mp_tac mem_inv_create_size_ok_no_create >>
  conj_tac
  >- (qpat_x_assum `o1PipelineCorrect$o1_pipeline _ _ = _` mp_tac >>
      simp[o1PipelineCorrectTheory.o1_pipeline_def] >>
      disch_then (assume_tac o MATCH_MP run_venom_pipeline_success_unit_wf) >>
      fs[venomCompilerWfTheory.unit_wf_def]) >>
  qspecl_then [`tops`, `rpolicy`, `unit`] mp_tac
    lower_vyper_runtime_unit_no_create >>
  impl_tac >- fs[] >> disch_tac >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- (qspecl_then [`rpolicy`, `unit`, `out`, `CREATE`] mp_tac
        o1_pipeline_opcode_absence >>
      impl_tac >- (fs[] >> metis_tac[]) >> disch_then drule_all >> simp[]) >>
  qspecl_then [`rpolicy`, `unit`, `out`, `CREATE2`] mp_tac
    o1_pipeline_opcode_absence >>
  impl_tac >- (fs[] >> metis_tac[]) >> disch_then drule_all >> simp[]
QED

(* A uniform bound on every terminating run of the runtime unit, before
   choosing the entry state or decoding the calldata. *)
Theorem call_gas_uniform_fuel:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  supported_program tops ==>
  ?fuel. !n s. terminates (run_context n unit.cu_context s) ==>
               terminates (run_context fuel unit.cu_context s)
Proof
  strip_tac >>
  drule lower_vyper_runtime_unit_context_entry >> strip_tac >>
  qspecl_then [`tops`, `rpolicy`, `unit`] mp_tac
    lower_vyper_runtime_unit_fns_stable >>
  impl_tac >- simp[] >> strip_tac >>
  drule_all run_context_terminates_uniform >> simp[]
QED

Triviality initial_venom_state_rel_dispatch:
  initial_venom_state_rel tops am
    (tx with <| function_name := f; args := vals |>) vs <=>
  initial_venom_state_rel tops am tx vs
Proof
  simp[initial_venom_state_rel_def, venom_env_rel_def,
       loweringStateRelDefsTheory.call_ctx_rel_def,
       loweringStateRelDefsTheory.tx_env_ok_def, value_transfer_ok_def,
       accounts_after_transfer_def]
QED

(* Dispatch rejection provides the raw facts directly. On a selected call
   they come from the execution certificate at its own gas marks. *)
Theorem call_gas_raw_variant_facts:
  !tops rpolicy unit am tx vs vi fuel fmp.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    supported_program tops /\ source_typing_ok tops am tx /\
    source_deployment_rel tops am tx /\
    initial_venom_state_rel tops am tx vs /\
    outcomes_accounts_typed (SOME vs.vs_outcomes) /\
    vs.vs_fmp = vs.vs_initial_fmp /\
    w2n vs.vs_initial_fmp <= w2n fmp /\
    (!f vals. calldata_dispatch tops tx.calldata = SOME (f, vals) ==>
       LENGTH vs.vs_outcomes < 2 ** 64 /\ LENGTH tx.calldata < 2 ** 64) /\
    o1_source_unit_ok unit /\
    (ctx_has_dalloca unit.cu_context ==>
      unit_alloca_budget unit.cu_context +
        32 * ctx_dload_count unit.cu_context <= w2n fmp /\ w2n fmp < 2 ** 254) /\
    code_layout_valid vs /\ raw_variant fmp vi vs /\
    (!n s. terminates (run_context n unit.cu_context s) ==>
           terminates (run_context fuel unit.cu_context s)) /\
    (!f vals. calldata_dispatch tops tx.calldata = SOME (f, vals) ==>
       (!obs. call_storage_ok am
          (tx with <| function_name := f; args := vals |>) vs.vs_outcomes obs) /\
       (!obs. ~gas_source_exempt tops
          (tx with <| function_name := f; args := vals |>)
          (call_external (SOME vs.vs_outcomes) obs am
             (tx with <| function_name := f; args := vals |>)))) ==>
    raw_unit_memory_ok unit.cu_context vi /\
    ptr_discipline 0 unit.cu_context vi /\
    mem_inv dload_offset_ok unit.cu_context vi /\
    mem_inv dload_headroom_ok unit.cu_context vi /\
    mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                              s.vs_code = vi.vs_code /\
                              s.vs_data_section = vi.vs_data_section)
      unit.cu_context vi /\
    terminates (run_context fuel unit.cu_context vi) /\
    (tx.is_static ==>
     ~(!n. terminates (run_context n unit.cu_context vi) ==>
          ?u. run_context n unit.cu_context vi = Abort ExHalt_abort u))
Proof
  rpt gen_tac >> strip_tac >>
  `vs.vs_call_ctx.cc_calldata = tx.calldata` by
    fs[initial_venom_state_rel_def, venom_env_rel_def,
       loweringStateRelDefsTheory.call_ctx_rel_def] >>
  Cases_on `calldata_dispatch tops tx.calldata`
  >- (qspecl_then [`tops`, `rpolicy`, `unit`, `am`, `tx`, `vs`, `vi`, `fmp`]
        mp_tac raw_variant_revert_facts_fmp >>
      simp[] >> strip_tac >>
      rename1 `run_context n unit.cu_context vi = Abort Revert_abort _` >>
      `terminates (run_context n unit.cu_context vi)` by
        simp[terminates_def] >>
      simp[] >> conj_tac >- metis_tac[] >>
      strip_tac >> qexists_tac `n` >> simp[]) >>
  rename1 `_ = SOME fv` >> PairCases_on `fv` >>
  drule source_typing_ok_external_names_distinct >> strip_tac >>
  drule_all_then strip_assume_tac calldata_dispatch_has_source_entry >>
  `LENGTH vs.vs_outcomes < 2 ** 64 /\ LENGTH tx.calldata < 2 ** 64` by
    metis_tac[] >>
  qpat_x_assum `!f vals. SOME (fv0, fv1) = SOME (f, vals) ==>
     (!obs. call_storage_ok _ _ _ _) /\ _`
    (qspecl_then [`fv0`, `fv1`] mp_tac) >> simp[] >> strip_tac >>
  qabbrev_tac `td = tx with <| function_name := fv0; args := fv1 |>` >>
  `initial_venom_state_rel tops am tx vi` by
    metis_tac[raw_variant_initial_venom_state_rel] >>
  `vi.vs_outcomes = vs.vs_outcomes /\ vi.vs_call_ctx = vs.vs_call_ctx` by
    metis_tac[raw_variant_outcomes, raw_variant_call_ctx] >>
  `code_layout_valid vi /\ vi.vs_fmp = fmp /\ vi.vs_initial_fmp = fmp` by
    (fs[raw_variant_def, gas_variant_def, code_layout_valid_def,
        venomStateTheory.venom_state_component_equality] >> metis_tac[]) >>
  `dispatched_vyper_call tops td vi.vs_call_ctx.cc_calldata ret` by
    (simp[Abbr`td`, dispatched_vyper_call_def] >> metis_tac[]) >>
  `source_typing_ok tops am td` by
    simp[Abbr`td`, call_premises_dispatch_invariant] >>
  `source_deployment_rel tops am td /\ td.is_static = tx.is_static` by
    fs[Abbr`td`, source_deployment_rel_def, layouts_agree_def] >>
  `initial_venom_state_rel tops am td vi` by
    simp[Abbr`td`, initial_venom_state_rel_dispatch] >>
  `outcomes_accounts_typed (SOME vi.vs_outcomes)` by fs[] >>
  `ctx_has_dalloca unit.cu_context ==>
    unit_alloca_budget unit.cu_context <= w2n vi.vs_initial_fmp /\
    w2n vi.vs_initial_fmp < 2 ** 254` by
    (strip_tac >> fs[] >> decide_tac) >>
  `ctx_has_dalloca unit.cu_context ==>
    !fn inst s. raw_reachable vi unit.cu_context fn inst s ==>
      dalloca_fmp_headroom inst s` by
    (strip_tac >>
     qspecl_then [`tops`, `rpolicy`, `unit`, `am`, `tx`, `vs`, `fmp`, `vi`]
       mp_tac callDynamicMemoryTheory.call_raw_variant_headroom >> gvs[]) >>
  drule_all lower_vyper_runtime_unit_correct_dispatched_readings_available >>
  disch_then (qx_choose_then `marks` strip_assume_tac) >>
  qabbrev_tac `obs = gas_explicit marks vi.vs_gas_readings` >>
  `call_storage_ok am td vi.vs_outcomes obs /\
   ~gas_source_exempt tops td (call_external (SOME vi.vs_outcomes) obs am td)` by
    metis_tac[] >>
  `FST (call_external (SOME vi.vs_outcomes) obs am td) <>
     INR (Error (RuntimeError "msg.gas: no gas reading"))` by
    (qpat_x_assum `(?tail. _) ==> _` mp_tac >>
     impl_tac >- (qexists_tac `[]` >> fs[Abbr`obs`]) >>
     disch_then (qspec_then `[]` mp_tac) >> simp[Abbr`obs`]) >>
  `~source_exempt tops (call_external (SOME vi.vs_outcomes) obs am td)` by
    fs[gas_source_exempt_def] >>
  `?n. terminates (run_context n unit.cu_context vi)` by
    (qpat_assum `source_unit_execution_correct_at _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [source_unit_execution_correct_at_def,
                                         source_unit_execution_correct_with_def])
     >- (qpat_x_assum `!tail. ~_` (qspec_then `[]` mp_tac) >>
         fs[Abbr`obs`])
     >- (qpat_x_assum `!tail. call_external_trace _ _ _ _ = _`
           (qspec_then `[]` assume_tac) >> fs[] >>
         drule vyperInterpreterTheory.call_external_trace_result >>
         strip_tac >> gvs[Abbr`obs`]) >>
     drule_all e2eCorrectnessTheory.selected_run >> strip_tac >>
     rename1 `run_context n unit.cu_context vi = _` >>
     qexists_tac `n` >>
     Cases_on `run_context n unit.cu_context vi` >>
     gvs[terminates_def, fragExecTheory.exit_result_def]) >>
  `terminates (run_context fuel unit.cu_context vi)` by metis_tac[] >>
  qunabbrev_tac `obs` >>
  qspecl_then [`marks`, `tops`, `ret`, `am`, `td`, `unit`, `vi`, `rpolicy`]
    mp_tac source_unit_exit_safe_runs >>
  impl_tac >- simp[] >> strip_tac >>
  `w2n vi.vs_initial_fmp <= w2n vi.vs_fmp` by simp[] >>
  `ctx_has_dalloca unit.cu_context ==>
    32 * ctx_dload_count unit.cu_context + unit_alloca_budget unit.cu_context <= w2n fmp` by
    (disch_tac >>
     qpat_assum `ctx_has_dalloca unit.cu_context ==> _ <= w2n fmp /\ w2n fmp < 2 ** 254`
       (ACCEPT_TAC o ONCE_REWRITE_RULE [arithmeticTheory.ADD_COMM] o
        CONJUNCT1 o UNDISCH)) >>
  `raw_unit_memory_ok unit.cu_context vi /\ ptr_discipline 0 unit.cu_context vi` by
    (mp_tac (Q.INST [`rp` |-> `rpolicy`, `vs` |-> `vi`, `tx` |-> `td`,
          `fn` |-> `func`,
          `D` |-> `cx_dead (H : (bool # bytes32 # type_value) list # num list)
            (initial_evaluation_context am.sources am.layouts td NONE)`]
        e2eCorrectnessTheory.selected_raw_memory) >>
     impl_tac >- simp[] >>
     simp[]) >>
  `mem_inv dload_offset_ok unit.cu_context vi` by
    (irule lower_vyper_runtime_unit_dload_offset_ok >> metis_tac[]) >>
  `mem_inv dload_headroom_ok unit.cu_context vi` by
    (irule lower_vyper_runtime_unit_dload_headroom_ok >> metis_tac[]) >>
  `mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                           s.vs_code = vi.vs_code /\
                           s.vs_data_section = vi.vs_data_section)
     unit.cu_context vi` by
    (irule lower_vyper_runtime_unit_dload_in_section >> metis_tac[]) >>
  simp[] >> strip_tac >>
  qspecl_then [`tops`, `ret`, `am`, `td`, `unit`, `vi`, `marks`] mp_tac
    call_gas_static_no_abort >>
  simp[]
QED

(* Combine the gas-selected optimizer variant with the CREATE exit fact
   from the matching source evaluation. *)
Triviality entry_create_size_ok_from_raw:
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
  dead_wf D /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ fmp_variant_room (SOME fmp) out.po_unit.cu_context vs /\
  (!vi. raw_variant fmp vi vs ==>
    o1_pre_walk_inv D unit.cu_context vi /\
    mem_inv (\ctx fn i s. inst_dload_in_section i s /\
      s.vs_code = vi.vs_code /\ s.vs_data_section = vi.vs_data_section)
      unit.cu_context vi /\
    !fn inst s. raw_reachable vi unit.cu_context fn inst s ==>
      inst_create_size_ok inst s) ==>
  mem_inv (\ctx fn inst s. inst_create_size_ok inst s) out.po_unit.cu_context vs
Proof
  strip_tac >>
  drule_all run_venom_pipeline_output_shape >> strip_tac >>
  REWRITE_TAC[mem_inv_raw_reachable] >> BETA_TAC >> conj_tac
  >- (gvs[unit_shape_ok_def, entry_fn_first_def, fn_shape_ok_def,
           lookup_function_def, listTheory.FIND_thm]) >>
  rpt gen_tac >> disch_tac >> REWRITE_TAC[inst_create_size_ok_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `!vi. raw_variant fmp vi vs ==>
    o1_pre_walk_inv D unit.cu_context vi /\
    mem_inv (\ctx fn i s. inst_dload_in_section i s /\
      s.vs_code = vi.vs_code /\ s.vs_data_section = vi.vs_data_section)
      unit.cu_context vi` by
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!vi. raw_variant fmp vi vs ==> _ /\ _ /\ _` drule >> simp[]) >>
  drule_all o1_pipeline_reached_create_size >>
  disch_then (qx_choosel_then [`vi`, `rf`, `ri`, `rs`, `a`, `p`, `z`, `sl`] strip_assume_tac) >>
  `inst_create_size_ok ri rs` by metis_tac[] >>
  fs[inst_create_size_ok_def] >> metis_tac[]
QED

Theorem call_entry_reachable_create_size_ok_mods:
  !mods exps am tx rpolicy unit out vs D fmp.
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    o1_source_unit_ok unit /\ unit_entry_no_params unit /\
    unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
    dead_wf D /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\ fmp_variant_room (SOME fmp) out.po_unit.cu_context vs /\
    (!vi. raw_variant fmp vi vs ==>
      o1_pre_walk_inv D unit.cu_context vi /\
      mem_inv (\ctx fn i s. inst_dload_in_section i s /\
        s.vs_code = vi.vs_code /\ s.vs_data_section = vi.vs_data_section)
        unit.cu_context vi /\
      ((!fn inst s. raw_reachable vi unit.cu_context fn inst s ==>
          inst_create_size_ok inst s) \/
       ?f vals obs fuel.
         calldata_dispatch_mods mods exps tx.calldata = SOME (f, vals) /\
         ~gas_source_exempt_mods mods
           (tx with <|function_name := f; args := vals|>)
           (call_external (SOME vi.vs_outcomes) obs am
             (tx with <|function_name := f; args := vals|>)) /\
         exit_result (run_context fuel unit.cu_context vi) /\
         create_size_exit_ok unit.cu_context
           (FST (call_external (SOME vi.vs_outcomes) obs am
              (tx with <|function_name := f; args := vals|>)))
           (run_context fuel unit.cu_context vi) /\
         (vi.vs_call_ctx.cc_static ==>
          ~(!n. terminates (run_context n unit.cu_context vi) ==>
               ?u. run_context n unit.cu_context vi = Abort ExHalt_abort u)))) ==>
    mem_inv (\ctx fn inst s. inst_create_size_ok inst s)
      out.po_unit.cu_context vs
Proof
  rpt gen_tac >> strip_tac >>
  match_mp_tac (Q.INST [`D` |-> `D`, `fmp` |-> `fmp`,
    `rpolicy` |-> `rpolicy`, `unit` |-> `unit`] entry_create_size_ok_from_raw) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  gen_tac >> disch_tac >>
  qpat_assum `!vi. raw_variant fmp vi vs ==> _`
    (drule_then (CONJUNCTS_THEN2 assume_tac
      (CONJUNCTS_THEN2 assume_tac STRIP_ASSUME_TAC))) >>
  asm_rewrite_tac[] >>
  drule create_size_raw_unit_wf >> strip_tac >>
  fs[gas_source_exempt_mods_def] >>
  metis_tac[selected_raw_create_size_ok]
QED

Theorem call_entry_create_size_inputs[local]:
  !own fin tops rpolicy unit out prog prog' cplan am tx es vs.
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    (own <=> fin = asm_opt_finalizer) /\
    supported_program tops /\ source_typing_ok tops am tx /\
    EXISTS (top_body_has expr_create_root) tops /\
    (?es0 g. call_state_rel tops (assemble prog') am tx es0 /\
             es = add_frame_gas g es0) /\
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cplan /\
    vs = (if own then opt_entry_state_own prog prog' cplan es
          else opt_entry_state prog prog' cplan es) /\
    (!f vals. calldata_dispatch tops tx.calldata = SOME (f,vals) ==>
      (!obs. call_storage_ok am (tx with <|function_name := f; args := vals|>)
        (MAP SND (call_trace es)) obs) /\
      (!obs. ~gas_source_exempt tops (tx with <|function_name := f; args := vals|>)
        (call_external (SOME (MAP SND (call_trace es))) obs am
          (tx with <|function_name := f; args := vals|>))) /\
      LENGTH (call_trace es) < 2 ** 64) ==>
    ?D fmp.
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    o1_source_unit_ok unit /\ unit_entry_no_params unit /\
    unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
    dead_wf D /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\ fmp_variant_room (SOME fmp) out.po_unit.cu_context vs /\
    (!vi. raw_variant fmp vi vs ==>
      o1_pre_walk_inv D unit.cu_context vi /\
      mem_inv (\ctx fn i s. inst_dload_in_section i s /\
        s.vs_code = vi.vs_code /\ s.vs_data_section = vi.vs_data_section)
        unit.cu_context vi /\
      ((!fn inst s. raw_reachable vi unit.cu_context fn inst s ==>
          inst_create_size_ok inst s) \/
       ?f vals obs fuel.
         calldata_dispatch_mods [(NONE,tops)] [] tx.calldata = SOME (f, vals) /\
         ~gas_source_exempt_mods [(NONE,tops)]
           (tx with <|function_name := f; args := vals|>)
           (call_external (SOME vi.vs_outcomes) obs am
             (tx with <|function_name := f; args := vals|>)) /\
         exit_result (run_context fuel unit.cu_context vi) /\
         create_size_exit_ok unit.cu_context
           (FST (call_external (SOME vi.vs_outcomes) obs am
              (tx with <|function_name := f; args := vals|>)))
           (run_context fuel unit.cu_context vi) /\
         (vi.vs_call_ctx.cc_static ==>
          ~(!n. terminates (run_context n unit.cu_context vi) ==>
               ?u. run_context n unit.cu_context vi = Abort ExHalt_abort u))))
Proof
  rpt gen_tac >> strip_tac >>
  `vs = opt_entry_state_own prog prog' cplan es` by
    (Cases_on `own` >- simp[] >>
     `fin = K SOME` by fs[accepted_finalizers_def] >>
     `prog' = prog` by fs[] >>
     simp[opt_entry_state_own_identity] >>
     metis_tac[opt_entry_state_identity_add_frame_gas]) >>
  qpat_x_assum `vs = if _ then _ else _` kall_tac >>
  `?art. check_contract F am.layouts tx.target [(NONE,tops)] = SOME art` by
    fs[source_typing_ok_def] >>
  drule_all lower_vyper_runtime_unit_checked_source_shape >> strip_tac >>
  drule lower_vyper_runtime_unit_defs_reach_uses >> strip_tac >>
  drule_all run_venom_pipeline_output_shape >> strip_tac >>
  `source_deployment_rel tops am tx` by
    fs[call_state_rel_def, frame_fresh_def, frame_tx_rel_def, world_rel_def] >>
  `o1_initial_state_ok vs /\ vs.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
   vs.vs_fmp = vs.vs_initial_fmp /\ vs.vs_outcomes = MAP SND (call_trace es)` by
    simp[opt_entry_state_own_def, o1_initial_state_ok_def, entry_venom_state_def,
         venomStateTheory.init_venom_state_def] >>
  `initial_venom_state_rel tops am tx vs /\ code_layout_valid vs` by
    suspend "entry" >>
  `outcomes_accounts_typed (SOME vs.vs_outcomes) /\
   (!f vals. calldata_dispatch tops tx.calldata = SOME (f,vals) ==>
     LENGTH vs.vs_outcomes < 2 ** 64 /\ LENGTH tx.calldata < 2 ** 64) /\
   (!f vals. calldata_dispatch tops tx.calldata = SOME (f,vals) ==>
      (!obs. call_storage_ok am (tx with <|function_name := f; args := vals|>)
        vs.vs_outcomes obs) /\
      (!obs. ~gas_source_exempt tops (tx with <|function_name := f; args := vals|>)
        (call_external (SOME vs.vs_outcomes) obs am
          (tx with <|function_name := f; args := vals|>))))` by
    suspend "streams" >>
  drule_all call_gas_uniform_fuel >>
  disch_then (qx_choose_then `fuel` assume_tac) >>
  mp_tac (Q.INST [`tops` |-> `tops`, `rpolicy` |-> `rpolicy`,
    `unit` |-> `unit`, `out` |-> `out`, `cplan` |-> `cplan`, `prog` |-> `prog`,
    `prog'` |-> `prog'`, `es` |-> `es`] raw_fmp_choice_own_room) >>
  impl_tac >- asm_rewrite_tac[] >>
  qpat_assum `vs = opt_entry_state_own _ _ _ _`
    (fn eq => disch_then (qx_choose_then `fmp`
      (strip_assume_tac o REWRITE_RULE [GSYM eq]))) >>
  `w2n vs.vs_initial_fmp <= w2n fmp` by fs[fmp_variant_room_def] >>
  qabbrev_tac `D = <| d_stor := K (K UNIV); d_trans := K (K UNIV);
                      d_imm := K UNIV; d_ret := K UNIV |>` >>
  `dead_wf D` by simp[Abbr `D`, dead_wf_def] >>
  `!vi. raw_variant fmp vi vs ==>
    o1_pre_walk_inv D unit.cu_context vi /\
    mem_inv (\ctx fn i s. inst_dload_in_section i s /\
      s.vs_code = vi.vs_code /\ s.vs_data_section = vi.vs_data_section) unit.cu_context vi /\
      ((!fn inst s. raw_reachable vi unit.cu_context fn inst s ==>
          inst_create_size_ok inst s) \/
       ?f vals obs fuel.
         calldata_dispatch tops tx.calldata = SOME (f, vals) /\
         ~gas_source_exempt tops
           (tx with <|function_name := f; args := vals|>)
           (call_external (SOME vi.vs_outcomes) obs am
             (tx with <|function_name := f; args := vals|>)) /\
         exit_result (run_context fuel unit.cu_context vi) /\
         create_size_exit_ok unit.cu_context
           (FST (call_external (SOME vi.vs_outcomes) obs am
              (tx with <|function_name := f; args := vals|>)))
           (run_context fuel unit.cu_context vi) /\
         (vi.vs_call_ctx.cc_static ==>
          ~(!n. terminates (run_context n unit.cu_context vi) ==>
               ?u. run_context n unit.cu_context vi = Abort ExHalt_abort u)))` by
    suspend "variants" >>
  qexistsl_tac [`D`,`fmp`] >>
  pure_rewrite_tac[calldata_dispatch_mods_singleton, gas_source_exempt_mods_singleton] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume call_entry_create_size_inputs[entry]:
  `initial_venom_state_rel tops am tx (opt_entry_state_own prog prog' cplan es0)` by
    metis_tac[opt_entry_initial_venom_state_rel_own, opt_entry_own_txp_identity] >>
  `code_layout_valid (opt_entry_state_own prog prog' cplan es0)` by
    metis_tac[opt_entry_code_layout_valid_own] >>
  qpat_x_assum `es = add_frame_gas _ _` SUBST_ALL_TAC >>
  fs[opt_entry_state_own_def, entry_venom_state_add_frame_gas,
     code_layout_valid_def, initial_venom_state_rel_def, venom_env_rel_def] >>
  fs[] >> metis_tac[LENGTH_APPEND]
QED

Resume call_entry_create_size_inputs[streams]:
  conj_tac
  >- (`wf_state es /\ balance_bounded (2 ** 256 - 1) es /\ returndata_bounded es` by
       (qpat_x_assum `es = add_frame_gas _ _` SUBST_ALL_TAC >>
        fs[call_state_rel_def, evm_state_ok_def, add_frame_gas_wf_state, add_frame_gas_bounded]) >>
      drule_all call_trace_outcomes_bounded >>
      simp[outcomes_accounts_typed_def, EVERY_MEM]) >>
  conj_tac >- metis_tac[callDynamicMemoryTheory.call_state_rel_calldata_bound, LENGTH_MAP] >>
  metis_tac[]
QED

Resume call_entry_create_size_inputs[variants]:
  gen_tac >> strip_tac >>
  `ctx_has_dalloca unit.cu_context ==>
   unit_alloca_budget unit.cu_context + 32 * ctx_dload_count unit.cu_context <= w2n fmp /\
   w2n fmp < 2 ** 254` by metis_tac[] >>
  drule_all call_gas_raw_variant_facts >> strip_tac >>
  conj_tac
  >- (`mem_inv raw_mem_ok unit.cu_context vi` by
        (simp[raw_unit_memory_ok_mem_inv] >> rpt strip_tac >>
         fs[raw_unit_memory_ok_def] >> metis_tac[raw_reachable_least]) >>
      `EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
       fixed_region_reserved 0 unit.cu_context` by
        (drule lower_vyper_runtime_unit_raw_defaults >> simp[fixed_region_reserved_def]) >>
      `reserved_intervals_wf unit.cu_context.ctx_global_reserved` by
        (drule lower_vyper_runtime_unit_global_reserved >>
         simp[staticLayoutDefsTheory.reserved_intervals_wf_def]) >>
      `fmp_free_ctx unit.cu_context` by (irule source_fmp_free >> simp[]) >>
      irule o1_source_pre_walk_inv >>
      simp[o1_src_inv_def, Abbr `D`, taint_within_def] >> qexists_tac `0` >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `vs.vs_call_ctx.cc_calldata = tx.calldata` by
    fs[initial_venom_state_rel_def, venom_env_rel_def,
       loweringStateRelDefsTheory.call_ctx_rel_def] >>
  Cases_on `calldata_dispatch tops tx.calldata`
  >- (`calldata_dispatch tops vs.vs_call_ctx.cc_calldata = NONE` by
        metis_tac[] >>
      `ctx_has_dalloca unit.cu_context ==> w2n fmp < 2 ** 254 /\
       unit_alloca_budget unit.cu_context + 32 * ctx_dload_count unit.cu_context <= w2n fmp` by
        metis_tac[] >>
      disj1_tac >> rpt strip_tac >> irule reject_raw_create_size >> metis_tac[]) >>
  suspend "selected"
QED

Resume call_entry_create_size_inputs[selected]:
  rename1 `_ = SOME fv` >> PairCases_on `fv` >>
  drule source_typing_ok_external_names_distinct >> strip_tac >>
  drule_all_then strip_assume_tac calldata_dispatch_has_source_entry >>
  qabbrev_tac `td = tx with <|function_name := fv0; args := fv1|>` >>
  `vi.vs_outcomes = vs.vs_outcomes /\ vi.vs_call_ctx = vs.vs_call_ctx` by
    metis_tac[raw_variant_outcomes, raw_variant_call_ctx] >>
  `vi.vs_fmp = fmp /\ vi.vs_initial_fmp = fmp` by
    (qpat_assum `raw_variant fmp vi vs` mp_tac >>
     pure_rewrite_tac[raw_variant_def, gas_variant_def, venomStateTheory.venom_state_component_equality] >>
     simp[] >> metis_tac[]) >>
  `dispatched_vyper_call tops td vi.vs_call_ctx.cc_calldata ret` by
    (simp[Abbr `td`, dispatched_vyper_call_def] >> metis_tac[]) >>
  `source_typing_ok tops am td` by simp[Abbr `td`, call_premises_dispatch_invariant] >>
  `source_deployment_rel tops am td` by
    fs[Abbr `td`, source_deployment_rel_def, layouts_agree_def] >>
  `initial_venom_state_rel tops am td vi` by
    (simp[Abbr `td`, initial_venom_state_rel_dispatch] >>
     metis_tac[raw_variant_initial_venom_state_rel]) >>
  `ctx_has_dalloca unit.cu_context ==>
    unit_alloca_budget unit.cu_context <= w2n vi.vs_initial_fmp /\
    w2n vi.vs_initial_fmp < 2 ** 254` by (strip_tac >> fs[] >> decide_tac) >>
  `LENGTH vi.vs_outcomes < 2 ** 64 /\ LENGTH vi.vs_call_ctx.cc_calldata < 2 ** 64` by
    (qpat_assum `!f vals. SOME _ = SOME (f,vals) ==> LENGTH _ < _ /\ _`
       (qspecl_then [`fv0`, `fv1`] mp_tac) >>
     simp[] >> (gvs[])) >>
  `outcomes_accounts_typed (SOME vi.vs_outcomes)` by metis_tac[] >>
  `ctx_has_dalloca unit.cu_context ==>
    !fn inst s. raw_reachable vi unit.cu_context fn inst s ==>
      dalloca_fmp_headroom inst s` by
    (rpt strip_tac >> irule callDynamicMemoryTheory.call_raw_variant_headroom >>
     qpat_assum `raw_variant fmp vi vs` (irule_at Any) >>
     qpat_assum `lower_vyper_runtime_unit _ _ = SOME unit` (irule_at Any) >>
     metis_tac[]) >>
  drule_all lower_vyper_runtime_unit_correct_dispatched_readings_available >> strip_tac >>
  qabbrev_tac `obs = gas_explicit marks vi.vs_gas_readings` >>
  `call_storage_ok am td vi.vs_outcomes obs /\
   ~gas_source_exempt tops td (call_external (SOME vi.vs_outcomes) obs am td)` by
    (qunabbrev_tac `td` >> metis_tac[]) >>
  `~source_exempt tops (call_external (SOME vi.vs_outcomes) obs am td) /\
   FST (call_external (SOME vi.vs_outcomes) obs am td) <>
      INR (Error (RuntimeError "create initcode too large"))` by fs[gas_source_exempt_def] >>
  `!fn bb. lookup_function "__entry" unit.cu_context.ctx_functions = SOME fn /\
           lookup_block "__entry" fn.fn_blocks = SOME bb ==>
           phi_prefix_length bb.bb_instructions = 0` by
    metis_tac[acceptedContextPhiTheory.lower_vyper_runtime_unit_block_phi] >>
  qunabbrev_tac `obs` >> drule_all source_unit_create_size_run >>
  disch_then (qx_choose_then `selected_fuel` strip_assume_tac) >>
  `vi.vs_call_ctx.cc_static = tx.is_static` by
    fs[Abbr `td`, initial_venom_state_rel_def, venom_env_rel_def,
       loweringStateRelDefsTheory.call_ctx_rel_def] >>
  disj2_tac >>
  qexistsl_tac [`fv0`,`fv1`,`gas_explicit marks vi.vs_gas_readings`,`selected_fuel`] >>
  simp[Abbr `td`] >> metis_tac[]
QED

Finalise call_entry_create_size_inputs[local]

Triviality oversized_create_from_variant:
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\ unit_defs_reach_uses unit /\
  dead_wf D /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ fmp_variant_room (SOME fmp) out.po_unit.cu_context vs /\
  (!vi. raw_variant fmp vi vs ==>
    o1_pre_walk_inv D unit.cu_context vi /\
    mem_inv (\ctx fn i s. inst_dload_in_section i s /\
      s.vs_code = vi.vs_code /\ s.vs_data_section = vi.vs_data_section)
      unit.cu_context vi) /\
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,supply) /\ pre.cu_context.ctx_entry = SOME entry /\
  stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  (!k. k < LENGTH o1_fn_passes ==>
    ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
  raw_reachable (vs with vs_gas_readings := gs) (stage 7) f j u /\
  MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u ==>
  ?vi g i s. raw_variant fmp vi vs /\ raw_reachable vi unit.cu_context g i s /\
    ~inst_create_size_ok i s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `v7 = vs with vs_gas_readings := gs` >>
  qabbrev_tac `vi = v7 with <|vs_fmp := fmp; vs_initial_fmp := fmp|>` >>
  qabbrev_tac `k = LENGTH vi.vs_requests + LENGTH vi.vs_outcomes` >>
  `raw_variant fmp vi vs` by
    simp[raw_variant_def, gas_variant_def, Abbr `vi`, Abbr `v7`,
         venom_state_component_equality] >>
  qpat_assum `!vi. raw_variant fmp vi vs ==> _`
    (drule_then strip_assume_tac) >>
  `unit_wf unit` by
    metis_tac[o1PipelineCorrectTheory.o1_pipeline_def, o1_driver_runs] >>
  `o1_ctx_shape unit.cu_context` by metis_tac[o1_source_unit_ok_ctx_shape] >>
  `o1_initial_state_ok v7 /\ v7.vs_fmp = v7.vs_initial_fmp /\
   fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) v7` by
    fs[Abbr `v7`, o1_initial_state_ok_def, fmp_variant_room_def] >>
  `code_layout_valid v7` by
    (qpat_assum `code_layout_valid vs` (mp_tac o REWRITE_RULE [code_layout_valid_def]) >>
     simp[Abbr `v7`, code_layout_valid_def]) >>
  `o1_inv D 0 (stage 0) vi` by
    (mp_tac (Q.INST [`vs_out` |-> `vs`, `rds` |-> `gs`, `D` |-> `D`,
      `fmp` |-> `fmp`, `t` |-> `supply`]
      o1_pipeline_pre_dft_source_facts_static_abort_fixed) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     fs[Abbr `vi`, Abbr `v7`]) >>
  `vi.vs_outcomes = vi.vs_outcomes ++ []` by simp[] >>
  drule_all (Q.INST [`short` |-> `vi.vs_outcomes`, `tail` |-> `[]`]
    create_size_pre_walk_clip) >>
  disch_then (CONJUNCTS_THEN2 (qx_choose_then `lo` strip_assume_tac) (K ALL_TAC)) >>
  `raw_safe_rq_upto D lo k unit.cu_context vi` by simp[Abbr `k`, ADD_COMM] >>
  `!rq rqs. record_request rq rqs = rqs ++ [rq]` by simp[record_request_def] >>
  `LENGTH u.vs_requests <= k` by
    (qpat_assum `raw_reachable v7 (stage 7) f j u`
       (mp_tac o MATCH_MP (SPEC_ALL raw_reachable_oracle_length)) >>
     simp[Abbr `k`, Abbr `vi`] >> decide_tac) >>
  `vi = (vi with vs_outcomes := TAKE (k - LENGTH vi.vs_requests) vi.vs_outcomes)` by
    simp[Abbr `k`, venom_state_component_equality] >>
  qspecl_then [`rpolicy`, `unit`, `pre`, `supply`, `entry`, `stage`,
    `D`, `v7`, `fmp`, `vi`, `vi`, `k`, `f`, `j`, `u`, `lo`] mp_tac
    oversized_create_walk >>
  impl_tac >-
    (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[Abbr `vi`]]) >>
  disch_then (qx_choosel_then [`g`, `i`, `s`] strip_assume_tac) >>
  qexistsl_tac [`vi`, `g`, `i`, `s`] >> simp[]
QED

Triviality source_opcode_absence_no_create_exempt:
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
    inst.inst_opcode <> CREATE /\ inst.inst_opcode <> CREATE2) /\
  MEM fn out.po_unit.cu_context.ctx_functions ==>
  ~create_halt_exempt M fn s
Proof
  strip_tac >> strip_tac >>
  drule create_halt_exempt_has_create >> strip_tac >>
  fs[MEM] >>
  metis_tac[o1_pipeline_opcode_absence]
QED

Theorem call_entry_reachable_create_size_ok:
  !own fin tops rpolicy unit out prog prog' cplan am tx es vs.
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    (own <=> fin = asm_opt_finalizer) /\
    supported_program tops /\ source_typing_ok tops am tx /\
    EXISTS (top_body_has expr_create_root) tops /\
    (?es0 g. call_state_rel tops (assemble prog') am tx es0 /\
             es = add_frame_gas g es0) /\
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cplan /\
    vs = (if own then opt_entry_state_own prog prog' cplan es
          else opt_entry_state prog prog' cplan es) /\
    (!f vals. calldata_dispatch tops tx.calldata = SOME (f,vals) ==>
      (!obs. call_storage_ok am (tx with <|function_name := f; args := vals|>)
        (MAP SND (call_trace es)) obs) /\
      (!obs. ~gas_source_exempt tops (tx with <|function_name := f; args := vals|>)
        (call_external (SOME (MAP SND (call_trace es))) obs am
          (tx with <|function_name := f; args := vals|>))) /\
      LENGTH (call_trace es) < 2 ** 64) ==>
    mem_inv (\ctx fn inst s. inst_create_size_ok inst s)
      out.po_unit.cu_context vs
Proof
  rpt gen_tac >>
  disch_then (strip_assume_tac o MATCH_MP call_entry_create_size_inputs) >>
  irule call_entry_reachable_create_size_ok_mods >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl_tac [`D`,`am`,`[]`,`fmp`,`[(NONE,tops)]`,`rpolicy`,`tx`,`unit`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem call_create_halt_exempt_size:
  !vs cplan out unit es tx am tops own prog' prog rpolicy fin.
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    (own <=> fin = asm_opt_finalizer) /\ supported_program tops /\
    source_typing_ok tops am tx /\
    (?es0 g.
       call_state_rel tops (assemble prog') am tx es0 /\
       es = add_frame_gas g es0) /\
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cplan /\
    vs =
    (if own then opt_entry_state_own prog prog' cplan es
     else opt_entry_state prog prog' cplan es) /\
    (!f vals.
       calldata_dispatch tops tx.calldata = SOME (f,vals) ==>
       (!obs.
          call_storage_ok am (tx with <|function_name := f; args := vals|>)
            (MAP SND (call_trace es)) obs) /\
       (!obs.
          ~gas_source_exempt tops
            (tx with <|function_name := f; args := vals|>)
            (call_external (SOME (MAP SND (call_trace es))) obs am
               (tx with <|function_name := f; args := vals|>))) /\
       LENGTH (call_trace es) < 2 ** 64) ==>
    !eom fn s.
      MEM fn out.po_unit.cu_context.ctx_functions /\
      create_halt_exempt
        (\fn' i u.
           lowered_mem_fact eom out.po_unit.cu_context fn' i u /\
           ((?pre supply entry stage gs f j u.
               run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages
                 unit (init_ir_supply unit) = SOME (pre,supply) /\
               pre.cu_context.ctx_entry = SOME entry /\
               stage 0 =
               (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
               (!k. k < LENGTH o1_fn_passes ==>
                    ctx_pass_stage rpolicy (EL k o1_fn_passes)
                      (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
               (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
               (!k. k <= LENGTH o1_fn_passes ==>
                    EVERY (o1_fn_row k) (stage k).ctx_functions) /\
               stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
               raw_reachable (vs with vs_gas_readings := gs) (stage 7) f j u /\
               MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u) \/
            inst_create_size_ok i u)) fn s ==>
      create_halt_exempt
        (\fn' i u.
           lowered_mem_fact eom out.po_unit.cu_context fn' i u /\
           inst_create_size_ok i u) fn s
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qmatch_asmsub_abbrev_tac
    `create_halt_exempt
      (\f i u. lowered_mem_fact eom out.po_unit.cu_context f i u /\
        (oversized \/ inst_create_size_ok i u)) fn s` >>
  reverse (Cases_on `EXISTS (top_body_has expr_create_root) tops`)
  >-
    (`?art. check_contract F am.layouts tx.target [(NONE,tops)] = SOME art` by
       fs[source_typing_ok_def] >>
     `!vis mut nr rr name args dflts ret body.
       MEM (FunctionDecl vis mut nr rr name args dflts ret body) tops ==>
       ~supported_stmts_expr_exists expr_create_root body /\
       ~EXISTS (supported_expr_exists expr_create_root) dflts` by
       (rpt gen_tac >> strip_tac >>
        qpat_assum `~EXISTS (top_body_has expr_create_root) tops` mp_tac >>
        simp[EXISTS_MEM, EVERY_MEM] >>
        disch_then (qspec_then `FunctionDecl vis mut nr rr name args dflts ret body` mp_tac) >>
        simp[top_body_has_def, EVERY_MEM, combinTheory.o_DEF]) >>
     `runtime_bodies_avoid_create tops` by
       (drule_all (INST_TYPE [alpha |-> ``:160 word``]
          check_contract_runtime_bodies_avoid_create) >> simp[]) >>
     qspecl_then [`tops`, `rpolicy`, `unit`] mp_tac lower_vyper_runtime_unit_no_create >>
     impl_tac >- simp[] >> disch_tac >>
     metis_tac[source_opcode_absence_no_create_exempt]) >>
  `~oversized` suffices_by
    (strip_tac >> qpat_x_assum `create_halt_exempt _ fn s` mp_tac >> asm_simp_tac bool_ss []) >>
  qunabbrev_tac `oversized` >> strip_tac >>
  qspecl_then [`own`, `fin`, `tops`, `rpolicy`, `unit`, `out`, `prog`, `prog'`,
    `cplan`, `am`, `tx`, `es`, `vs`] mp_tac call_entry_create_size_inputs >>
  impl_tac >-
    (rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC,
            qexistsl_tac [`es0`, `g`] >> conj_tac >> first_assum ACCEPT_TAC]) >>
  disch_then (qx_choosel_then [`D`, `fmp`] (map_every assume_tac o CONJUNCTS)) >>
  `!vi. raw_variant fmp vi vs ==>
    o1_pre_walk_inv D unit.cu_context vi /\
    mem_inv (\ctx fn i s. inst_dload_in_section i s /\
      s.vs_code = vi.vs_code /\ s.vs_data_section = vi.vs_data_section)
      unit.cu_context vi` by (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  drule_all oversized_create_from_variant >>
  disch_then (qx_choosel_then [`vi`, `f0`, `i0`, `s0`] strip_assume_tac) >>
  qpat_assum `!vi. raw_variant fmp vi vs ==> _ /\ _ /\ (_ \/ _)`
    (drule_then (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) strip_assume_tac)))
  >- (first_x_assum drule >> simp[]) >>
  drule create_size_raw_unit_wf >> strip_tac >>
  fs[gas_source_exempt_mods_def] >>
  metis_tac[selected_raw_create_size_ok]
QED

Theorem call_state_rel_add_frame_gas_raises:
  call_state_rel tops runtime_bc am tx es ==>
  !g. frame_raises (add_frame_gas g es) OutOfGas <=>
      ?op. frame_inst_raises (add_frame_gas g es) OutOfGas op
Proof
  strip_tac >> gen_tac >> irule frame_raises_inst_raises >>
  qpat_x_assum `call_state_rel _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [call_state_rel_def, evm_state_ok_def]) >>
  simp[add_frame_gas_wf_state] >>
  drule add_frame_gas_contexts >> disch_then (qspec_then `g` strip_assume_tac) >>
  simp[]
QED

(* The selected-call guards range over the trace at the raised gas
   and over the source call the calldata dispatches to.  ~gas_source_exempt is S3's ~source_exempt (on
   the exempt inputs, malformed data to a dynamic abi_decode, the compiled
   code may read at any offset, so no gas is enough) plus no oversized
   CREATE initcode.  It is stated for every list of GAS
   observations, since the source run S4 relates the compiled run to may
   read other GAS values than the EVM run does. *)
(* Gas top-ups keep the entry layout and read the new execution's streams. *)
Triviality opt_entry_state_own_add_frame_gas:
  opt_entry_state_own prog prog' cplan (add_frame_gas g es) =
  opt_entry_state_own prog prog' cplan es with
    <|vs_outcomes := MAP SND (call_trace (add_frame_gas g es));
      vs_gas_readings := gas_readings (add_frame_gas g es)|>
Proof
  simp[opt_entry_state_own_def, entry_venom_state_add_frame_gas,
       venomStateTheory.venom_state_component_equality]
QED

Triviality opt_entry_asm_rel_own_add_frame_gas:
  wf_state es /\
  codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog
    (opt_entry_state_own prog prog' cplan es)
    (entry_asm_state (opt_entry_state_own prog prog' cplan es) es) /\
  asm_frame_rel prog' (opt_entry_state_own prog prog' cplan es).vs_data_section es
    (entry_asm_state (opt_entry_state_own prog prog' cplan es) es) es ==>
  !g.
    codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog
      (opt_entry_state_own prog prog' cplan (add_frame_gas g es))
      (entry_asm_state (opt_entry_state_own prog prog' cplan (add_frame_gas g es))
         (add_frame_gas g es)) /\
    asm_frame_rel prog'
      (opt_entry_state_own prog prog' cplan (add_frame_gas g es)).vs_data_section
      (add_frame_gas g es)
      (entry_asm_state (opt_entry_state_own prog prog' cplan (add_frame_gas g es))
         (add_frame_gas g es))
      (add_frame_gas g es)
Proof
  simp[opt_entry_state_own_add_frame_gas] >> strip_tac >> gen_tac >>
  Cases_on `es.contexts` >- fs[asm_frame_rel_def] >>
  PairCases_on `h` >>
  drule add_frame_gas_contexts >> disch_then (qspec_then `g` assume_tac) >>
  `(add_frame_gas g es).originalAccounts = es.originalAccounts` by
    simp[add_frame_gas_def] >>
  `wf_state (add_frame_gas g es)` by simp[add_frame_gas_wf_state] >>
  conj_tac
  >- fs[codegen_asm_entry_rel_reloc_def, entry_asm_state_def, shared_state_rel_def,
        venom_asm_terminal_rel_def] >>
  fs[asm_frame_rel_def, asm_evm_rel_def, entry_asm_state_def,
     opt_entry_state_own_def, entry_venom_state_frame_fields, entry_venom_state_fresh,
     add_frame_gas_fields, relationTheory.RTC_REFL]
QED

Theorem call_gas_sufficient_from_phases:
  !fin tops rpolicy unit out prog prog' cplan am tx es.
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cplan /\
    supported_program tops /\
    source_typing_ok tops am tx /\
    call_state_rel tops (assemble prog') am tx es
    ==>
    ?g. !g'.
      g <= g' /\
      (!f vals.
         calldata_dispatch tops tx.calldata = SOME (f, vals) ==>
           (!gs. call_storage_ok am
              (tx with <| function_name := f; args := vals |>)
              (MAP SND (call_trace (add_frame_gas g' es))) gs) /\
           (!obs. ~gas_source_exempt tops
              (tx with <| function_name := f; args := vals |>)
              (call_external (SOME (MAP SND (call_trace (add_frame_gas g' es))))
                 obs am (tx with <| function_name := f; args := vals |>))) /\
           LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64)
      ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        ~frame_raises (add_frame_gas g' es) OutOfGas
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `?art. check_contract F am.layouts tx.target [(NONE, tops)] = SOME art` by
    metis_tac[source_typing_ok_def] >>
  drule_all lower_vyper_runtime_unit_checked_source_shape >> strip_tac >>
  drule_all lower_vyper_runtime_unit_defs_reach_uses >> strip_tac >>
  drule_all run_venom_pipeline_output_shape >> strip_tac >>
  `assemble prog' <> []` by metis_tac[finalized_assembly_nonempty] >>
  `source_deployment_rel tops am tx` by
    fs[call_state_rel_def, frame_fresh_def, frame_tx_rel_def, world_rel_def] >>
  `EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
   fixed_region_reserved 0 unit.cu_context` by
    (drule lower_vyper_runtime_unit_raw_defaults >>
     simp[fixed_region_reserved_def]) >>
  `reserved_intervals_wf unit.cu_context.ctx_global_reserved` by
    (drule lower_vyper_runtime_unit_global_reserved >>
     simp[staticLayoutDefsTheory.reserved_intervals_wf_def]) >>
  drule_all lower_vyper_runtime_unit_sym_src_ok_own >> strip_tac >>
  drule_all gasFocusOptLabelFlowTheory.focus_opt_label_flow_own >> strip_tac >>
  drule_all o1_pipeline_sym_unit_static_ok >> strip_tac >>
  `!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
     ~MEM (Label "runtime_begin") inst.inst_operands` by
    metis_tac[lower_vyper_runtime_unit_no_runtime_begin] >>
  drule_all call_gas_uniform_fuel >>
  disch_then (qx_choose_then `fuel` assume_tac) >>
  qabbrev_tac `vfuel = cfg_norm_fuel out.po_unit.cu_context fuel` >>
  qabbrev_tac `M = 2 * dimword (:256)` >>
  `?g. !g' vs.
      g <= g' /\ wf_state es /\
      codegen_context_obligations (raw_reachable vs) out.po_unit.cu_context cplan /\
      codegen_reachability_package (raw_reachable vs) out.po_unit.cu_context vs /\
      venom_run_bounded vfuel M out.po_unit.cu_context vs /\
      mem_inv (\ctx fn inst s. inst_create_size_ok inst s) out.po_unit.cu_context vs /\
      (fin = K SOME ==>
       initial_ctx_rel cplan prog out.po_unit.cu_context vs (add_frame_gas g' es)) /\
      (fin = asm_opt_finalizer ==>
       code_end_offset_ok (raw_reachable vs) out.po_unit.cu_context /\
       vs.vs_code = assemble prog' ++ vs.vs_data_section /\
       codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs
         (entry_asm_state vs (add_frame_gas g' es)) /\
       asm_frame_rel prog' vs.vs_data_section (add_frame_gas g' es)
         (entry_asm_state vs (add_frame_gas g' es)) (add_frame_gas g' es)) ==>
      ?r es'. run_call (add_frame_gas g' es) = SOME (r, es') /\
        ~(?op. frame_inst_raises (add_frame_gas g' es) OutOfGas op)` by
    (Cases_on `fin = K SOME`
     >- (qspecl_then [`rpolicy`, `out.po_unit`, `cplan`, `prog`, `vfuel`, `M`]
           mp_tac codegen_gas_sufficient >>
         impl_tac >- simp[] >>
         disch_then (qx_choose_then `g` assume_tac) >>
         qexists_tac `g` >> rpt strip_tac >>
         qpat_assum `!g' Inv vs es. _`
           (qspecl_then [`g'`, `raw_reachable vs`, `vs`, `es`] mp_tac) >> fs[]) >>
     `fin = asm_opt_finalizer` by fs[accepted_finalizers_def] >>
     qspecl_then [`rpolicy`, `out.po_unit`, `cplan`, `prog`, `prog'`, `vfuel`, `M`]
       mp_tac codegen_gas_sufficient_asm_opt_own >>
     impl_tac >- fs[] >>
     disch_then (qx_choose_then `g` assume_tac) >>
     qexists_tac `g` >> rpt strip_tac >>
     qpat_assum `!g' Inv vs es. _`
           (qspecl_then [`g'`, `raw_reachable vs`, `vs`, `es`] mp_tac) >> fs[]) >>
  qspecl_then [`fin`, `rpolicy`, `out.po_unit`, `cplan`, `prog`, `vfuel`, `prog'`]
    mp_tac excuse_gas_sufficient >>
  impl_tac >- simp[] >> disch_then (qx_choose_then `gexc` assume_tac) >>
  qexists_tac `MAX g gexc` >> rpt strip_tac >>
  `g <= g' /\ gexc <= g'` by fs[MAX_LE] >>
  drule call_state_rel_add_frame_gas_raises >>
  disch_then (qspec_then `g'` (fn th => PURE_REWRITE_TAC [th])) >>
  qabbrev_tac `eg = add_frame_gas g' es` >>
  `wf_state es` by fs[call_state_rel_def, evm_state_ok_def] >>
  `outcomes_accounts_typed (SOME (MAP SND (call_trace eg)))` by
    (`wf_state eg /\ balance_bounded (2 ** 256 - 1) eg /\ returndata_bounded eg`
       by fs[Abbr`eg`, call_state_rel_def, evm_state_ok_def, add_frame_gas_wf_state,
             add_frame_gas_bounded] >>
     drule_all call_trace_outcomes_bounded >>
     simp[outcomes_accounts_typed_def, listTheory.EVERY_MEM]) >>
  qspecl_then [`tops`, `prog`, `prog'`, `am`, `tx`, `es`, `cplan`]
    mp_tac opt_entry_asm_rels_own >>
  impl_tac >- simp[] >> strip_tac >>
  drule_all opt_entry_asm_rel_own_add_frame_gas >>
  disch_then (qspec_then `g'` strip_assume_tac) >>
  qspecl_then [`fin`, `tops`, `rpolicy`, `prog`, `prog'`,
               `am`, `tx`, `es`, `cplan`, `out.po_unit`]
    mp_tac opt_entry_code_layout_valid_own >>
  impl_tac >- simp[] >> strip_tac >>
  qabbrev_tac `vs = opt_entry_state_own prog prog' cplan eg` >>
  `o1_initial_state_ok (opt_entry_state_own prog prog' cplan es) /\
   (opt_entry_state_own prog prog' cplan es).vs_fmp = n2w cplan.cp_initial_fmp /\
   (opt_entry_state_own prog prog' cplan es).vs_initial_fmp = n2w cplan.cp_initial_fmp /\
   (opt_entry_state_own prog prog' cplan es).vs_call_ctx.cc_static = tx.is_static` by
    (simp[opt_entry_state_own_def, entry_venom_state_def,
          o1_initial_state_ok_def, venomStateTheory.init_venom_state_def] >>
     fs[call_state_rel_def, frame_tx_rel_def]) >>
  `code_layout_valid vs` by
    (qpat_assum `code_layout_valid (opt_entry_state_own _ _ _ _)` mp_tac >>
     simp_tac (srw_ss ())
       [Abbr `vs`, Abbr `eg`, opt_entry_state_own_add_frame_gas,
        code_layout_valid_def]) >>
  `o1_initial_state_ok vs /\
   vs.vs_initial_fmp = n2w cplan.cp_initial_fmp /\ vs.vs_fmp = vs.vs_initial_fmp /\
   vs.vs_call_ctx.cc_static = tx.is_static /\
   vs.vs_outcomes = MAP SND (call_trace eg) /\
   vs.vs_code = assemble prog' ++ vs.vs_data_section` by
    (qpat_assum `o1_initial_state_ok (opt_entry_state_own _ _ _ _)` mp_tac >>
     simp_tac (srw_ss ())
       [Abbr `vs`, Abbr `eg`, opt_entry_state_own_add_frame_gas,
        o1_initial_state_ok_def] >>
     asm_rewrite_tac[]) >>
  `vs = if fin = asm_opt_finalizer then opt_entry_state_own prog prog' cplan eg
        else opt_entry_state prog prog' cplan eg` by
    (Cases_on `fin = asm_opt_finalizer` >> simp[Abbr `vs`] >>
     `fin = K SOME` by fs[accepted_finalizers_def] >>
     `prog' = prog` by fs[] >> gvs[Abbr `eg`, opt_entry_state_own_identity] >>
     metis_tac[opt_entry_state_identity_add_frame_gas]) >>
  `mem_inv (\ctx fn inst s. inst_create_size_ok inst s)
      out.po_unit.cu_context vs` by
    (Cases_on `EXISTS (top_body_has expr_create_root) tops`
     >- (qspecl_then [`fin = asm_opt_finalizer`, `fin`, `tops`, `rpolicy`, `unit`, `out`,
                      `prog`, `prog'`, `cplan`, `am`, `tx`, `eg`, `vs`]
           mp_tac call_entry_reachable_create_size_ok >>
         impl_tac >- (asm_rewrite_tac[] >> qexistsl_tac [`es`, `g'`] >> simp[Abbr `eg`]) >>
         simp[]) >>
     metis_tac[o1_runtime_unit_create_size_ok]) >>
  `initial_venom_state_rel tops am tx vs` by
    (`initial_venom_state_rel tops am tx (opt_entry_state_own prog prog' cplan es)` by
       metis_tac[opt_entry_initial_venom_state_rel_own, opt_entry_own_txp_identity] >>
     fs[Abbr `vs`, Abbr `eg`, opt_entry_state_own_add_frame_gas,
        initial_venom_state_rel_def, vyperLoweringCorrectTheory.venom_env_rel_def]) >>
  `outcomes_accounts_typed (SOME vs.vs_outcomes)` by simp[] >>
  `!f vals. calldata_dispatch tops tx.calldata = SOME (f, vals) ==>
      (!obs. call_storage_ok am
         (tx with <| function_name := f; args := vals |>) vs.vs_outcomes obs) /\
      (!obs. ~gas_source_exempt tops
         (tx with <| function_name := f; args := vals |>)
         (call_external (SOME vs.vs_outcomes) obs am
            (tx with <| function_name := f; args := vals |>)))` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!f vals. calldata_dispatch tops tx.calldata = _ ==> _`
       (qspecl_then [`f`, `vals`] mp_tac) >> simp[]) >>
  qabbrev_tac `D = <| d_stor := K (K UNIV); d_trans := K (K UNIV);
                      d_imm := K UNIV; d_ret := K UNIV |>` >>
  `dead_wf D` by simp[Abbr`D`, dead_wf_def] >>
  `!f vals. calldata_dispatch tops tx.calldata = SOME (f, vals) ==>
     LENGTH vs.vs_outcomes < 2 ** 64 /\ LENGTH tx.calldata < 2 ** 64` by
    (rpt gen_tac >> strip_tac >> conj_tac
     >- (qpat_assum `!f vals. calldata_dispatch tops tx.calldata = SOME (f,vals) ==>
          _ /\ _ /\ LENGTH (call_trace eg) < _`
           (qspecl_then [`f`,`vals`] (fn branch =>
              qpat_assum `calldata_dispatch tops tx.calldata = SOME (f,vals)`
                (assume_tac o cj 3 o MATCH_MP branch))) >>
         qpat_assum `vs.vs_outcomes = _` (PURE_REWRITE_TAC o single) >>
         asm_simp_tac bool_ss [LENGTH_MAP]) >>
     drule callDynamicMemoryTheory.call_state_rel_calldata_bound >> simp[]) >>
  mp_tac (Q.INST [`tops` |-> `tops`, `rpolicy` |-> `rpolicy`, `unit` |-> `unit`,
                   `out` |-> `out`, `cplan` |-> `cplan`, `prog` |-> `prog`,
                   `prog'` |-> `prog'`, `es` |-> `eg`]
    raw_fmp_choice_own_room) >>
  qpat_assum `Abbrev (vs = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `fmp` strip_assume_tac) >>
  `w2n vs.vs_initial_fmp <= w2n fmp` by fs[fmp_variant_room_def] >>
  `!vi. raw_variant fmp vi vs ==>
      raw_unit_memory_ok unit.cu_context vi /\
      ptr_discipline 0 unit.cu_context vi /\
      taint_within D unit.cu_context vi /\
      mem_inv dload_offset_ok unit.cu_context vi /\
      mem_inv dload_headroom_ok unit.cu_context vi /\
      mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                               s.vs_code = vi.vs_code /\
                               s.vs_data_section = vi.vs_data_section)
        unit.cu_context vi /\
      terminates (run_context fuel unit.cu_context vi) /\
      (tx.is_static ==>
       ~(!n. terminates (run_context n unit.cu_context vi) ==>
             ?u. run_context n unit.cu_context vi = Abort ExHalt_abort u))` by
    (gen_tac >> strip_tac >>
     qspecl_then [`tops`, `rpolicy`, `unit`, `am`, `tx`, `vs`, `vi`, `fuel`, `fmp`]
       mp_tac call_gas_raw_variant_facts >>
     impl_tac >- (simp[] >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
     simp[Abbr`D`, taint_within_def]) >>
  `LENGTH vs.vs_data_section < dimword (:256) DIV 2` by
    (irule data_section_length_bound >> conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
     qexists_tac `assemble prog'` >> conj_tac >> first_assum ACCEPT_TAC) >>
  `code_end_offset_ok
     (\ctx fn inst s. raw_reachable vs ctx fn inst s /\ ~in_static_abort_prefix fn s)
     out.po_unit.cu_context /\
   code_end_offset_ok (raw_reachable vs) out.po_unit.cu_context` by
    (qspecl_then [`D`, `0`, `rpolicy`, `unit`, `out`, `vs`, `fmp`]
       mp_tac o1_pipeline_code_end_offset_ok_static_abort >>
     impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qx_choose_then `vcode` strip_assume_tac) >>
     qpat_assum `!vi. raw_variant _ vi vs ==> _` (qspec_then `vcode` mp_tac) >>
     impl_tac >- FIRST_ASSUM ACCEPT_TAC >> strip_tac >>
     qpat_x_assum `_ ==> code_end_offset_ok _ _ /\ _` mp_tac >>
     impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
     disch_then (CONJUNCTS_THEN2 assume_tac (DISJ_CASES_THEN assume_tac))
     >- simp[] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     Cases_on `tx.is_static` >- metis_tac[] >>
     qpat_x_assum `code_end_offset_ok (\_ _ _ _. _) _` mp_tac >>
     simp_tac bool_ss [code_end_offset_ok_def, in_static_abort_prefix_def] >>
     metis_tac[dftGasInvOracleFrameTheory.raw_reachable_call_ctx]) >>
  qspecl_then [`0`, `rpolicy`, `unit`, `out`, `vs`, `fmp`]
    mp_tac run_venom_pipeline_fuel_static_abort >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
    strip_tac >> first_assum ACCEPT_TAC]) >>
  disch_then (qx_choose_then `vi` strip_assume_tac) >>
  qpat_assum `!vi. raw_variant _ vi vs ==> _` (drule_then strip_assume_tac) >>
  qpat_x_assum `!D. dead_wf D ==> _` (qspec_then `D` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2 (map_every assume_tac o CONJUNCTS)
    (map_every assume_tac o CONJUNCTS)) >-
    (`o1_lowered_inv out.po_unit.cu_context vs` by
       (qpat_x_assum `o1_lowered_inv _ _ \/ _` strip_assume_tac >>
        Cases_on `tx.is_static` >- metis_tac[] >>
        simp_tac bool_ss [o1_lowered_inv_def] >> qexists_tac `eom` >>
        conj_tac >- first_assum ACCEPT_TAC >>
        qpat_assum `mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/ _)
                       out.po_unit.cu_context vs`
          (mp_tac o REWRITE_RULE [mem_inv_raw_reachable]) >>
        simp_tac bool_ss [mem_inv_raw_reachable, in_static_abort_prefix_def] >>
        metis_tac[dftGasInvOracleFrameTheory.raw_reachable_call_ctx]) >>
     drule_all o1_pipeline_memory_obligations_raw >> strip_tac >>
     drule_all o1_pipeline_codegen_obligations >> strip_tac >>
     `terminates (run_context vfuel out.po_unit.cu_context vs)` by
       (qpat_assum `ctx_sim_fuel _ D unit.cu_context _ vi vs`
          (mp_tac o Q.SPEC `fuel` o REWRITE_RULE [ctx_sim_fuel_def]) >>
        simp_tac bool_ss [Abbr`vfuel`] >>
        disch_then (drule_then (ACCEPT_TAC o CONJUNCT2 o MATCH_MP dead_result_rel_terminates))) >>
     `venom_run_bounded vfuel M out.po_unit.cu_context vs` by
       (simp_tac bool_ss [Abbr`M`] >> irule venom_run_bounded_word_ceiling >>
        conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `raw_reachable vs` >> first_assum ACCEPT_TAC) >>
     qpat_assum `!g' vs. _ ==> ?r es'. _` (qspecl_then [`g'`, `vs`] mp_tac) >>
     impl_tac
     >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
         conj_tac
         >- (strip_tac >>
             `prog' = prog` by
               (qpat_assum `fin = K SOME` (fn eq =>
                  qpat_assum `fin rpolicy prog = SOME prog'`
                    (ACCEPT_TAC o SYM o REWRITE_RULE
                      [eq, combinTheory.K_THM, optionTheory.SOME_11]))) >>
             qspecl_then [`tops`, `prog`, `am`, `tx`, `es`, `out.po_unit`,
                          `cplan`, `rpolicy`, `g'`] mp_tac call_gas_entry_rel >>
             impl_tac >-
               (qpat_assum `prog' = prog` (PURE_REWRITE_TAC o single o SYM) >>
                rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
                  qpat_assum `prog' = prog` (PURE_REWRITE_TAC o single) >>
                  first_assum ACCEPT_TAC]) >>
             simp_tac bool_ss [Abbr`vs`, Abbr`eg`] >>
             qpat_assum `prog' = prog` (PURE_REWRITE_TAC o single) >>
             PURE_REWRITE_TAC [opt_entry_state_own_identity] >>
             disch_then (ACCEPT_TAC o cj 2)) >>
         strip_tac >>
         simp_tac bool_ss [Abbr`vs`, Abbr`eg`] >>
         rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
           qpat_assum `code_end_offset_ok (raw_reachable vs) _` mp_tac >>
           simp_tac bool_ss [Abbr`vs`, Abbr`eg`]]) >>
     simp_tac bool_ss [Abbr`eg`]) >>
  `terminates (run_context vfuel out.po_unit.cu_context vs)` by
    (simp_tac bool_ss [Abbr`vfuel`] >>
     qpat_assum `!n. terminates (run_context n _ vi) ==> terminates _`
       (qspec_then `fuel` (drule_then ACCEPT_TAC))) >>
  qpat_x_assum `?eom q0 evs qs qlast j0 _ _ _ _ _ _ _ _ _ _ _. _`
    (qx_choosel_then [`eom`, `q0`, `evs`, `qs`, `qlast`, `j0`, `stk0`, `PG0`,
                      `G0`, `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`]
     (map_every assume_tac o CONJUNCTS)) >>
  `codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs
      (entry_asm_state vs eg) /\
   asm_frame_rel prog' vs.vs_data_section eg (entry_asm_state vs eg) eg` by
    fs[Abbr`vs`, Abbr`eg`] >>
  qspecl_then [`rpolicy`, `unit`, `out`, `prog`, `cplan`, `fin`, `prog'`,
               `vs`, `eg`] mp_tac request_cut_codegen_setup >>
  impl_tac >- asm_rewrite_tac[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY wf_function out.po_unit.cu_context.ctx_functions` by
    (qpat_assum `codegen_context_obligations (\_ _ _ _. F) _ _` mp_tac >>
     simp_tac bool_ss [codegen_context_obligations_def, stackPlanGenTheory.codegen_ready_def,
                       stackPlanGenTheory.codegen_ready_fn_def, EVERY_MEM] >>
     metis_tac[]) >>
  `raw_reachable vs out.po_unit.cu_context fn0 inst0 s0` by
    (drule_all (Q.INST [`k` |-> `j0`] joint_trace_reachable_at) >>
     qpat_assum `EL _ (q0::qs) = JointConfig _ _ _ _ _ _ _ _ _ _ _`
       (PURE_REWRITE_TAC o single) >>
     strip_tac >> drule_all joint_config_raw >> disch_then ACCEPT_TAC) >>
  `MEM fn0 out.po_unit.cu_context.ctx_functions` by
    (drule_then (ACCEPT_TAC o CONJUNCT1) raw_reachable_members) >>
  qspecl_then [`vs`, `cplan`, `out`, `unit`, `eg`, `tx`, `am`, `tops`,
               `fin = asm_opt_finalizer`, `prog'`, `prog`, `rpolicy`, `fin`]
    mp_tac call_create_halt_exempt_size >>
  impl_tac >- (asm_rewrite_tac[] >> qexistsl_tac [`es`, `g'`] >> simp[Abbr`eg`]) >>
  disch_then (qspecl_then [`eom`, `fn0`, `s0`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qspecl_then [
    `h0`, `hs0`, `om0`, `oms0`, `inst0`, `fn0`, `tn0`, `G0`, `PG0`, `stk0`,
    `qlast`, `evs`, `eom`, `s0`, `qs`, `q0`, `j0`, `prog'`, `prog`, `vs`,
    `cplan`, `out.po_unit`] mp_tac excuse_surplus_premises_from_excuse >>
  impl_tac >-
    (asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
     `i <= LENGTH evs` by decide_tac >>
     `raw_reachable vs out.po_unit.cu_context fn1 inst1 s1` by
       (drule_all (Q.INST [`k` |-> `i`] joint_trace_reachable_at) >>
        qpat_assum `EL i (q0::qs) = _` (PURE_REWRITE_TAC o single) >>
        strip_tac >> drule_all joint_config_raw >> disch_then ACCEPT_TAC) >>
     qpat_assum `code_end_offset_ok (\_ _ _ _. _) _` mp_tac >>
     simp_tac bool_ss [code_end_offset_ok_def] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`j`, `bb`] (map_every assume_tac o CONJUNCTS)) >>
  `wf_state eg /\ g' <= frame_gas_left eg` by
    (simp_tac bool_ss [Abbr`eg`] >>
     conj_tac >- (irule add_frame_gas_wf_state >> first_assum ACCEPT_TAC) >>
     irule wf_state_frame_gas_left >> first_assum ACCEPT_TAC) >>
  qpat_assum `!g' es h0 hs0 om0 oms0 inst0 tn0 G0 PG0 stk0 j0 qlast qs evs q0 j bb
                    fn0 s0 env vs0. _`
    (qspecl_then [`g'`, `es`, `h0`, `hs0`, `om0`, `oms0`, `inst0`, `tn0`,
       `G0`, `PG0`, `stk0`, `j0`, `qlast`, `qs`, `evs`, `q0`,
       `j`, `bb`, `fn0`, `s0`, `asm_data_env prog' vs.vs_code`, `vs`] mp_tac) >>
  qpat_assum `Abbrev (eg = _)`
    (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, REFL_TAC]) >>
  disch_then ACCEPT_TAC
QED

Theorem vyper_call_gas_sufficient_identity:
  !policy tops deploy_bc runtime_bc am tx es.
    compile_vyper (K SOME) policy tops = SOME (deploy_bc, runtime_bc) /\
    supported_program tops /\
    source_typing_ok tops am tx /\
    call_state_rel tops runtime_bc am tx es
    ==>
    ?g. !g'.
      g <= g' /\
      (!f vals.
         calldata_dispatch tops tx.calldata = SOME (f, vals) ==>
           (!gs. call_storage_ok am
              (tx with <| function_name := f; args := vals |>)
              (MAP SND (call_trace (add_frame_gas g' es))) gs) /\
           (!obs. ~gas_source_exempt tops
              (tx with <| function_name := f; args := vals |>)
              (call_external (SOME (MAP SND (call_trace (add_frame_gas g' es))))
                 obs am (tx with <| function_name := f; args := vals |>))) /\
           LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64)
      ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        ~frame_raises (add_frame_gas g' es) OutOfGas
Proof
  rpt strip_tac >>
  drule compile_vyper_runtime_phases >> strip_tac >>
  qpat_x_assum `runtime_bc = assemble _` SUBST_ALL_TAC >>
  rename1 `generate_context_plan out.po_unit.cu_context = SOME cplan` >>
  qspecl_then [`K SOME`, `tops`, `rpolicy`, `unit`, `out`, `prog`, `prog`,
               `cplan`, `am`, `tx`, `es`] mp_tac call_gas_sufficient_from_phases >>
  impl_tac >- simp[accepted_finalizers_def] >>
  disch_then ACCEPT_TAC
QED


(* ===== The deployment cases ===== *)

(* The source result and memory facts at a raw constructor entry. *)
Theorem deploy_gas_raw_variant_facts:
  !fin policy tops runtime_bc rpolicy dunit dout prog prog' cplan am tx es vs vi fmp.
    deploy_phases policy tops (assemble prog, runtime_bc)
      (rpolicy, dunit, dout, prog, cplan) /\
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    deploy_source_ok tops am tx /\
    deploy_state_rel tops (assemble prog') am tx es /\
    vs = opt_deploy_entry_state_own prog prog' cplan tops es /\
    vs.vs_alloca_next = imm_len tops /\ code_layout_valid vs /\
    LENGTH (call_trace es) < 2 ** 64 /\
    w2n vs.vs_initial_fmp <= w2n fmp /\ w2n fmp < 2 ** 254 /\
    imm_len tops + unit_alloca_budget dunit.cu_context +
      32 * ctx_dload_count dunit.cu_context <= w2n fmp /\
    raw_variant fmp vi vs /\
    (!gs. deploy_storage_ok tops am tx vs.vs_outcomes gs) /\
    (!obs. ~deploy_source_exempt tops
       (load_contract (SOME vs.vs_outcomes) obs am tx [(NONE,tops)] []))
    ==>
      ?(H : (bool # bytes32 # type_value) list # num list) obs efuel.
        raw_unit_memory_ok dunit.cu_context vi /\
        ptr_discipline (imm_len tops) dunit.cu_context vi /\
        taint_within (deploy_dead H tops runtime_bc am tx) dunit.cu_context vi /\
        mem_inv dload_offset_ok dunit.cu_context vi /\
        mem_inv dload_headroom_ok dunit.cu_context vi /\
        mem_inv (\c f inst s. inst_dload_in_section inst s /\
                             s.vs_code = vi.vs_code /\
                             s.vs_data_section = vi.vs_data_section)
          dunit.cu_context vi /\
        deploy_venom_result_rel H tops runtime_bc tx
          (load_contract (SOME vs.vs_outcomes) obs am tx [(NONE,tops)] [])
          (run_context efuel dunit.cu_context vi)
Proof
  rpt gen_tac >> strip_tac >>
  `vi.vs_outcomes = vs.vs_outcomes` by metis_tac[raw_variant_outcomes] >>
  `code_layout_valid vi /\ vi.vs_alloca_next = imm_len tops /\
    vi.vs_initial_fmp = fmp /\ vi.vs_fmp = fmp` by
    (fs[raw_variant_def, gas_variant_def, code_layout_valid_def,
        venomStateTheory.venom_state_component_equality] >> metis_tac[]) >>
  `deploy_typing_ok tops am tx` by fs[deploy_source_ok_def] >>
  `lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit` by
    fs[deploy_phases_def] >>
  `lowering_context_ok dunit.cu_context` by metis_tac[deploy_unit_context_ok] >>
  qspecl_then [`fin`, `policy`, `tops`, `runtime_bc`, `rpolicy`,
               `dunit`, `dout`, `prog`, `prog'`, `cplan`, `am`, `tx`, `es`, `fmp`]
    mp_tac deploy_unit_execution_correct_selected_raw_fmp >>
  impl_tac >- gvs[] >> strip_tac >>
  `?marks. deploy_unit_execution_correct_at marks tops runtime_bc am tx dunit vi`
    by
    (simp[deploy_unit_execution_correct_at_with] >>
     qpat_x_assum `!vs. raw_variant _ vs _ ==> _` (qspec_then `vi` mp_tac) >>
     impl_tac >- metis_tac[] >> metis_tac[]) >>
  qspecl_then [`marks`, `tops`, `runtime_bc`, `am`, `tx`, `dunit`, `vi`, `[]`]
    mp_tac deploy_unit_exit_safe_runs >>
  REWRITE_TAC [APPEND_NIL] >>
  qabbrev_tac `obs = gas_explicit marks vi.vs_gas_readings` >>
  `deploy_storage_ok tops am tx vi.vs_outcomes obs` by
    (qpat_assum `vi.vs_outcomes = vs.vs_outcomes`
       (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `!gs. deploy_storage_ok tops am tx _ gs`
       (qspec_then `obs` ACCEPT_TAC)) >>
  `~deploy_source_exempt tops
      (load_contract (SOME vi.vs_outcomes) obs am tx [(NONE,tops)] [])` by
    metis_tac[] >>
  impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  strip_tac >>
  rename1 `deploy_venom_result_rel _ _ _ _ _ (run_context vf _ vi)` >>
  `?(H : (bool # bytes32 # type_value) list # num list).
      (!fuel. ptr_safe_blocks (deploy_dead H tops runtime_bc am tx)
         (imm_len tops) fuel dunit.cu_context func [] FEMPTY entry_taint
         (vi with <|vs_prev_bb := NONE; vs_current_bb := "__deploy"; vs_inst_idx := 0|>)) /\
      deploy_venom_result_rel H tops runtime_bc tx
        (load_contract (SOME vi.vs_outcomes) obs am tx [(NONE,tops)] [])
        (run_context vf dunit.cu_context vi)` by
    (qexists_tac `storage_trace_horizon
       (SND (load_contract_trace (SOME vi.vs_outcomes) obs am tx [(NONE, tops)] []))` >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `w2n vi.vs_initial_fmp <= w2n vi.vs_fmp` by simp[] >>
  `raw_unit_memory_ok dunit.cu_context vi /\
   ptr_discipline (imm_len tops) dunit.cu_context vi /\
   taint_within (deploy_dead
     (H : (bool # bytes32 # type_value) list # num list) tops runtime_bc am tx)
     dunit.cu_context vi /\
   mem_inv dload_offset_ok dunit.cu_context vi /\
   mem_inv dload_headroom_ok dunit.cu_context vi` by
    (Cases_on `ctx_has_dalloca dunit.cu_context`
     >- (mp_tac (Q.INST [`vs` |-> `vi`,
                            `D` |-> `deploy_dead
                              (H : (bool # bytes32 # type_value) list # num list)
                              tops runtime_bc (am:abstract_machine) tx`,
                            `deploy_bc` |-> `assemble prog`]
           deploy_selected_memory_from_checked) >>
         impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
         disch_then ACCEPT_TAC) >>
     metis_tac[deploy_selected_memory]) >>
  `dunit.cu_context.ctx_entry = SOME "__deploy"` by
    (drule lower_vyper_deploy_unit_entry >> simp[]) >>
  `mem_inv (\c f inst s. inst_dload_in_section inst s /\
                        s.vs_code = vi.vs_code /\
                        s.vs_data_section = vi.vs_data_section)
     dunit.cu_context vi` by
    (simp[mem_inv_raw_reachable] >> rpt strip_tac >>
     drule raw_reachable_code_data >> strip_tac >>
     simp[] >> irule lowered_unit_dload_in_section >>
     metis_tac[]) >>
  qpat_assum `vi.vs_outcomes = vs.vs_outcomes`
    (fn th => qpat_x_assum `deploy_venom_result_rel H _ _ _ _ _`
       (assume_tac o REWRITE_RULE [th])) >>
  qexistsl_tac [`H`, `obs`, `vf`] >> rpt conj_tac >>
  FIRST_ASSUM ACCEPT_TAC
QED

Theorem deploy_gas_optimized_result:
  !tx am runtime_bc fmp tops vs dout dunit rpolicy.
    o1PipelineCorrect$o1_pipeline rpolicy dunit = SOME dout /\
    o1_source_unit_ok dunit /\
    unit_entry_no_params dunit /\
    unit_defs_reach_uses dunit /\ unit_fmp_unsealed dunit /\ o1_run_state_ok vs /\
    reserved_intervals_wf dunit.cu_context.ctx_global_reserved /\
    EVERY (\fn. fn.fn_eom = NONE) dunit.cu_context.ctx_functions /\
    fixed_region_reserved (imm_len tops) dunit.cu_context /\
    fmp_variant_room (SOME fmp) dout.po_unit.cu_context vs /\
    (!vi. raw_variant fmp vi vs ==>
      ?(H : (bool # bytes32 # type_value) list # num list) obs efuel.
        raw_unit_memory_ok dunit.cu_context vi /\
        ptr_discipline (imm_len tops) dunit.cu_context vi /\
        taint_within (deploy_dead H tops runtime_bc am tx) dunit.cu_context vi /\
        mem_inv dload_offset_ok dunit.cu_context vi /\
        mem_inv dload_headroom_ok dunit.cu_context vi /\
        deploy_venom_result_rel H tops runtime_bc tx
          (load_contract (SOME vs.vs_outcomes) obs am tx [(NONE,tops)] [])
          (run_context efuel dunit.cu_context vi)) /\
    deploy_source_ok tops am tx /\ ALOOKUP am.sources tx.target = NONE /\
    (!obs. ~deploy_source_exempt tops
      (load_contract (SOME vs.vs_outcomes) obs am tx [(NONE,tops)] [])) ==>
    ?vs_in.
      raw_variant fmp vs_in vs /\
      ((?(H : (bool # bytes32 # type_value) list # num list) obs vfuel.
          ctx_sim (deploy_dead H tops runtime_bc am tx) dunit.cu_context
            dout.po_unit.cu_context vs_in vs /\
          o1_lowered_inv dout.po_unit.cu_context vs /\
          deploy_venom_result_rel H tops runtime_bc tx
            (load_contract (SOME vs.vs_outcomes) obs am tx [(NONE,tops)] [])
            (run_context vfuel dout.po_unit.cu_context vs)) \/
       (?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
          max_live_eom dout.po_unit.cu_context = SOME eom /\
          joint_trace vs dout.po_unit.cu_context q0 evs qs qlast /\
          j0 <= LENGTH evs /\
          EL j0 (q0::qs) =
          JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
          (!i stk PG G tn fn inst s oms om hs h.
             i < j0 /\
             EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
             lowered_mem_fact eom dout.po_unit.cu_context fn inst s /\
             inst_create_size_ok inst s) /\
          ~lowered_mem_fact eom dout.po_unit.cu_context fn0 inst0 s0 /\
          create_halt_exempt
            (\fn' i u.
               lowered_mem_fact eom dout.po_unit.cu_context fn' i u /\
               ((?pre supply entry stage gs f j u.
                   run_pipeline_stages rpolicy
                     o1_pipeline_spec.ps_pre_walk_stages dunit
                     (init_ir_supply dunit) = SOME (pre,supply) /\
                   pre.cu_context.ctx_entry = SOME entry /\
                   stage 0 =
                   (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).
                   cu_context /\
                   (!k. k < LENGTH o1_fn_passes ==>
                        ctx_pass_stage rpolicy (EL k o1_fn_passes)
                          (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
                   (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
                   (!k. k <= LENGTH o1_fn_passes ==>
                        EVERY (o1_fn_row k) (stage k).ctx_functions) /\
                   stage (LENGTH o1_fn_passes) = dout.po_unit.cu_context /\
                   raw_reachable (vs with vs_gas_readings := gs) (stage 7) f j
                     u /\ MEM j.inst_opcode [CREATE; CREATE2] /\
                   ~inst_create_size_ok j u) \/ inst_create_size_ok i u)) fn0 s0) /\
       (!n. terminates (run_context n dunit.cu_context vs_in) ==>
            ?u. run_context n dunit.cu_context vs_in = Abort ExHalt_abort u) /\
       !fuel.
         terminates (run_context fuel dunit.cu_context vs_in) ==>
         terminates
           (run_context (cfg_norm_fuel dout.po_unit.cu_context fuel)
              dout.po_unit.cu_context vs))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `~vs.vs_call_ctx.cc_static` by fs[o1_run_state_ok_def] >>
  qspecl_then [`imm_len tops`, `rpolicy`, `dunit`, `dout`, `vs`, `fmp`]
    mp_tac run_venom_pipeline_fuel_static_abort >>
  impl_tac >- (fs[o1_run_state_ok_def] >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qx_choose_then `vs_in` (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `!vi. raw_variant _ vi vs ==> _`
    (drule_then (qx_choosel_then [`H`, `obs`, `efuel`]
      (map_every assume_tac o CONJUNCTS))) >>
  qpat_assum `!D. dead_wf D ==> _`
    (qspec_then `deploy_dead H tops runtime_bc am tx` mp_tac) >>
  impl_tac >- simp[deploy_dead_wf] >>
  (impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC)) >>
  disch_then assume_tac >>
  qexists_tac `vs_in` >> conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  qpat_x_assum `(ctx_sim_fuel _ _ _ _ _ _ /\ _) \/ _`
    (DISJ_CASES_THEN (map_every assume_tac o CONJUNCTS))
  >- (
    `o1_lowered_inv dout.po_unit.cu_context vs` by
      (qpat_x_assum `o1_lowered_inv _ _ \/ _`
         (DISJ_CASES_THEN2 ACCEPT_TAC strip_assume_tac) >>
       qpat_x_assum `mem_inv _ _ _` mp_tac >>
       simp[o1_lowered_inv_def, mem_inv_raw_reachable] >> strip_tac >>
       rpt gen_tac >> strip_tac >>
       qpat_x_assum `!fn inst s. raw_reachable _ _ fn inst s ==> _`
         (drule_then mp_tac) >>
       drule_then (fn th => simp[staticAbortDefsTheory.in_static_abort_prefix_def, th])
         dftGasInvOracleFrameTheory.raw_reachable_call_ctx) >>
    disj1_tac >>
    qexistsl_tac [`H`, `obs`, `cfg_norm_fuel dout.po_unit.cu_context efuel`] >>
    conj_tac >- drule_then ACCEPT_TAC ctx_sim_fuel_imp_ctx_sim >>
    conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
    qspecl_then [`H`, `tops`, `runtime_bc`, `am`, `tx`, `SOME vs.vs_outcomes`, `obs`,
                 `load_contract (SOME vs.vs_outcomes) obs am tx [(NONE,tops)] []`,
                 `run_context efuel dunit.cu_context vs_in`,
                 `run_context (cfg_norm_fuel dout.po_unit.cu_context efuel)
                    dout.po_unit.cu_context vs`] MATCH_MP_TAC
      deploy_venom_result_rel_dead >>
    simp_tac bool_ss [] >>
    ntac 3 (conj_tac >- FIRST_ASSUM ACCEPT_TAC) >>
    conj_tac >-
      (qpat_assum `!obs. ~deploy_source_exempt _ _` (qspec_then `obs` ACCEPT_TAC)) >>
    conj_tac >-
      (drule_then assume_tac deploy_venom_result_rel_terminates >>
       qpat_assum `ctx_sim_fuel _ _ _ _ vs_in vs`
         (qspec_then `efuel` (drule_then ACCEPT_TAC) o
          REWRITE_RULE [ctx_sim_fuel_def])) >>
    metis_tac[]) >>
  disj2_tac >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC
QED

(* Use the selected raw execution to rule out the oversized CREATE exit,
   then transport the evaluated size back from the optimized site. *)
Theorem deploy_raw_reachable_create_size_exempt_mods:
  !mods exps am tx rp unit out vi fn inst s.
    o1PipelineCorrect$o1_pipeline rp unit = SOME out /\
    ~vi.vs_call_ctx.cc_static /\
    (?obs fuel.
      exit_result (run_context fuel unit.cu_context vi) /\
      create_size_exit_ok unit.cu_context
        (load_contract (SOME vi.vs_outcomes) obs am tx mods exps)
        (run_context fuel unit.cu_context vi)) /\
    raw_reachable vi unit.cu_context fn inst s /\
    ~inst_create_size_ok inst s ==>
    ?obs. deploy_gas_source_exempt_mods mods
      (load_contract (SOME vi.vs_outcomes) obs am tx mods exps)
Proof
  rpt gen_tac >> strip_tac >>
  drule create_size_raw_unit_wf >> strip_tac >>
  `oversized_create_abort unit.cu_context (run_context fuel unit.cu_context vi)` by
    (irule raw_reachable_oversized_create_abort >> simp[] >> metis_tac[]) >>
  qexists_tac `obs` >>
  fs[create_size_exit_ok_def, deploy_gas_source_exempt_mods_def]
QED

Theorem deploy_entry_reachable_create_size_ok_mods:
  !mods exps am tx rpolicy unit out vs D fmp.
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    o1_source_unit_ok unit /\ unit_entry_no_params unit /\
    unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
    dead_wf D /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\ fmp_variant_room (SOME fmp) out.po_unit.cu_context vs /\
    (!vi. raw_variant fmp vi vs ==>
      o1_pre_walk_inv D unit.cu_context vi /\
      mem_inv (\ctx fn i s. inst_dload_in_section i s /\
        s.vs_code = vi.vs_code /\ s.vs_data_section = vi.vs_data_section)
        unit.cu_context vi /\
      ~vi.vs_call_ctx.cc_static /\
      (?obs fuel.
        exit_result (run_context fuel unit.cu_context vi) /\
        create_size_exit_ok unit.cu_context
          (load_contract (SOME vi.vs_outcomes) obs am tx mods exps)
          (run_context fuel unit.cu_context vi)) /\
      (!obs. ~deploy_gas_source_exempt_mods mods
        (load_contract (SOME vi.vs_outcomes) obs am tx mods exps))) ==>
    mem_inv (\ctx fn inst s. inst_create_size_ok inst s)
      out.po_unit.cu_context vs
Proof
  rpt gen_tac >> strip_tac >>
  match_mp_tac (Q.INST [`D` |-> `D`, `fmp` |-> `fmp`,
    `rpolicy` |-> `rpolicy`, `unit` |-> `unit`] entry_create_size_ok_from_raw) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  gen_tac >> disch_tac >>
  qpat_assum `!vi. raw_variant fmp vi vs ==> _` (drule_then strip_assume_tac) >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  metis_tac[deploy_raw_reachable_create_size_exempt_mods]
QED

Theorem deploy_entry_create_size_inputs[local]:
  !fin policy tops runtime_bc rpolicy dunit dout prog prog' cplan am tx es vs.
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    deploy_phases policy tops (assemble prog, runtime_bc)
      (rpolicy, dunit, dout, prog, cplan) /\
    deploy_source_ok tops am tx /\
    deploy_dalloca_form_occurs expr_create_root tops /\
    deploy_state_rel tops (assemble prog') am tx es /\
    vs = opt_deploy_entry_state_own prog prog' cplan tops es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    (!obs. deploy_storage_ok tops am tx (MAP SND (call_trace es)) obs) /\
    (!obs. ~deploy_gas_source_exempt tops
      (load_contract (SOME (MAP SND (call_trace es))) obs am tx [(NONE,tops)] [])) ==>
    ?D fmp.
    o1PipelineCorrect$o1_pipeline rpolicy dunit = SOME dout /\
    o1_source_unit_ok dunit /\ unit_entry_no_params dunit /\
    unit_defs_reach_uses dunit /\ unit_fmp_unsealed dunit /\
    dead_wf D /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    code_layout_valid vs /\ fmp_variant_room (SOME fmp) dout.po_unit.cu_context vs /\
    (!vi. raw_variant fmp vi vs ==>
      o1_pre_walk_inv D dunit.cu_context vi /\
      mem_inv (\ctx fn i s. inst_dload_in_section i s /\
        s.vs_code = vi.vs_code /\ s.vs_data_section = vi.vs_data_section)
        dunit.cu_context vi /\
      ~vi.vs_call_ctx.cc_static /\
      (?obs fuel.
        exit_result (run_context fuel dunit.cu_context vi) /\
        create_size_exit_ok dunit.cu_context
          (load_contract (SOME vi.vs_outcomes) obs am tx [(NONE,tops)] [])
          (run_context fuel dunit.cu_context vi)) /\
      (!obs. ~deploy_gas_source_exempt_mods [(NONE,tops)]
        (load_contract (SOME vi.vs_outcomes) obs am tx [(NONE,tops)] [])))
Proof
  rpt gen_tac >> strip_tac >>
  drule_all deploy_unit_o1_shape_ok >> strip_tac >>
  drule_all deploy_unit_defs_reach_uses >> strip_tac >>
  `o1PipelineCorrect$o1_pipeline rpolicy dunit = SOME dout /\
   generate_context_plan dout.po_unit.cu_context = SOME cplan /\
   lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit` by
    fs[deploy_phases_def] >>
  drule_all run_venom_pipeline_output_shape >> strip_tac >>
  drule create_size_raw_unit_wf >> strip_tac >>
  `vs.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
   vs.vs_alloca_next = imm_len tops /\ vs.vs_fmp = vs.vs_initial_fmp /\
   vs.vs_outcomes = MAP SND (call_trace es) /\ o1_initial_state_ok vs /\
   ~vs.vs_call_ctx.cc_static` by
    (simp[opt_deploy_entry_state_own_def, opt_entry_state_own_def,
          entry_venom_state_def, init_venom_state_def, o1_initial_state_ok_def] >>
     fs[deploy_state_rel_def]) >>
  `code_layout_valid vs` by
    (drule_all deploy_raw_entry_code_layout >> simp[code_layout_valid_def]) >>
  qspecl_then [`policy`, `tops`, `runtime_bc`, `rpolicy`, `dunit`, `dout`,
               `prog`, `prog'`, `cplan`, `es`] mp_tac deploy_raw_fmp_exists >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `fmp` strip_assume_tac) >>
  `w2n (opt_deploy_entry_state_own prog prog' cplan tops es).vs_initial_fmp <= w2n fmp` by
    fs[fmp_variant_room_def] >>
  `w2n vs.vs_initial_fmp <= w2n fmp` by
    gvs[fmp_variant_room_def, wordsTheory.w2n_n2w] >>
  `lowering_context_ok dunit.cu_context` by metis_tac[deploy_unit_context_ok] >>
  `!obs. deploy_storage_ok tops am tx vs.vs_outcomes obs` by simp[] >>
  `(!obs. ~deploy_source_exempt tops
      (load_contract (SOME vs.vs_outcomes) obs am tx [(NONE,tops)] [])) /\
   (!obs. load_contract (SOME vs.vs_outcomes) obs am tx [(NONE,tops)] [] <>
      INR (Error (RuntimeError "create initcode too large")))` by
    fs[deploy_gas_source_exempt_def] >>
  qspecl_then [`fin`, `policy`, `tops`, `runtime_bc`, `rpolicy`, `dunit`,
               `dout`, `prog`, `prog'`, `cplan`, `am`, `tx`, `es`, `fmp`]
    mp_tac deploy_unit_execution_correct_selected_raw_fmp >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `shadow_ctx` assume_tac) >>
  qabbrev_tac `D = <|d_stor := K (K UNIV); d_trans := K (K UNIV);
                     d_imm := K UNIV; d_ret := K UNIV|>` >>
  `dead_wf D` by simp[Abbr `D`, dead_wf_def] >>
  `!vi. raw_variant fmp vi vs ==>
      o1_pre_walk_inv D dunit.cu_context vi /\
      mem_inv (\ctx fn i s. inst_dload_in_section i s /\
        s.vs_code = vi.vs_code /\ s.vs_data_section = vi.vs_data_section)
        dunit.cu_context vi` by
    (gen_tac >> strip_tac >>
     qspecl_then [`fin`, `policy`, `tops`, `runtime_bc`, `rpolicy`, `dunit`,
                  `dout`, `prog`, `prog'`, `cplan`, `am`, `tx`, `es`, `vs`, `vi`, `fmp`]
       mp_tac deploy_gas_raw_variant_facts >>
     impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE fs[])) >>
     strip_tac >> simp[] >>
     `mem_inv raw_mem_ok dunit.cu_context vi` by
       (qpat_x_assum `raw_unit_memory_ok _ _` mp_tac >>
        simp[raw_unit_memory_ok_def, mem_inv_def, raw_mem_ok_def]) >>
     irule o1_source_pre_walk_inv >>
     simp[o1_src_inv_def, taint_within_def, Abbr `D`] >>
     metis_tac[source_fmp_free]) >>
  `!vi. raw_variant fmp vi vs ==>
        ~vi.vs_call_ctx.cc_static /\
        (?obs fuel.
           exit_result (run_context fuel dunit.cu_context vi) /\
           create_size_exit_ok dunit.cu_context
             (load_contract (SOME vi.vs_outcomes) obs am tx [(NONE,tops)] [])
             (run_context fuel dunit.cu_context vi)) /\
        (!obs. ~deploy_gas_source_exempt tops
          (load_contract (SOME vi.vs_outcomes) obs am tx [(NONE,tops)] []))` by
    (gen_tac >> disch_tac >>
     `vi.vs_outcomes = vs.vs_outcomes /\ ~vi.vs_call_ctx.cc_static` by
       metis_tac[raw_variant_outcomes, raw_variant_call_ctx] >>
     `?marks. deploy_unit_execution_correct_at marks tops runtime_bc am tx dunit vi` by
       (simp[deploy_unit_execution_correct_at_with] >>
        qpat_assum `!v. raw_variant _ v _ ==> _` (qspec_then `vi` mp_tac) >>
        impl_tac >- fs[] >> metis_tac[]) >>
     qspecl_then [`marks`, `tops`, `runtime_bc`, `am`, `tx`, `dunit`, `vi`, `[]`]
       mp_tac deploy_unit_create_size_run >>
     REWRITE_TAC [APPEND_NIL] >>
     impl_tac
     >- (qpat_assum `vi.vs_outcomes = vs.vs_outcomes`
           (fn outcomes => PURE_REWRITE_TAC [outcomes]) >>
         rpt conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
     disch_then (qx_choose_then `fuel` strip_assume_tac) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac
     >- (qexistsl_tac [`gas_explicit marks vi.vs_gas_readings`,`fuel`] >>
         asm_rewrite_tac[]) >>
     metis_tac[]) >>
  qexistsl_tac [`D`,`fmp`] >>
  asm_rewrite_tac[deploy_gas_source_exempt_mods_singleton] >> metis_tac[]
QED

Theorem deploy_entry_reachable_create_size_ok:
  !fin policy tops runtime_bc rpolicy dunit dout prog prog' cplan am tx es vs.
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    deploy_phases policy tops (assemble prog, runtime_bc)
      (rpolicy, dunit, dout, prog, cplan) /\
    deploy_source_ok tops am tx /\
    deploy_dalloca_form_occurs expr_create_root tops /\
    deploy_state_rel tops (assemble prog') am tx es /\
    vs = opt_deploy_entry_state_own prog prog' cplan tops es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    (!obs. deploy_storage_ok tops am tx (MAP SND (call_trace es)) obs) /\
    (!obs. ~deploy_gas_source_exempt tops
      (load_contract (SOME (MAP SND (call_trace es))) obs am tx [(NONE,tops)] [])) ==>
    mem_inv (\ctx fn inst s. inst_create_size_ok inst s)
      dout.po_unit.cu_context vs
Proof
  metis_tac[deploy_entry_create_size_inputs, deploy_entry_reachable_create_size_ok_mods]
QED

Theorem deploy_create_halt_exempt_size:
  !vs es tx am cplan dout dunit runtime_bc tops policy prog' prog rpolicy fin.
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    deploy_phases policy tops (assemble prog,runtime_bc)
      (rpolicy,dunit,dout,prog,cplan) /\ deploy_source_ok tops am tx /\
    deploy_state_rel tops (assemble prog') am tx es /\
    vs = opt_deploy_entry_state_own prog prog' cplan tops es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    (!obs. deploy_storage_ok tops am tx (MAP SND (call_trace es)) obs) /\
    (!obs.
       ~deploy_gas_source_exempt tops
         (load_contract (SOME (MAP SND (call_trace es))) obs am tx
            [(NONE,tops)] [])) ==>
    !eom fn s.
      MEM fn dout.po_unit.cu_context.ctx_functions /\
      create_halt_exempt
        (\fn' i u.
           lowered_mem_fact eom dout.po_unit.cu_context fn' i u /\
           ((?pre supply entry stage gs f j u.
               run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages
                 dunit (init_ir_supply dunit) = SOME (pre,supply) /\
               pre.cu_context.ctx_entry = SOME entry /\
               stage 0 =
               (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
               (!k. k < LENGTH o1_fn_passes ==>
                    ctx_pass_stage rpolicy (EL k o1_fn_passes)
                      (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
               (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
               (!k. k <= LENGTH o1_fn_passes ==>
                    EVERY (o1_fn_row k) (stage k).ctx_functions) /\
               stage (LENGTH o1_fn_passes) = dout.po_unit.cu_context /\
               raw_reachable (vs with vs_gas_readings := gs) (stage 7) f j u /\
               MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u) \/
            inst_create_size_ok i u)) fn s ==>
      create_halt_exempt
        (\fn' i u.
           lowered_mem_fact eom dout.po_unit.cu_context fn' i u /\
           inst_create_size_ok i u) fn s
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit /\
   o1PipelineCorrect$o1_pipeline rpolicy dunit = SOME dout` by
    fs[deploy_phases_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qmatch_asmsub_abbrev_tac
    `create_halt_exempt
      (\f i u. lowered_mem_fact eom dout.po_unit.cu_context f i u /\
        (oversized \/ inst_create_size_ok i u)) fn s` >>
  reverse (Cases_on `deploy_dalloca_form_occurs expr_create_root tops`)
  >-
    (qspecl_then [`tops`, `am`, `tx`, `rpolicy`, `runtime_bc`, `dunit`] mp_tac
       lower_vyper_deploy_unit_no_create >>
     impl_tac >- simp[] >> disch_tac >>
     metis_tac[source_opcode_absence_no_create_exempt]) >>
  `~oversized` suffices_by
    (strip_tac >> qpat_x_assum `create_halt_exempt _ fn s` mp_tac >> asm_simp_tac bool_ss []) >>
  qunabbrev_tac `oversized` >> strip_tac >>
  qspecl_then [`fin`, `policy`, `tops`, `runtime_bc`, `rpolicy`, `dunit`, `dout`,
    `prog`, `prog'`, `cplan`, `am`, `tx`, `es`, `vs`] mp_tac
    deploy_entry_create_size_inputs >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`D`, `fmp`] (map_every assume_tac o CONJUNCTS)) >>
  `!vi. raw_variant fmp vi vs ==>
    o1_pre_walk_inv D dunit.cu_context vi /\
    mem_inv (\ctx fn i s. inst_dload_in_section i s /\
      s.vs_code = vi.vs_code /\ s.vs_data_section = vi.vs_data_section)
      dunit.cu_context vi` by (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  drule_all oversized_create_from_variant >>
  disch_then (qx_choosel_then [`vi`, `f0`, `i0`, `s0`] strip_assume_tac) >>
  qpat_assum `!vi. raw_variant fmp vi vs ==> _ /\ _ /\ ~vi.vs_call_ctx.cc_static /\ _`
    (drule_then strip_assume_tac) >>
  metis_tac[deploy_raw_reachable_create_size_exempt_mods]
QED

(* e2e_deploy_correctness's hypotheses.  The constructor run's finite
   storage guard depends on the run's GAS observations, so it is stated at
   the new gas for every list of them, as is the exemption premise, the
   deploy counterpart of the call's.  S6b takes the all-dead set: each gas
   variant of the entry state has its own observed horizon, and no common
   finite one exists.  S4 takes its input state before the dead set, which
   is then the dead set at that state's own horizon, so the source's
   result relation carries over to the compiled unit. *)
Triviality deploy_excuse_frame_outcome:
  fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
  generate_context_plan unit.cu_context = SOME cpl /\
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit /\
  codegen_context_obligations (\_ _ _ _. F) unit.cu_context cpl /\
  codegen_asm_entry_rel_reloc (lo_reloc prog prog') cpl prog vs0
    (entry_asm_state vs0 es0) /\
  code_labels_agree prog (lo_reloc prog prog') /\
  env = asm_data_env prog' vs0.vs_code /\
  (!l. MEM (AsmDataHeader l) prog ==> l IN FDOM env) /\
  asm_data_env_lo_ok (lo_reloc prog prog') prog env vs0.vs_code /\
  focus_s7_symbolic_context_own T unit prog /\
  asm_static_wf prog /\ asm_static_wf prog' /\ asm_frame_prog_ok prog' /\
  asm_frame_rel prog' vs0.vs_data_section es0 (entry_asm_state vs0 es0) es0 /\
  run_call es0 = SOME (r,ghost) /\
  joint_trace vs0 unit.cu_context q0 evs qs qlast /\ j0 <= LENGTH evs /\
  EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
  (!i stk PG G tn fn inst s oms om hs h.
     i < j0 /\ EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
     ~in_revert_forward fn s /\
     focus_s7_symbolic_guard_own (lo_reloc prog prog') cpl fn inst s) /\
  lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
  EVERY inst_wf bb.bb_instructions /\ ~s0.vs_call_ctx.cc_static /\
  vs0.vs_requests = [] /\ LENGTH vs0.vs_outcomes = LENGTH (call_requests es0) /\
  create_halt_run (\fn i v. decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v)
    fn0 bb j {} s0 ==>
  ?exc out lgs. frame_outcome es0 r ghost (SOME exc) out lgs
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `E = entry_asm_state vs0 es0` >>
  `E.as_pc = 0 /\ E.as_code = vs0.vs_code` by simp[Abbr `E`, entry_asm_state_def] >>
  `asm_data_env_lo_ok (SND (compute_label_offsets prog')) prog' env E.as_code` by
    simp[asm_data_env_lo_ok_canonical, asm_data_env_ok_asm_data_env] >>
  `EVERY wf_function unit.cu_context.ctx_functions` by
    fs[codegen_context_obligations_def, stackPlanGenTheory.codegen_ready_def, stackPlanGenTheory.codegen_ready_fn_def, EVERY_MEM] >>
  `joint_config_reachable vs0 unit.cu_context
    (JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0)` by
    (qpat_assum `EL j0 _ = _` (SUBST1_TAC o SYM) >>
     irule joint_trace_reachable_at >> metis_tac[]) >>
  mp_tac (Q.INST [`unit` |-> `unit`, `vs0` |-> `vs0`, `q0` |-> `q0`,
      `evs` |-> `evs`, `qs` |-> `qs`, `qlast` |-> `qlast`, `prog` |-> `prog`,
      `rpolicy` |-> `rpolicy`, `cpl` |-> `cpl`, `es0` |-> `es0`, `env` |-> `env`]
    (Q.SPECL [`T`, `lo_reloc prog prog'`, `vs0.vs_code`, `j0`]
      normal_frame_symbolic_trace_prefix_own)) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[Abbr `E`]]) >>
  disch_then (qx_choosel_then [`prefix_len`, `ast`, `ss`] strip_assume_tac) >>
  qpat_assum `EL j0 _ = _` (fn th =>
    qpat_x_assum `normal_frame_symbolic_plan_own _ _ _ _ _ _ _ _ _ _ _ _ _`
      (assume_tac o REWRITE_RULE [th])) >>
  rule_assum_tac (REWRITE_RULE [sym_steps_mode_def]) >>
  qspecl_then [
    `rpolicy`, `unit`, `cpl`, `prog`, `lo_reloc prog prog'`, `env`, `vs0`, `es0`,
    `stk0`, `PG0`, `G0`, `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`,
    `ast`, `ss`, `bb`, `j`, `LENGTH s0.vs_outcomes`, `[]`] mp_tac create_window_general >>
  impl_tac >- simp[Abbr `E`, venom_state_fupdcanon] >>
  disch_then (strip_assume_tac o CONJUNCT1) >>
  Cases_on `LENGTH
    (FILTER (\i. i.inst_opcode = GAS)
      (TAKE (j - s0.vs_inst_idx) (DROP s0.vs_inst_idx bb.bb_instructions))) <=
    LENGTH s0.vs_gas_readings`
  >- (
    first_x_assum (drule_then (qx_choosel_then [`h`, `RQ`, `SZ`, `rq`, `RD`] strip_assume_tac)) >>
    qspecl_then [
      `rq`, `RD`, `SZ`, `RQ`, `j`, `\fn i v. decode_read_at fn i v \/ source_memory_reads_disjoint cpl i v`,
      `bb`, `es0`, `h0`, `hs0`, `om0`, `oms0`, `s0`, `inst0`, `fn0`, `tn0`, `G0`, `PG0`,
      `stk0`, `j0`, `qlast`, `qs`, `evs`, `q0`, `vs0`, `unit.cu_context`] mp_tac
      create_halt_request_count >>
    impl_tac >- fs[venom_state_fupdcanon] >> disch_then assume_tac >>
    match_mp_tac (Q.SPECL [`rq`, `SZ`, `RD`, `RQ`, `E`, `prog'`,
                           `ghost`, `r`, `es0`] call_correct_excuse_close) >>
    conj_tac >-
      (qspecl_then [`ghost`, `r`, `h`, `rq`, `RD`, `SZ`, `RQ`, `es0`,
         `vs0.vs_data_section`, `env`, `E`, `prog'`, `prog`, `rpolicy`, `fin`]
         match_mp_tac accepted_finalizer_read_trace_general_exit >>
       asm_rewrite_tac[] >>
       irule asm_own_read_trace_prepend >>
       qexistsl_tac [`prefix_len`, `ss`] >>
  qpat_x_assum `env = asm_data_env _ _` SUBST_ALL_TAC >>
       qpat_assum `asm_own_read_trace _ _ _ _ _ h ss` mp_tac >>
       fs[Abbr `E`]) >>
    simp[]) >>
  first_x_assum (drule_then (qx_choosel_then [`h`, `RQ`] strip_assume_tac)) >>
  qspecl_then [`ghost`, `r`, `h`, `RQ`, `es0`, `vs0.vs_data_section`, `env`, `E`,
    `prog'`, `prog`, `rpolicy`, `fin`] match_mp_tac call_excuse_close_unmet_count >>
  asm_rewrite_tac[] >> rpt gen_tac >>
  irule asm_own_read_trace_prepend >>
  qexistsl_tac [`prefix_len`, `ss`] >>
  qpat_x_assum `env = asm_data_env _ _` SUBST_ALL_TAC >>
  fs[Abbr `E`]
QED

Theorem deploy_excuse_gas_bounded_output:
  !fuel es tx am cplan dout dunit runtime_bc tops policy prog' prog rpolicy
      fin.
    fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
    deploy_phases policy tops (assemble prog,runtime_bc)
      (rpolicy,dunit,dout,prog,cplan) /\ supported_program tops /\
    supported_program_deploy tops /\ deploy_typing_ok tops am tx /\
    deploy_state_rel tops (assemble prog') am tx es ==>
    ?g. !g' vs_in.
      g <= g' /\ LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64 /\
      (!gs.
         deploy_storage_ok tops am tx
           (MAP SND (call_trace (add_frame_gas g' es))) gs) /\
      (!obs.
         ~deploy_gas_source_exempt tops
           (load_contract (SOME (MAP SND (call_trace (add_frame_gas g' es))))
              obs am tx [(NONE,tops)] [])) /\
      terminates (run_context fuel dunit.cu_context vs_in) /\
      (?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
         max_live_eom dout.po_unit.cu_context = SOME eom /\
         joint_trace
           (opt_deploy_entry_state_own prog prog' cplan tops
              (add_frame_gas g' es)) dout.po_unit.cu_context q0 evs qs qlast /\
         j0 <= LENGTH evs /\
         EL j0 (q0::qs) =
         JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
         (!i stk PG G tn fn inst s oms om hs h.
            i < j0 /\
            EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
            lowered_mem_fact eom dout.po_unit.cu_context fn inst s /\
            inst_create_size_ok inst s) /\
         ~lowered_mem_fact eom dout.po_unit.cu_context fn0 inst0 s0 /\
         create_halt_exempt
           (\fn' i u.
              lowered_mem_fact eom dout.po_unit.cu_context fn' i u /\
              ((?pre supply entry stage gs f j u.
                  run_pipeline_stages rpolicy
                    o1_pipeline_spec.ps_pre_walk_stages dunit
                    (init_ir_supply dunit) = SOME (pre,supply) /\
                  pre.cu_context.ctx_entry = SOME entry /\
                  stage 0 =
                  (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).
                  cu_context /\
                  (!k. k < LENGTH o1_fn_passes ==>
                       ctx_pass_stage rpolicy (EL k o1_fn_passes)
                         (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
                  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
                  (!k. k <= LENGTH o1_fn_passes ==>
                       EVERY (o1_fn_row k) (stage k).ctx_functions) /\
                  stage (LENGTH o1_fn_passes) = dout.po_unit.cu_context /\
                  raw_reachable
                    (opt_deploy_entry_state_own prog prog' cplan tops
                       (add_frame_gas g' es) with vs_gas_readings := gs)
                    (stage 7) f j u /\ MEM j.inst_opcode [CREATE; CREATE2] /\
                  ~inst_create_size_ok j u) \/ inst_create_size_ok i u)) fn0 s0) /\
      (!n. terminates (run_context n dunit.cu_context vs_in) ==>
           ?u. run_context n dunit.cu_context vs_in = Abort ExHalt_abort u) /\
      (!fuel.
         terminates (run_context fuel dunit.cu_context vs_in) ==>
         terminates
           (run_context (cfg_norm_fuel dout.po_unit.cu_context fuel)
              dout.po_unit.cu_context
              (opt_deploy_entry_state_own prog prog' cplan tops
                 (add_frame_gas g' es)))) ==>
      ?lgs out exc0 ghost r.
        (!s op r s'.
           frame_inst_at (shadow_head (add_frame_gas g' es)) s op /\
           step_inst op s = (r,s') /\ LENGTH s'.contexts = LENGTH s.contexts ==>
           r <> INR (SOME OutOfGas) /\
           code_deposit_cost * max_code_size <= frame_gas_left s') /\
        run_call (shadow_head (add_frame_gas g' es)) = SOME (r,ghost) /\
        frame_outcome (shadow_head (add_frame_gas g' es)) r ghost (SOME exc0)
          out lgs
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `deploy_source_ok tops am tx` by simp[deploy_source_ok_def] >>
  drule_all deploy_unit_o1_shape_ok >> strip_tac >>
  drule_all deploy_unit_defs_reach_uses >> strip_tac >>
  `o1PipelineCorrect$o1_pipeline rpolicy dunit = SOME dout /\
   codegen_assembly rpolicy dout.po_unit = SOME prog /\
   generate_context_plan dout.po_unit.cu_context = SOME cplan /\
   lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit` by
    fs[deploy_phases_def] >>
  drule_all lower_vyper_deploy_unit_sym_src_ok_own >> strip_tac >>
  `unit_shape_ok dout.po_unit` by
    metis_tac[run_venom_pipeline_output_shape, o1_ctx_shape_unit_shape_ok] >>
  `assemble prog' <> []` by metis_tac[finalized_assembly_nonempty] >>
  qspecl_then [`fin`, `rpolicy`, `dout.po_unit`, `cplan`, `prog`,
               `cfg_norm_fuel dout.po_unit.cu_context fuel`, `prog'`,
               `code_deposit_cost * max_code_size`] mp_tac excuse_surplus >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `g` assume_tac) >>
  qexists_tac `g` >> rpt gen_tac >>
  qabbrev_tac `eg = add_frame_gas g' es` >>
  qabbrev_tac `vs = opt_deploy_entry_state_own prog prog' cplan tops eg` >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
                  max_live_eom _ = SOME eom /\ _`
    (qx_choosel_then [`eom`, `q0`, `evs`, `qs`, `qlast`, `j0`, `stk0`, `PG0`,
      `G0`, `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`]
      (map_every assume_tac o CONJUNCTS)) >>
  `deploy_state_rel tops (assemble prog') am tx eg` by
    (simp[Abbr `eg`] >> irule deploy_state_rel_add_frame_gas >> simp[]) >>
  `wf_state es` by fs[deploy_state_rel_def] >>
  qabbrev_tac `es0 = shadow_head eg` >>
  `es0 = add_frame_gas g' (shadow_head es)` by
    simp[Abbr `es0`, Abbr `eg`, shadow_head_add_frame_gas] >>
  `wf_state (shadow_head es) /\ g' <= frame_gas_left es0` by
    (simp[shadow_head_wf_state] >> irule wf_state_frame_gas_left >>
     simp[shadow_head_wf_state]) >>
  `terminates (run_context (cfg_norm_fuel dout.po_unit.cu_context fuel)
     dout.po_unit.cu_context vs)` by
    (qpat_assum `!n. terminates (run_context n _ vs_in) ==> terminates _`
      (qspec_then `fuel` (drule_then ACCEPT_TAC))) >>
  `vs.vs_outcomes = MAP SND (call_trace eg) /\ vs.vs_requests = [] /\
   vs.vs_alloca_next = imm_len tops` by
    simp[Abbr `vs`, opt_deploy_entry_state_own_def, opt_entry_state_own_def,
         entry_venom_state_def, venomStateTheory.init_venom_state_def] >>
  `LENGTH vs.vs_outcomes = LENGTH (call_requests es0)` by
    (qpat_assum `Abbrev (es0 = _)`
       (PURE_REWRITE_TAC o single o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_assum `vs.vs_outcomes = _` (PURE_REWRITE_TAC o single) >>
     `eg.contexts <> []` by fs[deploy_state_rel_def] >>
     drule_then (fn th => simp[call_requests_def, call_trace_def, th]) shadow_head_frame_obs) >>
  `code_layout_valid vs` by
    (mp_tac (Q.INST [`es` |-> `eg`] deploy_raw_entry_code_layout) >>
     impl_tac >- asm_rewrite_tac[] >>
     simp[code_layout_valid_def, Abbr `vs`]) >>
  `o1_run_state_ok vs` by
    (simp[Abbr `vs`, o1_run_state_ok_def, o1_initial_state_ok_def,
          opt_deploy_entry_state_own_def, opt_entry_state_own_def, entry_venom_state_def,
          venomStateTheory.init_venom_state_def] >>
     gvs[deploy_state_rel_def]) >>
  `vs.vs_code = assemble prog' ++ vs.vs_data_section /\
   codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs (entry_asm_state vs es0) /\
   asm_frame_rel prog' vs.vs_data_section es0 (entry_asm_state vs es0) es0` by
    (qspecl_then [`tops`, `prog`, `prog'`, `am`, `tx`, `eg`, `cplan`]
       mp_tac opt_deploy_asm_rels_own >> simp[Abbr `vs`, Abbr `es0`]) >>
  qspecl_then [`rpolicy`, `dunit`, `dout`, `prog`, `cplan`, `fin`, `prog'`,
               `vs`, `es0`] mp_tac request_cut_codegen_setup >>
  impl_tac >- asm_rewrite_tac[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `asm_static_wf prog'` by metis_tac[finalizer_prefix_static] >>
  `EVERY wf_function dout.po_unit.cu_context.ctx_functions` by
    fs[codegen_context_obligations_def, stackPlanGenTheory.codegen_ready_def, stackPlanGenTheory.codegen_ready_fn_def, EVERY_MEM] >>
  `raw_reachable vs dout.po_unit.cu_context fn0 inst0 s0` by
    (drule_all joint_trace_reachable_at >> simp[] >> metis_tac[joint_config_raw]) >>
  `MEM fn0 dout.po_unit.cu_context.ctx_functions` by metis_tac[raw_reachable_members] >>
  qspecl_then [`vs`, `eg`, `tx`, `am`, `cplan`, `dout`, `dunit`, `runtime_bc`,
               `tops`, `policy`, `prog'`, `prog`, `rpolicy`, `fin`]
    mp_tac deploy_create_halt_exempt_size >>
  impl_tac >- simp[Abbr `vs`] >>
  disch_then (qspecl_then [`eom`, `fn0`, `s0`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `LENGTH vs.vs_data_section < dimword (:256) DIV 2` by
    (irule data_section_length_bound >> conj_tac >- fs[o1_run_state_ok_def] >>
     qexists_tac `assemble prog'` >> simp[]) >>
  qspecl_then [`policy`, `tops`, `runtime_bc`, `rpolicy`, `dunit`, `dout`,
               `prog`, `prog'`, `cplan`, `eg`] mp_tac deploy_raw_fmp_exists >>
  impl_tac >- simp[] >> disch_then (qx_choose_then `fmp` strip_assume_tac) >>
  `fmp_variant_room (SOME fmp) dout.po_unit.cu_context vs` by fs[Abbr `vs`] >>
  `w2n vs.vs_initial_fmp <= w2n fmp` by fs[fmp_variant_room_def] >>
  qabbrev_tac `D = <| d_stor := K (K UNIV); d_trans := K (K UNIV);
                        d_imm := K UNIV; d_ret := K UNIV |>` >>
  `dead_wf D` by simp[Abbr `D`, dead_wf_def] >>
  `code_end_offset_ok
     (\ctx fn inst s. raw_reachable vs ctx fn inst s /\ ~in_static_abort_prefix fn s)
     dout.po_unit.cu_context` by
    (qspecl_then [`D`, `imm_len tops`, `rpolicy`, `dunit`, `dout`, `vs`, `fmp`]
       mp_tac o1_pipeline_code_end_offset_ok_static_abort >>
     impl_tac >- (fs[o1_run_state_ok_def] >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
     disch_then (qx_choose_then `vi` (map_every assume_tac o CONJUNCTS)) >>
     qspecl_then [`fin`, `policy`, `tops`, `runtime_bc`, `rpolicy`, `dunit`,
                  `dout`, `prog`, `prog'`, `cplan`, `am`, `tx`, `eg`, `vs`, `vi`,
                  `fmp`] mp_tac deploy_gas_raw_variant_facts >>
     impl_tac >- fs[o1_run_state_ok_def, deploy_gas_source_exempt_def, Abbr `vs`] >>
     strip_tac >>
     qpat_x_assum `_ ==> code_end_offset_ok _ _ /\ _` mp_tac >>
     simp[Abbr `D`, taint_within_def]) >>
  qspecl_then [
    `h0`, `hs0`, `om0`, `oms0`, `inst0`, `fn0`, `tn0`, `G0`, `PG0`, `stk0`,
    `qlast`, `evs`, `eom`, `s0`, `qs`, `q0`, `j0`, `prog'`, `prog`, `vs`,
    `cplan`, `dout.po_unit`] mp_tac excuse_surplus_premises_from_excuse >>
  impl_tac >-
    (asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
     `i <= LENGTH evs` by decide_tac >>
     `raw_reachable vs dout.po_unit.cu_context fn1 inst1 s1` by
       (drule_all joint_trace_reachable_at >> simp[] >> metis_tac[joint_config_raw]) >>
     fs[code_end_offset_ok_def] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`j`, `bb`] (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `env = asm_data_env prog' vs.vs_code` >>
  `!s op r s'. frame_inst_at es0 s op /\ step_inst op s = (r,s') /\
     LENGTH s'.contexts = LENGTH s.contexts ==>
     r <> INR (SOME OutOfGas) /\ code_deposit_cost * max_code_size <= frame_gas_left s'` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!g' es h0 hs0 om0 oms0 inst0 tn0 G0 PG0 stk0 j0 qlast qs evs q0
                     j bb fn0 s0 env vs0 s op r s'. _`
       (qspecl_then [`g'`, `shadow_head es`, `h0`, `hs0`, `om0`, `oms0`,
          `inst0`, `tn0`, `G0`, `PG0`, `stk0`, `j0`, `qlast`, `qs`, `evs`,
          `q0`, `j`, `bb`, `fn0`, `s0`, `env`, `vs`, `s`, `op`, `r`, `s'`] mp_tac) >>
     qpat_assum `es0 = add_frame_gas _ _` (rewrite_tac o single o GSYM) >>
     impl_tac >-
       (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
          simp[Abbr `env`, add_frame_gas_wf_state]]) >> simp[]) >>
  Cases_on `run_call es0` >- fs[run_call_eq_tr] >>
  rename1 `run_call _ = SOME run_result` >> PairCases_on `run_result` >>
  `EVERY inst_wf bb.bb_instructions` by
    (fs[codegen_context_obligations_def, stackPlanGenTheory.codegen_ready_def, stackPlanGenTheory.codegen_ready_fn_def,
        fn_inst_wf_def, EVERY_MEM] >>
     metis_tac[lookup_block_MEM]) >>
  `~s0.vs_call_ctx.cc_static` by
    metis_tac[o1_run_state_ok_def, dftGasInvOracleFrameTheory.raw_reachable_call_ctx] >>
  mp_tac (Q.INST [`unit` |-> `dout.po_unit`, `cpl` |-> `cplan`,
    `vs0` |-> `vs`, `r` |-> `run_result0`, `ghost` |-> `run_result1`]
    deploy_excuse_frame_outcome) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[Abbr `env`]]) >>
  disch_then (qx_choosel_then [`exc0`, `out`, `lgs`] assume_tac) >>
  qexistsl_tac [`lgs`, `out`, `exc0`, `run_result1`, `run_result0`] >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, REFL_TAC]
QED

Theorem e2e_deploy_gas_sufficient_identity:
  !policy tops deploy_bc runtime_bc am tx es.
    compile_vyper (K SOME) policy tops = SOME (deploy_bc, runtime_bc) /\
    supported_program tops /\ supported_program_deploy tops /\
    deploy_typing_ok tops am tx /\
    deploy_state_rel tops deploy_bc am tx es /\
    ~(?t. runtime_bc = 0xEFw :: t)
    ==>
    ?g. !g'.
      g <= g' /\
      LENGTH (call_trace (add_frame_gas g' es)) < 2 ** 64 /\
      (!gs. deploy_storage_ok tops am tx
              (MAP SND (call_trace (add_frame_gas g' es))) gs) /\
      (!obs. ~deploy_gas_source_exempt tops
         (load_contract (SOME (MAP SND (call_trace (add_frame_gas g' es))))
            obs am tx [(NONE, tops)] []))
      ==>
      ?r es'.
        run_call (add_frame_gas g' es) = SOME (r, es') /\
        (frame_raises (add_frame_gas g' es) OutOfGas ==>
         max_code_size < LENGTH runtime_bc + imm_len tops)
Proof
  rpt strip_tac >>
  drule compile_vyper_deploy_phases >> strip_tac >>
  `deploy_source_ok tops am tx` by simp[deploy_source_ok_def] >>
  drule_all deploy_unit_o1_shape_ok >> strip_tac >>
  drule_all deploy_unit_defs_reach_uses >> strip_tac >>
  `o1PipelineCorrect$o1_pipeline rpolicy dunit = SOME dout /\
   codegen_assembly rpolicy dout.po_unit = SOME prog /\
   generate_context_plan dout.po_unit.cu_context = SOME cplan` by
    fs[deploy_phases_def] >>
  drule_all run_venom_pipeline_output_shape >> strip_tac >>
  (* S1b-d, S6b and S7g-d, at bounds that hold for every creation frame *)
  (* S1b-d: one fuel for every run that ends; each variant's run ends on its
     exit arm (below) *)
  `lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit` by
    fs[deploy_phases_def] >>
  `lowering_context_ok dunit.cu_context` by metis_tac[deploy_unit_context_ok] >>
  qspecl_then [`tops`, `rpolicy`, `runtime_bc`, `dunit`, `am`, `tx`]
    mp_tac deploy_unit_fns_fuel_stable >>
  impl_tac >- simp[] >> strip_tac >>
  drule_all run_context_uniform_fuel >>
  disch_then (qx_choose_then `fuel` assume_tac) >>
  qspecl_then [`imm_len tops`, `rpolicy`, `dunit`, `dout`, `cplan`, `fuel`]
    mp_tac run_venom_pipeline_run_bounded_static_abort >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`fuel'`, `M`] assume_tac) >>
  qspecl_then [`policy`, `tops`, `deploy_bc`, `runtime_bc`, `rpolicy`, `dunit`,
               `dout`, `prog`, `cplan`, `fuel'`, `M`] mp_tac
    (INST_TYPE [alpha |-> ``:256``] deploy_frame_gas_sufficient) >>
  impl_tac >- fs[] >> disch_then (qx_choose_then `g` assume_tac) >>
  `K SOME IN accepted_finalizers` by simp[accepted_finalizers_def] >>
  `deploy_bc = assemble prog` by fs[deploy_phases_def] >>
  qpat_x_assum `deploy_bc = _` SUBST_ALL_TAC >>
  qspecl_then [`fuel`, `es`, `tx`, `am`, `cplan`, `dout`, `dunit`, `runtime_bc`,
               `tops`, `policy`, `prog`, `prog`, `rpolicy`, `K SOME`]
    mp_tac deploy_excuse_gas_bounded_output >>
  impl_tac >- fs[] >> disch_then (qx_choose_then `gexc` assume_tac) >>
  qexists_tac `MAX g gexc` >> rpt strip_tac >>
  `g <= g' /\ gexc <= g'` by fs[MAX_LE] >>
  (* the creation frame at the new gas *)
  `deploy_state_rel tops (assemble prog) am tx (add_frame_gas g' es)` by
    (irule deploy_state_rel_add_frame_gas >> fs[]) >>
  `wf_state es` by fs[deploy_state_rel_def] >>
  qpat_x_assum `deploy_state_rel _ _ _ _ es` kall_tac >>
  drule_all deploy_initcode_half_bounded >> strip_tac >>
  drule_all deploy_entry_state_ok >> strip_tac >>
  qabbrev_tac `vs = deploy_entry_state prog cplan tops (add_frame_gas g' es)` >>
  `vs.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
   vs.vs_outcomes = MAP SND (call_trace (add_frame_gas g' es))` by
    simp[Abbr`vs`, deploy_entry_state_def, entry_venom_state_def] >>
  `K SOME <> asm_opt_finalizer` by
    (strip_tac >>
     qpat_x_assum `K SOME = asm_opt_finalizer`
       (fn th => mp_tac (Q.AP_THM
         (Q.AP_THM th `rpolicy with rpol_final_assembly := FAP_Optimize`)
         `[AsmOp "STOP"; AsmOp "STOP"]`)) >>
     EVAL_TAC) >>
  `opt_deploy_entry_state prog prog cplan tops (add_frame_gas g' es) = vs` by
    (simp[Abbr `vs`] >> irule opt_deploy_entry_state_identity >> metis_tac[]) >>
  `tx with code := vs.vs_code = tx` by
    (qspecl_then [`tops`, `am`, `tx`, `prog`, `cplan`, `add_frame_gas g' es`]
       mp_tac deploy_txp_identity >> simp[]) >>
  `mem_inv (\ctx fn inst s. inst_create_size_ok inst s)
      dout.po_unit.cu_context vs` by
    (Cases_on `deploy_dalloca_form_occurs expr_create_root tops`
     >- (qspecl_then [`K SOME`, `policy`, `tops`, `runtime_bc`, `rpolicy`,
                      `dunit`, `dout`, `prog`, `prog`, `cplan`, `am`, `tx`,
                      `add_frame_gas g' es`, `vs`]
           mp_tac deploy_entry_reachable_create_size_ok >>
         fs[Abbr `vs`, opt_deploy_entry_state_own_identity]) >>
     drule_all deploy_entry_create_size_ok >> simp[]) >>
  qabbrev_tac `Du = <| d_stor := K (K UNIV); d_trans := K (K UNIV);
                       d_imm := K UNIV; d_ret := K UNIV |>` >>
  `dead_wf Du` by simp[Abbr`Du`, dead_wf_def] >>
  `vs = opt_deploy_entry_state_own prog prog cplan tops (add_frame_gas g' es)` by
    metis_tac[opt_deploy_entry_state_own_identity] >>
  `vs.vs_alloca_next = imm_len tops` by
    simp[Abbr `vs`, deploy_entry_state_def, opt_deploy_entry_state_own_def,
         opt_entry_state_own_def, entry_venom_state_def] >>
  qspecl_then [`policy`, `tops`, `runtime_bc`, `rpolicy`, `dunit`, `dout`,
               `prog`, `prog`, `cplan`, `add_frame_gas g' es`] mp_tac
    deploy_raw_fmp_exists >>
  impl_tac >- fs[] >> disch_then (qx_choose_then `fmp` strip_assume_tac) >>
  `fmp_variant_room (SOME fmp) dout.po_unit.cu_context vs` by
    (qpat_assum `vs = opt_deploy_entry_state_own _ _ _ _ _` SUBST1_TAC >>
     FIRST_ASSUM ACCEPT_TAC) >>
  `w2n vs.vs_initial_fmp <= w2n fmp` by fs[fmp_variant_room_def] >>
  `cplan.cp_initial_fmp MOD dimword (:256) <= w2n fmp` by
    (qpat_assum `w2n vs.vs_initial_fmp <= w2n fmp` mp_tac >>
     qpat_assum `vs.vs_initial_fmp = _`
       (fn th => PURE_REWRITE_TAC [th, wordsTheory.w2n_n2w]) >>
     simp[]) >>
  `!vi. raw_variant fmp vi vs ==>
      ?(H : (bool # bytes32 # type_value) list # num list) obs efuel.
        raw_unit_memory_ok dunit.cu_context vi /\
        ptr_discipline (imm_len tops) dunit.cu_context vi /\
        taint_within (deploy_dead H tops runtime_bc am tx) dunit.cu_context vi /\
        mem_inv dload_offset_ok dunit.cu_context vi /\
        mem_inv dload_headroom_ok dunit.cu_context vi /\
        mem_inv (\c f inst s. inst_dload_in_section inst s /\
                             s.vs_code = vi.vs_code /\
                             s.vs_data_section = vi.vs_data_section)
          dunit.cu_context vi /\
        deploy_venom_result_rel H tops runtime_bc tx
          (load_contract (SOME vs.vs_outcomes) obs am tx [(NONE,tops)] [])
          (run_context efuel dunit.cu_context vi)` by
    (gen_tac >> strip_tac >>
     qspecl_then [`K SOME`, `policy`, `tops`, `runtime_bc`, `rpolicy`,
                  `dunit`, `dout`, `prog`, `prog`, `cplan`, `am`, `tx`,
                  `add_frame_gas g' es`, `vs`, `vi`, `fmp`]
       mp_tac deploy_gas_raw_variant_facts >>
     impl_tac >-
       fs[deploy_gas_source_exempt_def, o1_run_state_ok_def,
          wordsTheory.w2n_n2w] >>
     metis_tac[]) >>
  (* S4's input state, picked before its dead set *)
  `ALOOKUP am.sources tx.target = NONE` by fs[deploy_state_rel_def] >>
  `!obs. ~deploy_source_exempt tops
     (load_contract (SOME vs.vs_outcomes) obs am tx [(NONE,tops)] [])` by
    fs[deploy_gas_source_exempt_def] >>
  `!vi. raw_variant fmp vi vs ==> terminates (run_context fuel dunit.cu_context vi)` by
    (gen_tac >> strip_tac >>
     qpat_assum `!vi. raw_variant _ vi vs ==> _` (drule_then strip_assume_tac) >>
     qpat_x_assum `!s f. terminates _ ==> _` irule >>
     metis_tac[deploy_venom_result_rel_terminates]) >>
  qpat_x_assum `!D vs fmp. _ ==> venom_run_bounded _ _ _ _ \/ _`
    (qspecl_then [`Du`, `vs`, `fmp`] mp_tac) >>
  impl_tac >-
    (fs[o1_run_state_ok_def] >> gen_tac >> strip_tac >>
     qpat_assum `!vi. raw_variant _ vi vs ==> ?H obs efuel. _`
       (qspec_then `vs_in` mp_tac) >>
     impl_tac >- fs[] >> strip_tac >>
     simp[Abbr `Du`, taint_within_def]) >>
  disch_then (DISJ_CASES_THEN2 assume_tac
    (qx_choose_then `vexc` (map_every assume_tac o CONJUNCTS))) >|
  [qspecl_then [`tx`, `am`, `runtime_bc`, `fmp`, `tops`, `vs`, `dout`, `dunit`, `rpolicy`]
     mp_tac deploy_gas_optimized_result >>
   impl_tac >-
     (rpt (conj_tac >- FIRST_ASSUM ACCEPT_TAC) >>
      conj_tac >-
        (gen_tac >> strip_tac >>
         qpat_assum `!vi. raw_variant _ vi vs ==> ?H obs efuel. _`
           (drule_then (qx_choosel_then [`H`, `obs`, `efuel`]
             (map_every assume_tac o CONJUNCTS))) >>
         qexistsl_tac [`H`, `obs`, `efuel`] >>
         rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
      rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
   disch_then (qx_choose_then `vexc`
     (CONJUNCTS_THEN2 assume_tac (DISJ_CASES_THEN2
       (qx_choosel_then [`H`, `gobs`, `vfuel`]
         (map_every assume_tac o CONJUNCTS))
       (map_every assume_tac o CONJUNCTS)))) >|
   [
      drule_all o1_pipeline_memory_obligations_raw >> strip_tac >>
      drule_all o1_pipeline_codegen_obligations >> strip_tac >>
      qpat_x_assum `!g' am tx es Inv. _`
        (qspecl_then [`g'`, `am`, `tx`, `es`, `raw_reachable vs`] mp_tac) >>
      impl_tac
      >- (fs[Abbr `vs`] >>
          qexistsl_tac [`H`,
            `load_contract (SOME (deploy_entry_state prog cplan tops (add_frame_gas g' es)).vs_outcomes)
               gobs am tx [(NONE, tops)] []`, `vfuel`] >>
          metis_tac[]) >>
      simp[]
   , ALL_TAC], ALL_TAC] >>
  (`terminates (run_context fuel dunit.cu_context vexc)` by
     (qpat_assum `!vi. raw_variant _ vi vs ==> terminates _` (drule_then ACCEPT_TAC)) >>
   qpat_x_assum `!g' vs_in. _` (qspecl_then [`g'`, `vexc`] mp_tac) >>
   impl_tac >-
     (qpat_assum `vs = opt_deploy_entry_state_own _ _ _ _ _`
        (PURE_REWRITE_TAC o single o GSYM) >>
      rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
   disch_then (qx_choosel_then [`lgs`, `out`, `exc0`, `ghost`, `r`]
     (map_every assume_tac o CONJUNCTS)) >>
   `?ctxt rb rest. (add_frame_gas g' es).contexts = (ctxt,rb)::rest /\
     ctxt.msgParams.outputTo = Code tx.target /\ wf_state (add_frame_gas g' es)` by
     fs[deploy_state_rel_def] >>
   match_mp_tac (Q.INST [
     `es` |-> `add_frame_gas g' es`, `target` |-> `tx.target`, `ctxt` |-> `ctxt`,
     `rb` |-> `rb`, `rest` |-> `rest`, `r` |-> `r`, `ghost` |-> `ghost`,
     `exc` |-> `SOME exc0`, `out` |-> `out`, `lgs` |-> `lgs`]
     deploy_frame_gas_tail_bounded_output) >>
   rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]])
QED

Theorem call_gas_static_lowered_inv:
  !H tops ret am tx fuel unit out vs_in vs marks tail.
    tx.is_static /\
    (!rest.
      FST (call_external (SOME vs_in.vs_outcomes)
        (gas_explicit marks vs_in.vs_gas_readings ++ rest) am tx) <>
      INR (Error (RuntimeError "msg.gas: no gas reading"))) /\
    ~gas_source_exempt tops tx
      (call_external (SOME vs_in.vs_outcomes)
        (gas_explicit marks vs_in.vs_gas_readings ++ tail) am tx) /\
    external_call_result_rel H tops ret tx
      (call_external (SOME vs_in.vs_outcomes)
        (gas_explicit marks vs_in.vs_gas_readings ++ tail) am tx)
      (run_context fuel unit.cu_context vs_in) /\
    terminates (run_context fuel unit.cu_context vs_in) /\
    (o1_lowered_inv out.po_unit.cu_context vs \/
     (!n. terminates (run_context n unit.cu_context vs_in) ==>
       ?u. run_context n unit.cu_context vs_in = Abort ExHalt_abort u)) ==>
    o1_lowered_inv out.po_unit.cu_context vs
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!n. terminates _ ==> _` (qspec_then `fuel` mp_tac) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!rest. FST _ <> _` (qspec_then `tail` assume_tac) >>
  gvs[] >> metis_tac[call_static_abort_gas_source_exempt]
QED
