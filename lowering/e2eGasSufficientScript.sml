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
  createSizeExit e2eModsDefs e2eDeployModsDefs e2eDefs e2eProducers e2eEntry e2eOptEntry unitTransformDefs ctorDeployNoCreate
  stackPlanGen[qualified,ignore_grammar] loweringCreateSource
  contextRawReachable venomLayout ctorCallFreeExpr
  ptrDiscipline lowerDloadDefs e2eComposition sourceUnitExitSafe
  sourceUnitExecution sourceUnitCreateSizeRun exprSimHypsDefs
  entryCreateExit entryCreateReject o1CreateSizeTransport
  o1PipelineCorrect o1PipelineCompose o1PassContract contextCodegenRel
  o1StaticPipelineCorrect o1ComposeSupport runtimeLabelReadiness
  vyperLoweringCorrect loweringRuntimeCorrect loweringMemCorrect
  loweringShapeProps loweringShapeSource passSimulationDefs contextCodegenRel
  codegenCorrectness immutableCodeLayout frameOutcome frameGas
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
  createHaltDefs venomCompilerWf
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
  >- (qpat_x_assum `!tail. ~_` (qspec_then `[]` mp_tac) >> simp[])
  >- (qpat_x_assum `!tail. call_external_trace _ _ _ _ = _`
        (qspec_then `[]` assume_tac) >> fs[] >>
      drule vyperInterpreterTheory.call_external_trace_result >> strip_tac >>
      gvs[gas_source_exempt_def]) >>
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

Triviality source_opcode_absence_no_create_drop:
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
    inst.inst_opcode <> CREATE /\ inst.inst_opcode <> CREATE2) /\
  mem_inv (\ctx fn inst s. create_halt_exempt (M ctx) fn s \/ L ctx fn inst s)
    out.po_unit.cu_context vs ==>
  mem_inv (\ctx fn inst s. create_halt_exempt (M' ctx) fn s \/ L ctx fn inst s)
    out.po_unit.cu_context vs
Proof
  strip_tac >> irule create_halt_exempt_no_create_drop >>
  first_assum (irule_at Any) >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- (qspecl_then [`rpolicy`, `unit`, `out`, `CREATE`] mp_tac
        o1_pipeline_opcode_absence >>
      impl_tac >- (fs[] >> metis_tac[]) >> disch_then drule_all >> simp[]) >>
  qspecl_then [`rpolicy`, `unit`, `out`, `CREATE2`] mp_tac
    o1_pipeline_opcode_absence >>
  impl_tac >- (fs[] >> metis_tac[]) >> disch_then drule_all >> simp[]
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

Theorem call_site_mem_inv_size:
  !eom vs cplan out unit es tx am tops own prog' prog rpolicy fin.
    (fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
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
     !f vals.
       calldata_dispatch tops tx.calldata = SOME (f,vals) ==>
       (!obs.
          call_storage_ok am (tx with <|function_name := f; args := vals|>)
            (MAP SND (call_trace es)) obs) /\
       (!obs.
          ~gas_source_exempt tops
            (tx with <|function_name := f; args := vals|>)
            (call_external (SOME (MAP SND (call_trace es))) obs am
               (tx with <|function_name := f; args := vals|>))) /\
       LENGTH (call_trace es) < 2 ** 64) /\
    mem_inv
      (\ctx fn inst s.
         create_halt_exempt
           (\fn' i u.
              lowered_mem_fact eom ctx fn' i u /\
              ((?pre supply entry stage gs f j u.
                  run_pipeline_stages rpolicy
                    o1_pipeline_spec.ps_pre_walk_stages unit
                    (init_ir_supply unit) = SOME (pre,supply) /\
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
                  MEM j.inst_opcode [CREATE; CREATE2] /\
                  ~inst_create_size_ok j u) \/ inst_create_size_ok i u)) fn s \/
         lowered_mem_fact eom ctx fn inst s) out.po_unit.cu_context vs ==>
    mem_inv
      (\ctx fn inst s.
         create_halt_exempt
           (\fn' i u.
              lowered_mem_fact eom ctx fn' i u /\ inst_create_size_ok i u) fn s \/
         lowered_mem_fact eom ctx fn inst s) out.po_unit.cu_context vs
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qmatch_asmsub_abbrev_tac
    `mem_inv (\ctx fn inst s. create_halt_exempt
      (\f i u. lowered_mem_fact eom ctx f i u /\ (oversized \/ inst_create_size_ok i u)) fn s \/
      lowered_mem_fact eom ctx fn inst s) out.po_unit.cu_context vs` >>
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
     irule (BETA_RULE (Q.INST [`M'` |-> `\ctx fn i u.
       lowered_mem_fact eom ctx fn i u /\ inst_create_size_ok i u`,
       `L` |-> `lowered_mem_fact eom`] source_opcode_absence_no_create_drop)) >>
     conj_tac >- (qexistsl_tac [`rpolicy`, `unit`] >> conj_tac >> first_assum ACCEPT_TAC) >>
     qexists_tac `\ctx fn i u.
       lowered_mem_fact eom ctx fn i u /\ (oversized \/ inst_create_size_ok i u)` >>
     BETA_TAC >> first_assum ACCEPT_TAC) >>
  `~oversized` suffices_by
    (strip_tac >> qpat_x_assum `mem_inv _ _ _` mp_tac >> simp[]) >>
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
  rename1 `generate_context_plan out.po_unit.cu_context = SOME cplan` >>
  qpat_x_assum `runtime_bc = assemble _` SUBST_ALL_TAC >>
  `?art. check_contract F am.layouts tx.target [(NONE, tops)] = SOME art` by
    metis_tac[source_typing_ok_def] >>
  drule_all lower_vyper_runtime_unit_checked_source_shape >> strip_tac >>
  drule_all lower_vyper_runtime_unit_defs_reach_uses >> strip_tac >>
  drule_all run_venom_pipeline_output_shape >> strip_tac >>
  `source_deployment_rel tops am tx` by fs[call_state_rel_def, frame_fresh_def,
                                           frame_tx_rel_def, world_rel_def] >>
  `EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
   fixed_region_reserved 0 unit.cu_context` by
    (drule lower_vyper_runtime_unit_raw_defaults >>
     simp[fixed_region_reserved_def]) >>
  `reserved_intervals_wf unit.cu_context.ctx_global_reserved` by
    (drule lower_vyper_runtime_unit_global_reserved >>
     simp[staticLayoutDefsTheory.reserved_intervals_wf_def]) >>
  drule_all call_gas_uniform_fuel >>
  disch_then (qx_choose_then `fuel` assume_tac) >>
  qspecl_then [`0`, `rpolicy`, `unit`, `out`, `cplan`, `fuel`] mp_tac
    run_venom_pipeline_run_bounded_static_abort >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`fuel'`, `M`] assume_tac) >>
  qspecl_then [`rpolicy`, `out.po_unit`, `cplan`, `prog`, `fuel'`, `M`]
    mp_tac codegen_gas_sufficient >>
  impl_tac >- simp[] >> disch_then (qx_choose_then `g` assume_tac) >>
  qexists_tac `g` >> rpt strip_tac >>
  drule call_state_rel_add_frame_gas_raises >>
  disch_then (qspec_then `g'` (fn th => PURE_REWRITE_TAC [th])) >>
  (* Carry only the entry facts that survive the gas top-up. *)
  drule_all call_gas_entry_rel >>
  disch_then (qspecl_then [`cplan`, `g'`] strip_assume_tac) >>
  `outcomes_accounts_typed
      (SOME (MAP SND (call_trace (add_frame_gas g' es))))` by
    (`wf_state (add_frame_gas g' es) /\
      balance_bounded (2 ** 256 - 1) (add_frame_gas g' es) /\
      returndata_bounded (add_frame_gas g' es)` by
       (fs[call_state_rel_def, frame_fresh_def, frame_tx_rel_def, world_rel_def,
           evm_state_ok_def, add_frame_gas_bounded] >>
        irule add_frame_gas_wf_state >> simp[]) >>
     drule_all call_trace_outcomes_bounded >>
     simp[outcomes_accounts_typed_def, listTheory.EVERY_MEM]) >>
  `wf_state es` by fs[call_state_rel_def, frame_fresh_def, frame_tx_rel_def,
                      world_rel_def, evm_state_ok_def] >>
  qspecl_then [`prog`, `cplan`, `add_frame_gas g' es`] assume_tac
    entry_venom_state_o1_initial_state_ok >>
  qabbrev_tac `vs = entry_venom_state prog cplan (add_frame_gas g' es)` >>
  `vs.vs_outcomes = MAP SND (call_trace (add_frame_gas g' es)) /\
   vs.vs_initial_fmp = n2w cplan.cp_initial_fmp` by
    simp[Abbr`vs`, entry_venom_state_def] >>
  `o1_initial_state_ok vs /\ code_layout_valid vs` by fs[Abbr`vs`] >>
  `vs.vs_fmp = vs.vs_initial_fmp` by
    simp[Abbr`vs`, entry_venom_state_def] >>
  `K SOME <> asm_opt_finalizer` by
    (strip_tac >>
     qpat_x_assum `K SOME = asm_opt_finalizer`
       (fn th => mp_tac (Q.AP_THM
         (Q.AP_THM th `rpolicy with rpol_final_assembly := FAP_Optimize`)
         `[AsmOp "STOP"; AsmOp "STOP"]`)) >>
     EVAL_TAC) >>
  `mem_inv (\ctx fn inst s. inst_create_size_ok inst s)
      out.po_unit.cu_context vs` by
    (Cases_on `EXISTS (top_body_has expr_create_root) tops`
     >- (qspecl_then [`F`, `K SOME`, `tops`, `rpolicy`, `unit`, `out`,
                      `prog`, `prog`, `cplan`, `am`, `tx`,
                      `add_frame_gas g' es`, `vs`]
           mp_tac call_entry_reachable_create_size_ok >>
         impl_tac >- (simp[accepted_finalizers_def, Abbr `vs`] >>
                      metis_tac[opt_entry_state_identity_add_frame_gas]) >>
         simp[]) >>
     metis_tac[o1_runtime_unit_create_size_ok]) >>
  `!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
     ~MEM (Label "runtime_begin") inst.inst_operands` by
    metis_tac[lower_vyper_runtime_unit_no_runtime_begin] >>
  (* Each variant has its own storage horizon.  The gas bound needs only
     termination and memory bounds, so one all-dead mask serves them all. *)
  qabbrev_tac `D = <| d_stor := K (K UNIV); d_trans := K (K UNIV);
                      d_imm := K UNIV; d_ret := K UNIV |>` >>
  `dead_wf D` by simp[Abbr`D`, dead_wf_def] >>
  `!f vals. calldata_dispatch tops tx.calldata = SOME (f, vals) ==>
      (!obs. call_storage_ok am
         (tx with <| function_name := f; args := vals |>) vs.vs_outcomes obs) /\
      (!obs. ~gas_source_exempt tops
         (tx with <| function_name := f; args := vals |>)
         (call_external (SOME vs.vs_outcomes) obs am
            (tx with <| function_name := f; args := vals |>)))` by
    simp[] >>
  `outcomes_accounts_typed (SOME vs.vs_outcomes)` by simp[] >>
  `!f vals. calldata_dispatch tops tx.calldata = SOME (f, vals) ==>
     LENGTH vs.vs_outcomes < 2 ** 64 /\ LENGTH tx.calldata < 2 ** 64` by
    (rpt gen_tac >> strip_tac >> conj_tac
     >- (qpat_assum `!f vals. calldata_dispatch tops tx.calldata = SOME (f,vals) ==>
          _ /\ _ /\ LENGTH (call_trace (add_frame_gas _ _)) < _`
           (qspecl_then [`f`,`vals`] (fn branch =>
              qpat_assum `calldata_dispatch tops tx.calldata = SOME (f,vals)`
                (assume_tac o cj 3 o MATCH_MP branch))) >>
         fs[]) >>
     drule callDynamicMemoryTheory.call_state_rel_calldata_bound >> simp[]) >>
  mp_tac (Q.INST [`tops` |-> `tops`, `rpolicy` |-> `rpolicy`, `unit` |-> `unit`,
                   `out` |-> `out`, `cplan` |-> `cplan`, `prog` |-> `prog`,
                   `prog'` |-> `prog`, `es` |-> `add_frame_gas g' es`]
    raw_fmp_choice_own_room) >>
  PURE_REWRITE_TAC [opt_entry_state_own_identity] >>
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
        terminates (run_context fuel unit.cu_context vi) /\
        (tx.is_static ==>
         ~(!n. terminates (run_context n unit.cu_context vi) ==>
               ?u. run_context n unit.cu_context vi = Abort ExHalt_abort u))` by
    (gen_tac >> strip_tac >>
     qspecl_then [`tops`, `rpolicy`, `unit`, `am`, `tx`, `vs`, `vi`, `fuel`, `fmp`]
       mp_tac call_gas_raw_variant_facts >>
     impl_tac >- (simp[] >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
     simp[Abbr`D`, taint_within_def]) >>
  `venom_run_bounded fuel' M out.po_unit.cu_context vs` by
    (qpat_x_assum `!D vs fmp. _ ==> venom_run_bounded _ _ _ _`
       (qspecl_then [`D`, `vs`, `fmp`] mp_tac) >>
     impl_tac >- (simp[] >> metis_tac[]) >> simp[]) >>
  (* S4's input state, for the codegen obligations *)
  `o1_lowered_inv out.po_unit.cu_context vs` by
    (Cases_on `tx.is_static`
     >- (qspecl_then [`D`, `0`, `rpolicy`, `unit`, `out`, `vs`,
                      `fmp`] mp_tac
           run_venom_pipeline_correct_static_abort >>
         impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
         qpat_assum `!vi. raw_variant _ vi vs ==> _`
           (qspec_then `vs_in` mp_tac) >>
         impl_tac >- FIRST_ASSUM ACCEPT_TAC >> strip_tac >>
         qpat_x_assum `_ ==> ctx_sim _ _ _ _ _ /\ _` drule_all >>
         metis_tac[]) >>
     `o1_run_state_ok vs` by
       (qpat_x_assum `initial_venom_state_rel tops am tx vs` mp_tac >>
        simp[initial_venom_state_rel_def, venom_env_rel_def,
             loweringStateRelDefsTheory.call_ctx_rel_def, o1_run_state_ok_def]) >>
     qspecl_then [`D`, `0`, `rpolicy`, `unit`, `out`, `vs`,
                  `fmp`] mp_tac run_venom_pipeline_correct >>
     impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
     qpat_x_assum `_ ==> ctx_sim _ _ _ _ _ /\ _` mp_tac >>
     impl_tac >- metis_tac[] >> simp[]) >>
  drule_all o1_pipeline_memory_obligations_raw >> strip_tac >>
  drule_all o1_pipeline_codegen_obligations >> strip_tac >>
  qpat_x_assum `prog = _` kall_tac >>
  qpat_x_assum `!g' Inv vs es. _` irule >> simp[] >>
  qexistsl_tac [`raw_reachable vs`, `vs`] >> simp[]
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
  ?vs_in (H : (bool # bytes32 # type_value) list # num list) obs vfuel.
    raw_variant fmp vs_in vs /\
    ctx_sim (deploy_dead H tops runtime_bc am tx)
      dunit.cu_context dout.po_unit.cu_context vs_in vs /\
    o1_lowered_inv dout.po_unit.cu_context vs /\
    deploy_venom_result_rel H tops runtime_bc tx
      (load_contract (SOME vs.vs_outcomes) obs am tx [(NONE,tops)] [])
      (run_context vfuel dout.po_unit.cu_context vs)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qspecl_then [`imm_len tops`, `rpolicy`, `dunit`, `dout`, `vs`, `fmp`]
    mp_tac run_venom_pipeline_correct_all_dead_revert_payload >>
  (impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC)) >>
  disch_then (qx_choose_then `vs_in` (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `!vi. raw_variant _ vi vs ==> _`
    (drule_then (qx_choosel_then [`H`, `obs`, `efuel`]
      (map_every assume_tac o CONJUNCTS))) >>
  qpat_assum `!D. dead_wf D ==> _`
    (qspec_then `deploy_dead H tops runtime_bc am tx` mp_tac) >>
  (impl_tac >- simp[deploy_dead_wf]) >>
  (impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC)) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `terminates (run_context efuel dunit.cu_context vs_in)` by
    (drule_then ACCEPT_TAC deploy_venom_result_rel_terminates) >>
  qpat_assum `ctx_sim (deploy_dead H tops runtime_bc am tx) _ _ vs_in vs`
    (qspec_then `efuel` (drule_then (qx_choose_then `vfuel` assume_tac)) o
     REWRITE_RULE [ctx_sim_def]) >>
  qexistsl_tac [`vs_in`, `H`, `obs`, `vfuel`] >>
  ntac 3 (conj_tac >- FIRST_ASSUM ACCEPT_TAC) >>
  qspecl_then [`H`, `tops`, `runtime_bc`, `am`, `tx`, `SOME vs.vs_outcomes`, `obs`,
               `load_contract (SOME vs.vs_outcomes) obs am tx [(NONE,tops)] []`,
               `run_context efuel dunit.cu_context vs_in`,
               `run_context vfuel dout.po_unit.cu_context vs`] MATCH_MP_TAC
    deploy_venom_result_rel_dead >>
  simp_tac bool_ss [] >>
  ntac 3 (conj_tac >- FIRST_ASSUM ACCEPT_TAC) >>
  conj_tac >- (qpat_assum `!obs. ~deploy_source_exempt _ _` (qspec_then `obs` ACCEPT_TAC)) >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  rpt strip_tac >>
  Cases_on `run_context vfuel dout.po_unit.cu_context vs` >>
  qpat_x_assum `dead_result_rel _ _ _` mp_tac >>
  simp[dead_result_rel_def] >>
  metis_tac[]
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

Theorem deploy_site_mem_inv_size:
  !eom vs es tx am cplan dout dunit runtime_bc tops policy prog' prog rpolicy
      fin.
    (fin IN accepted_finalizers /\ fin rpolicy prog = SOME prog' /\
     deploy_phases policy tops (assemble prog,runtime_bc)
       (rpolicy,dunit,dout,prog,cplan) /\ deploy_source_ok tops am tx /\
     deploy_state_rel tops (assemble prog') am tx es /\
     vs = opt_deploy_entry_state_own prog prog' cplan tops es /\
     LENGTH (call_trace es) < 2 ** 64 /\
     (!obs. deploy_storage_ok tops am tx (MAP SND (call_trace es)) obs) /\
     !obs.
       ~deploy_gas_source_exempt tops
         (load_contract (SOME (MAP SND (call_trace es))) obs am tx
            [(NONE,tops)] [])) /\
    mem_inv
      (\ctx fn inst s.
         create_halt_exempt
           (\fn' i u.
              lowered_mem_fact eom ctx fn' i u /\
              ((?pre supply entry stage gs f j u.
                  run_pipeline_stages rpolicy
                    o1_pipeline_spec.ps_pre_walk_stages dunit
                    (init_ir_supply dunit) = SOME (pre,supply) /\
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
                  MEM j.inst_opcode [CREATE; CREATE2] /\
                  ~inst_create_size_ok j u) \/ inst_create_size_ok i u)) fn s \/
         lowered_mem_fact eom ctx fn inst s) dout.po_unit.cu_context vs ==>
    mem_inv
      (\ctx fn inst s.
         create_halt_exempt
           (\fn' i u.
              lowered_mem_fact eom ctx fn' i u /\ inst_create_size_ok i u) fn s \/
         lowered_mem_fact eom ctx fn inst s) dout.po_unit.cu_context vs
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit /\
   o1PipelineCorrect$o1_pipeline rpolicy dunit = SOME dout` by
    fs[deploy_phases_def] >>
  qmatch_asmsub_abbrev_tac
    `mem_inv (\ctx fn inst s. create_halt_exempt
      (\f i u. lowered_mem_fact eom ctx f i u /\ (oversized \/ inst_create_size_ok i u)) fn s \/
      lowered_mem_fact eom ctx fn inst s) dout.po_unit.cu_context vs` >>
  reverse (Cases_on `deploy_dalloca_form_occurs expr_create_root tops`)
  >-
    (qspecl_then [`tops`, `am`, `tx`, `rpolicy`, `runtime_bc`, `dunit`] mp_tac
       lower_vyper_deploy_unit_no_create >>
     impl_tac >- simp[] >> disch_tac >>
     irule (BETA_RULE (Q.INST [`M'` |-> `\ctx fn i u.
       lowered_mem_fact eom ctx fn i u /\ inst_create_size_ok i u`,
       `L` |-> `lowered_mem_fact eom`] source_opcode_absence_no_create_drop)) >>
     conj_tac >- (qexistsl_tac [`rpolicy`, `dunit`] >> conj_tac >> first_assum ACCEPT_TAC) >>
     qexists_tac `\ctx fn i u.
       lowered_mem_fact eom ctx fn i u /\ (oversized \/ inst_create_size_ok i u)` >>
     BETA_TAC >> first_assum ACCEPT_TAC) >>
  `~oversized` suffices_by
    (strip_tac >> qpat_x_assum `mem_inv _ _ _` mp_tac >> simp[]) >>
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
    mp_tac run_venom_pipeline_run_bounded_raw >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`fuel'`, `M`] assume_tac) >>
  qspecl_then [`policy`, `tops`, `deploy_bc`, `runtime_bc`, `rpolicy`, `dunit`,
               `dout`, `prog`, `cplan`, `fuel'`, `M`] mp_tac
    (INST_TYPE [alpha |-> ``:256``] deploy_frame_gas_sufficient) >>
  impl_tac >- fs[] >> disch_then (qx_choose_then `g` assume_tac) >>
  qexists_tac `g` >> rpt strip_tac >>
  (* the creation frame at the new gas *)
  `deploy_state_rel tops deploy_bc am tx (add_frame_gas g' es)` by
    (irule deploy_state_rel_add_frame_gas >> fs[]) >>
  `wf_state es` by fs[deploy_state_rel_def] >>
  qpat_x_assum `deploy_state_rel _ _ _ _ es` kall_tac >>
  drule_all deploy_initcode_half_bounded >> strip_tac >>
  drule_all deploy_entry_state_ok >> strip_tac >>
  qabbrev_tac `vs = deploy_entry_state prog cplan tops (add_frame_gas g' es)` >>
  `vs.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
   vs.vs_outcomes = MAP SND (call_trace (add_frame_gas g' es))` by
    simp[Abbr`vs`, deploy_entry_state_def, entry_venom_state_def] >>
  `deploy_bc = assemble prog` by fs[deploy_phases_def] >>
  `K SOME IN accepted_finalizers` by simp[accepted_finalizers_def] >>
  `K SOME <> asm_opt_finalizer` by
    (strip_tac >>
     qpat_x_assum `K SOME = asm_opt_finalizer`
       (fn th => mp_tac (Q.AP_THM
         (Q.AP_THM th `rpolicy with rpol_final_assembly := FAP_Optimize`)
         `[AsmOp "STOP"; AsmOp "STOP"]`)) >>
     EVAL_TAC) >>
  `deploy_state_rel tops (assemble prog) am tx (add_frame_gas g' es)` by fs[] >>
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
  `venom_run_bounded fuel' M dout.po_unit.cu_context vs` by
    (qpat_x_assum `!D vs fmp. _ ==> venom_run_bounded _ _ _ _`
       (qspecl_then [`Du`, `vs`, `fmp`] mp_tac) >>
     impl_tac >- (simp[] >> gen_tac >> strip_tac >>
       qpat_assum `!vi. raw_variant _ vi vs ==> _`
         (qspec_then `vs_in` mp_tac) >>
       impl_tac >- metis_tac[] >> strip_tac >>
       `terminates (run_context fuel dunit.cu_context vs_in)` by
         (qpat_x_assum `!s f. terminates _ ==> _` irule >>
          metis_tac[deploy_venom_result_rel_terminates]) >>
       simp[Abbr `Du`, taint_within_def]) >> simp[]) >>
  (* S4's input state, picked before its dead set *)
  `ALOOKUP am.sources tx.target = NONE` by fs[deploy_state_rel_def] >>
  `!obs. ~deploy_source_exempt tops
     (load_contract (SOME vs.vs_outcomes) obs am tx [(NONE,tops)] [])` by
    fs[deploy_gas_source_exempt_def] >>
  drule_then (qspecl_then [`vs`, `tx`, `tops`, `runtime_bc`, `fmp`, `am`] mp_tac)
    deploy_gas_optimized_result >>
  (impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`vs_in`, `H`, `gobs`, `vfuel`]
    (map_every assume_tac o CONJUNCTS)) >>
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
