Theory o2CallHeadlinesScratch
Ancestors
  o2StaticHeadlineStatements o2IdleFwdTop o2GasTopLinkScratch
  o2CallSimLinkScratch[qualified,ignore_grammar]
  o2UntiedMaskResultScratch o2CompileEntry e2eModsDefs e2eDefs
  e2eCorrectness[qualified] compileUnit compileVyper asmOptimizer
  callTrace frameOutcome vfmExecution
  linkedCompilePhases linkedCallPremises linkedCallStorage guardSourceAlignment
  linkedCallEntry o2EntryProjection e2eProducers e2eComposition e2eEntry
  o2StartStatePlainScratch[qualified,ignore_grammar]
  linkedRawUnitShape linkedRuntimeDallocaWindows runtimePeakMemoryProof
  loweringBudgetAccountCodes o2DriverOwedRows callRawVariant
  exprSimHypsDefs loweringStateRelDefs vyperLoweringCorrect vyperContext
  vyperStorageFootprint vyperInterpreter vyperTypeContract
  gasSummary gasReadingsMaskScratch o2UntiedResult e2eO2Result
  sourceUnitExecutionMods o1PassContract o2PolicySpec
  codegen stackPlanGen words finite_map venomState venomCompilerTypes
  lowerDloadDefs venomExecSemantics
  linkedRuntimeDispatchedCertificate o2SourceCutClausesScratch[qualified,ignore_grammar]
  o2IdleFwdDriver[qualified,ignore_grammar] e2eO2StaticExit o2PipelineStatements
  venomCompilerWf staticWriteExit createSizeExit

val _ = Parse.hide "tops";

(* Share the premises of the static headline without moving its ML terms. *)
val headline_premises =
  o2StaticHeadlineStatementsTheory.vyper_call_correct_static_requests_mods_o2
  |> concl |> strip_forall |> snd |> dest_imp |> fst;

fun entry_certificate_tac cert =
  drule_all_then (qx_choose_then `shadow` assume_tac)
    (Q.INST [`tx` |-> `selected`] (SPEC_ALL cert)) >>
  qexists_tac `shadow` >> gen_tac >> disch_tac >>
  qpat_assum `!vs. calldata_dispatch_mods _ _ _ = _ /\ _ ==> _`
    (qspec_then `vs` mp_tac) >>
  impl_tac >- (qpat_assum `!vs. raw_variant fmp vs vs0 ==> _` (drule_then ACCEPT_TAC)) >>
  disch_then (qx_choose_then `marks` strip_assume_tac) >>
  qexists_tac `marks` >> simp[Abbr `ret`];

fun selected_call_link_tac link =
  mp_tac (Q.INST [`tx` |-> `selected`, `txp` |-> `selected`] (SPEC_ALL link)) >>
  impl_tac
  >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, first_assum (ACCEPT_TAC o SYM),
      qexists_tac `shadow_ctx` >> first_assum ACCEPT_TAC, simp[Abbr `ret`]]);

(* First O2 result. *)
Theorem vyper_call_correct_mods_o2:
  !fin policy mods exps deploy_bc runtime_bc am tx es H.
    ^headline_premises ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_resource_starved es r es' \/
       calldata_result_rel_mods_o2_untied_mask H mods exps am tx es r es')
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `calldata_dispatch_mods mods exps tx.calldata`
  >- (drule_all_then
        (qx_choosel_then [`r`, `es'`] (map_every assume_tac o CONJUNCTS))
        vyper_call_rejected_mods_o2_idle_fwd >>
      qexistsl_tac [`r`, `es'`] >>
      simp[calldata_result_rel_mods_o2_untied_mask_def]) >>
  rename1 `calldata_dispatch_mods _ _ _ = SOME entry` >>
  PairCases_on `entry` >>
  qspec_then `es` (qx_choosel_then [`r`, `es'`] assume_tac) run_call_total >>
  qexistsl_tac [`r`, `es'`] >> asm_rewrite_tac[] >>
  Cases_on `frame_resource_starved es r es'` >> simp[] >>
  simp[calldata_result_rel_mods_o2_untied_mask_def] >>
  qabbrev_tac `selected = tx with <|function_name := entry0; args := entry1|>` >>
  `source_typing_ok_mods mods exps am selected /\
   call_state_rel_mods mods exps runtime_bc am selected es` by
    simp[Abbr `selected`, call_premises_dispatch_invariant_mods] >>
  `!gobs. valid_horizon (initial_evaluation_context am.sources am.layouts selected NONE)
     (initial_state am []) H (source_storage_trace am selected (MAP SND (call_trace es)) gobs)` by
    (drule_all valid_horizon_for_dispatch_mods >>
     simp[Abbr `selected`]) >>
  `!gobs. call_storage_ok am selected (MAP SND (call_trace es)) gobs` by
    (gen_tac >> irule valid_horizon_call_storage_ok >> qexists_tac `H` >> simp[]) >>
  qpat_assum `compile_vyper_o2_mods _ _ _ _ = _`
    (strip_assume_tac o MATCH_MP compile_vyper_with_mods_success_phases o
     REWRITE_RULE [compile_vyper_o2_mods_def]) >>
  rename1 `lower_vyper_runtime_unit_mods _ _ rpolicy = SOME unit` >>
  rename1 `o2_unit_pipeline rpolicy unit = SOME out` >>
  qpat_assum `o2_unit_pipeline rpolicy unit = SOME out`
    (strip_assume_tac o MATCH_MP o2_unit_pipeline_success) >>
  qpat_assum `finalize_codegen fin rpolicy out.po_unit = SOME runtime_bc`
    (strip_assume_tac o MATCH_MP finalize_codegen_success_plan) >>
  `call_state_rel_mods mods exps (assemble prog') am selected es` by
    (qpat_assum `runtime_bc = _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  qpat_assum `call_state_rel_mods mods exps (assemble prog') am selected es`
    (strip_assume_tac o PURE_REWRITE_RULE [call_state_rel_mods_def]) >>
  drule_all_then strip_assume_tac source_typing_ok_runtime_ready_mods >>
  `exports_ok am.layouts selected.target mods exps` by fs[source_typing_ok_mods_def] >>
  qabbrev_tac `vs0 = opt_entry_state_own prog prog' cplan es` >>
  `vs0 = entry_venom_state prog' cplan es with vs_labels := n2w o_f lo_reloc prog prog'` by
    simp[Abbr `vs0`, opt_entry_state_own_def] >>
  `vs0 = entry_venom_state prog' cplan es with
         <|vs_labels := n2w o_f lo_reloc prog prog'; vs_alloca_next := 0|>` by
    simp[NoAsms, Abbr `vs0`, opt_entry_state_own_def,
         entry_venom_state_fresh, venom_state_component_equality] >>
  qspecl_then [`F`, `mods`, `exps`, `policy`, `rpolicy`, `runtime_bc`, `unit`,
    `am.layouts`, `selected.target`, `art`, `out`, `walk_pre`, `walk_supply`,
    `fin`, `runtime_bc`, `cplan`, `prog'`, `n2w o_f lo_reloc prog prog'`, `es`, `vs0`]
    mp_tac o2StartStatePlainScratchTheory.o2_start_state_fmp_plain >>
  impl_tac >- (PURE_REWRITE_TAC [COND_CLAUSES] >> asm_rewrite_tac[]) >>
  strip_tac >>
  `unit_alloca_budget unit.cu_context + 32 * ctx_dload_count unit.cu_context <= w2n fmp /\
   w2n fmp < 2 ** 254` by decide_tac >>
  `!pre supply. run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
      (init_ir_supply unit) = SOME (pre,supply) /\ ctx_has_dalloca pre.cu_context ==>
      unit_alloca_budget (reachable_ctx pre.cu_context) +
        32 * ctx_dload_count pre.cu_context <= w2n fmp` by
    (rpt strip_tac >> fs[] >> decide_tac) >>
  `initial_venom_state_rel_mods mods am selected vs0` by
    (simp[NoAsms, Abbr `vs0`] >> irule opt_entry_initial_venom_state_rel_mods >>
     qexists_tac `exps` >> first_assum ACCEPT_TAC) >>
  `selected with code := vs0.vs_code = selected` by
    (qpat_assum `initial_venom_state_rel_mods mods am selected vs0` mp_tac >>
     simp[NoAsms, initial_venom_state_rel_mods_def, venom_env_rel_def,
          call_txn_component_equality]) >>
  `vs0.vs_call_ctx.cc_calldata = tx.calldata` by
    (qpat_assum `initial_venom_state_rel_mods mods am selected vs0` mp_tac >>
     simp[NoAsms, initial_venom_state_rel_mods_def, venom_env_rel_def, call_ctx_rel_def,
          Abbr `selected`]) >>
  `vs0.vs_outcomes = MAP SND (call_trace es)` by
    simp[Abbr `vs0`, opt_entry_state_own_def, entry_venom_state_frame_fields] >>
  `outcomes_accounts_typed (SOME (MAP SND (call_trace es)))` by
    (qpat_assum `evm_state_ok es`
       (strip_assume_tac o PURE_REWRITE_RULE [evm_state_ok_def]) >>
     drule_all call_trace_outcomes_bounded >> simp[outcomes_accounts_typed_def]) >>
  drule_then strip_assume_tac lower_vyper_runtime_unit_raw_shape_mods >>
  `!fn. MEM fn unit.cu_context.ctx_functions ==>
     function_dalloca_windows
       (\chunk k. raw_call_dalloca_chunk chunk k \/ create_copy_dalloca_chunk chunk k \/
         create_blueprint_dalloca_chunk chunk k \/ inf_return_dalloca_chunk chunk k) fn` by
    (qpat_assum `source_typing_ok_mods mods exps am selected`
       (qx_choose_then `checked` (map_every assume_tac o CONJUNCTS) o
        REWRITE_RULE [source_typing_ok_mods_def]) >>
     mp_tac (Q.INST [`unit` |-> `unit`, `rp` |-> `rpolicy`,
        `layouts` |-> `am.layouts`, `addr` |-> `selected.target`, `art` |-> `checked`,
        `window` |-> `\chunk k. raw_call_dalloca_chunk chunk k \/
          create_copy_dalloca_chunk chunk k \/ create_blueprint_dalloca_chunk chunk k \/
          inf_return_dalloca_chunk chunk k`]
       (Q.INST_TYPE [`:'a` |-> `:160 word`]
         lower_vyper_runtime_unit_dalloca_windows_mods)) >> simp[]) >>
  qabbrev_tac `ret = external_return_type_mods mods exps selected.function_name` >>
  `!vs. raw_variant fmp vs vs0 ==>
     calldata_dispatch_mods mods exps vs.vs_call_ctx.cc_calldata =
       SOME (selected.function_name,selected.args) /\
     LENGTH vs.vs_call_ctx.cc_calldata < 2 ** 64 /\
     initial_venom_state_rel_mods mods am selected vs /\
     outcomes_accounts_typed (SOME vs.vs_outcomes) /\
     LENGTH vs.vs_outcomes < 2 ** 64 /\
     (ctx_has_dalloca unit.cu_context ==>
      !fn inst s. raw_reachable vs unit.cu_context fn inst s ==> dalloca_fmp_headroom inst s) /\
     (ctx_has_dalloca unit.cu_context ==>
      unit_alloca_budget unit.cu_context <= w2n vs.vs_initial_fmp /\
      w2n vs.vs_initial_fmp < 2 ** 254)` by
    (gen_tac >> disch_tac >>
     drule_then assume_tac raw_variant_call_ctx >>
     drule_then assume_tac raw_variant_outcomes >>
     `LENGTH vs.vs_call_ctx.cc_calldata < 2 ** 64` by
       (qpat_assum `vs0 = entry_venom_state _ _ _ with vs_labels := _` SUBST_ALL_TAC >>
        drule_all_then ACCEPT_TAC raw_variant_call_entry_calldata_bound_mods) >>
     `vs = vs0 with <|vs_fmp := fmp; vs_initial_fmp := fmp;
                       vs_gas_readings := vs.vs_gas_readings|>` by
       (qpat_assum `raw_variant fmp vs vs0` mp_tac >>
        simp[NoAsms, raw_variant_def, gas_variant_def, venom_state_component_equality] >>
        strip_tac >> metis_tac[]) >>
     `initial_venom_state_rel_mods mods am selected vs` by
       (qpat_assum `initial_venom_state_rel_mods mods am selected vs0` mp_tac >>
        qpat_assum `vs = _` SUBST1_TAC >>
        simp[NoAsms, initial_venom_state_rel_mods_def, venom_env_rel_def]) >>
     `vs.vs_initial_fmp = fmp` by
       (qpat_assum `vs = _` SUBST1_TAC >> simp[]) >>
     `account_code_lengths_ok vs.vs_accounts /\ ~vs.vs_halted /\
      vs.vs_fmp = vs.vs_initial_fmp` by
       fs[initial_venom_state_rel_mods_def, initial_account_codes_after_transfer] >>
     `LENGTH vs.vs_outcomes < 2 ** 64` by fs[] >>
     `outcomes_accounts_typed (SOME vs.vs_outcomes)` by
       (qpat_assum `vs.vs_outcomes = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
        qpat_assum `vs0.vs_outcomes = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
        first_assum ACCEPT_TAC) >>
     `w2n vs.vs_initial_fmp < 2 ** 254 /\
      unit_alloca_budget unit.cu_context <= w2n vs.vs_initial_fmp` by
       (qpat_assum `vs.vs_initial_fmp = _` (fn eq => PURE_REWRITE_TAC [eq]) >> decide_tac) >>
     `!fn inst s. raw_reachable vs unit.cu_context fn inst s ==> dalloca_fmp_headroom inst s` by
       (mp_tac (Q.INST [`ctx` |-> `unit.cu_context`, `vi` |-> `vs`]
         raw_headroom_from_dalloca_windows) >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
     qpat_x_assum `vs = _` (K ALL_TAC) >>
     qpat_x_assum `vs.vs_initial_fmp = _` (K ALL_TAC) >>
     rpt conj_tac
     >- (qpat_assum `vs.vs_call_ctx = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
         simp[Abbr `selected`]) >>
     simp[] >>
     disch_tac >> first_assum ACCEPT_TAC) >>
  irule o2GasTopLinkScratchTheory.call_result_rel_o2_untied_from_mask_readings_mods >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  Cases_on `selected.is_static`
  >- (`?shadow_ctx. !vs. raw_variant fmp vs vs0 ==> ?marks.
          source_unit_execution_correct_with_mods shadow_ctx marks mods exps ret am selected unit vs` by
        entry_certificate_tac linked_runtime_dispatched_readings_certificate >>
      `ALL_DISTINCT (FLAT (MAP fn_labels unit.cu_context.ctx_functions))` by
        (drule_then (mp_tac o cj 2) o2_driver_runs >> simp[unit_label_namespace_def]) >>
      selected_call_link_tac o2IdleFwdDriverTheory.o2_static_call_gas_link_idle_fwd >>
      disch_tac >> irule gas_readings_rel_imp_mask >>
      drule gas_readings_rel_mono >> disch_then irule >>
      qx_gen_tac `gs` >> BETA_TAC >> disch_tac >> disch_tac >>
      qpat_x_assum `call_storage_ok _ _ _ gs ==> _`
        (drule_then (qx_choosel_then [`vs`, `marks`, `tail`] (map_every assume_tac o CONJUNCTS))) >>
      Cases_on `!fuel inst reached.
        ~static_write_abort_at unit.cu_context (run_context fuel unit.cu_context vs) inst reached`
      >- (irule call_result_rel_at_mods_o2_implies_untied >>
          irule call_result_rel_at_mods_implies_o2 >> metis_tac[]) >>
      qpat_x_assum `~(!fuel inst reached. ~static_write_abort_at unit.cu_context
                                       (run_context fuel unit.cu_context vs) inst reached)`
        (qx_choosel_then [`fuel`, `inst`, `reached`] assume_tac o
         SIMP_RULE bool_ss [NOT_FORALL_THM]) >>
      qpat_assum `!fuel inst reached. static_write_abort_at _ (run_context fuel _ _) inst reached ==> _`
        (qspecl_then [`fuel`, `inst`, `reached`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qx_choosel_then [`fexc`, `fout`, `lgs`] assume_tac) >>
      drule_all_then strip_assume_tac raw_variant_outcomes >>
      mp_tac (REWRITE_RULE [lowered_static_write_exit_ok_stmt_mods_def]
        lowered_static_write_exit_ok_mods) >>
      disch_then (qspecl_then [`marks`, `mods`, `exps`, `ret`, `am`, `selected`,
        `rpolicy`, `unit`, `vs`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (mp_tac o REWRITE_RULE [static_write_exit_ok_def] o cj 1) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`fuel`, `inst`, `reached`, `tail`] mp_tac) >>
      impl_tac >- simp[] >> strip_tac >>
      qpat_assum `FST (call_external _ _ _ _) = _` (fn exit =>
        qpat_assum `vs.vs_outcomes = _` (fn outcomes =>
          qpat_assum `vs0.vs_outcomes = _` (fn entry =>
            assume_tac (PURE_REWRITE_RULE [outcomes, entry] exit)))) >>
      irule o2_static_freed_arm_consumer_untied >> metis_tac[]) >>
  `?shadow_ctx. !vs. raw_variant fmp vs vs0 ==> ?marks.
      o2SourceCutClausesScratch$source_unit_execution_correct_retaint T
        shadow_ctx marks mods exps ret am selected unit vs` by
    entry_certificate_tac o2SourceCutClausesScratchTheory.linked_runtime_certificate_at_T >>
  selected_call_link_tac o2CallSimLinkScratchTheory.o2_call_gas_link_idle_fwd >>
  disch_tac >> drule gas_readings_mask_rel_mono >> disch_then irule >>
  qx_gen_tac `gs` >> BETA_TAC >> disch_tac >> disch_tac >>
  qpat_x_assum `call_storage_ok _ _ _ gs ==> _`
    (drule_then (qx_choosel_then [`vs`, `marks`, `tail`] strip_assume_tac)) >>
  irule call_result_rel_at_mods_o2_implies_untied >>
  irule call_result_rel_at_mods_implies_o2 >>
  first_assum ACCEPT_TAC
QED

(* The one-module headline needs no sibling of its own: it is the instance
   at the one-module list. *)
Theorem vyper_call_correct_o2:
  !fin policy tops deploy_bc runtime_bc am tx es H.
    fin IN accepted_finalizers /\
    compile_vyper_with o2_unit_pipeline fin policy tops =
      SOME (deploy_bc, runtime_bc) /\
    source_typing_ok tops am tx /\
    call_state_rel tops runtime_bc am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    e2eCorrectness$storage_ok H am tx /\
    e2eCorrectness$call_within H tops am tx es ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_resource_starved es r es' \/
       calldata_result_rel_mods_o2_untied_mask H [(NONE, tops)] [] am tx es r es')
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`fin`, `policy`, `[(NONE,tops)]`, `[]`, `deploy_bc`,
    `runtime_bc`, `am`, `tx`, `es`, `H`] mp_tac vyper_call_correct_mods_o2 >>
  asm_simp_tac bool_ss [compile_vyper_o2_mods_def, compile_vyper_with_mods_singleton,
    source_typing_ok_mods_singleton, call_state_rel_mods_singleton,
    call_within_mods_singleton]
QED
