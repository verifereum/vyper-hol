(*
 * Scratch statements: the phases of an O2 compile, and the rejected-selector
 * arm of the first O2 top, vyper_call_correct_mods_o2
 * (o2StaticHeadlineStatements).  STATED, NOT PROVED.
 *)
Theory o2IdleFwdTop
Ancestors
  o2UntiedResult o2CompileEntry e2eModsDefs e2eDefs
  e2eCorrectness[qualified] compileUnit vyperCompiler asmOptimizer
  callTrace frameOutcome vfmExecution venomCompilerTypes venomPolicyTypes
  o2IdleFwdDriver o2IdleFwdSomeFuel o2OutputUnitScratch o2StartStatePlainScratch
  loweringBudgetAccountCodes runtimePeakMemoryProof linkedRuntimeDallocaWindows
  linkedRuntimeCalldataReject linkedUnitMemory ctorDeployMemoryFrontier
  o1PassContract o2PolicySpec o2UnitShapeDefs unitShapeDefs exprSimHypsDefs
  e2eEntry stackPlanGen unitMemInv unitTransformDefs lowerDloadDefs
  venomCompilerWf codegenEntryRel contextCodegenRel frameRel
  o2StaticHeadlineStatements contextPlanLayoutProps passSimulationDefs
  codegenTopsAtShapeScratch linkedCompilePhases o2EntryProjection

Libs o2IdleFwdDriverTermsLib

(* The phases of a successful O2 compile: compile_vyper_with_mods_success_phases
   (linkedCompilePhases) at compile_vyper_o2_mods.  The counts and room checks
   follow by o2_unit_pipeline_success. *)
Theorem compile_vyper_o2_mods_success_phases_idle_fwd:
  compile_vyper_o2_mods fin policy mods exps = SOME (deploy_bc,runtime_bc) ==>
  ?rpolicy runtime_unit runtime_out deploy_unit deploy_out.
    resolve_o1_policy policy = SOME rpolicy /\
    lower_vyper_runtime_unit_mods mods exps rpolicy = SOME runtime_unit /\
    run_venom_pipeline (K T) (K T) (K T) rpolicy
      o2_pipeline_spec runtime_unit = SOME runtime_out /\
    o2_unit_pipeline rpolicy runtime_unit = SOME runtime_out /\
    runtime_out.po_final_assembly = rpolicy.rpol_final_assembly /\
    finalize_codegen fin rpolicy runtime_out.po_unit = SOME runtime_bc /\
    lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bc = SOME deploy_unit /\
    o2_unit_pipeline rpolicy deploy_unit = SOME deploy_out /\
    deploy_out.po_final_assembly = rpolicy.rpol_final_assembly /\
    finalize_codegen fin rpolicy deploy_out.po_unit = SOME deploy_bc
Proof
  rw[compile_vyper_o2_mods_def] >>
  drule_then strip_assume_tac compile_vyper_with_mods_success_phases >>
  rename1 `lower_vyper_runtime_unit_mods _ _ _ = SOME runtime_unit` >>
  rename1 `o2_unit_pipeline rpolicy runtime_unit = SOME runtime_out` >>
  qpat_assum `o2_unit_pipeline rpolicy runtime_unit = SOME runtime_out`
    (assume_tac o cj 1 o MATCH_MP o2_unit_pipeline_success) >>
  qexistsl_tac [`rpolicy`, `runtime_unit`, `runtime_out`, `deploy_unit`, `deploy_out`] >>
  asm_rewrite_tac[]
QED

val rejected_inputs = ``
  fin IN accepted_finalizers /\
  compile_vyper_o2_mods fin policy mods exps = SOME (deploy_bc,runtime_bc) /\
  source_typing_ok_mods mods exps am tx /\
  call_state_rel_mods mods exps runtime_bc am tx es /\
  LENGTH (call_trace es) < 2 ** 64 /\
  calldata_dispatch_mods mods exps tx.calldata = NONE``;

val rejected_result = ``
  ?r es'. run_call es = SOME (r,es') /\
    (frame_resource_starved es r es' \/ frame_raises es Reverted /\
     ?lgs. frame_outcome es r es' (SOME Reverted) [] lgs)``;

fun rejected_runtime t =
  inst [alpha |-> ``:160 word``] t
  |> subst [``deploy:bool`` |-> ``F``,
            ``unit:compilation_unit`` |-> ``runtime_unit:compilation_unit``,
            ``out:pipeline_output`` |-> ``runtime_out:pipeline_output``,
            ``vs_out:venom_state`` |-> ``vs:venom_state``,
            ``vs_in:venom_state`` |-> ``vi:venom_state``,
            mk_var ("layouts", type_of ``(am:abstract_machine).layouts``) |-> ``(am:abstract_machine).layouts``,
            ``addr:160 word`` |-> ``(tx:call_txn).target``];

val rejected_driver_inputs =
  rhs (concl (SIMP_CONV bool_ss [] (rejected_runtime o2IdleFwdDriverTermsLib.full_driver_hyps)));

val rejected_raw_facts = ``
  ^rejected_driver_inputs /\
  source_deployment_rel_mods mods exps am tx /\
  initial_venom_state_rel_mods mods am tx vs /\
  outcomes_accounts_typed (SOME vs.vs_outcomes) /\
  vs.vs_call_ctx.cc_calldata = tx.calldata /\
  vs.vs_call_ctx.cc_static = tx.is_static /\
  LENGTH vs.vs_call_ctx.cc_calldata < 2 ** 64 /\
  raw_variant fmp vi vs /\
  w2n fmp < 2 ** 254 /\
  unit_alloca_budget runtime_unit.cu_context +
     32 * ctx_dload_count runtime_unit.cu_context <= w2n fmp /\
  mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
    s.vs_code = vi.vs_code /\ s.vs_data_section = vi.vs_data_section)
    runtime_unit.cu_context vi /\
  (?fuel u. run_context fuel runtime_unit.cu_context vi = Abort Revert_abort u /\
            u.vs_returndata = []) /\
  ((vs.vs_call_ctx.cc_static ==> static_write_free runtime_unit.cu_context vi) ==>
    (!fuel u. run_context fuel runtime_unit.cu_context vi = Abort Revert_abort u ==>
      ?fuel' u'. run_context fuel' runtime_out.po_unit.cu_context vs = Abort Revert_abort u' /\
                 u'.vs_returndata = u.vs_returndata) /\
    ^(rejected_runtime o2IdleFwdDriverTermsLib.memory_arm)) /\
  codegen_assembly rpolicy runtime_out.po_unit = SOME prog /\
  generate_context_plan runtime_out.po_unit.cu_context = SOME cplan /\
  unit_wf runtime_out.po_unit /\
  codegen_ready runtime_out.po_unit.cu_context /\
  fmp_lowered_context_wf runtime_out.po_unit.cu_context /\
  reachable_fcg_acyclic runtime_out.po_unit.cu_context (fcg_analyze runtime_out.po_unit.cu_context) /\
  unit_shape_ok_at ShapeO2 runtime_out.po_unit /\
  label_flow_own_ok_at ShapeO2 runtime_out.po_unit.cu_context /\
  sym_unit_static_ok_at ShapeO2 runtime_out.po_unit /\
  unit_data_refs_ok runtime_out.po_unit /\
  unit_data_label_refs runtime_out.po_unit = [] /\
  fin rpolicy prog = SOME prog' /\
  runtime_bc = assemble prog' /\
  assemble prog' <> [] /\
  vs.vs_initial_fmp = n2w cplan.cp_initial_fmp /\
  vs = opt_entry_state_own prog prog' cplan es /\
  vs.vs_code = assemble prog' ++ vs.vs_data_section /\
  codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog vs (entry_asm_state vs es) /\
  asm_frame_rel prog' vs.vs_data_section es (entry_asm_state vs es) es``;

Triviality idle_fwd_rejected_raw:
  ^(gen_all ``^rejected_inputs ==>
     ?rpolicy runtime_unit runtime_out art walk_pre walk_supply vs fmp vi D prog prog' cplan.
       ^rejected_raw_facts``)
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac compile_vyper_o2_mods_success_phases_idle_fwd >>
  qpat_assum `o2_unit_pipeline rpolicy runtime_unit = _`
    (strip_assume_tac o MATCH_MP o2EntryProjectionTheory.o2_unit_pipeline_success) >>
  qpat_assum `finalize_codegen fin rpolicy runtime_out.po_unit = _`
    (strip_assume_tac o MATCH_MP e2eProducersTheory.finalize_codegen_success_plan) >>
  `source_deployment_rel_mods mods exps am tx` by fs[call_state_rel_mods_def] >>
  drule_all_then strip_assume_tac linkedCallPremisesTheory.source_typing_ok_runtime_ready_mods >>
  `exports_ok am.layouts tx.target mods exps` by fs[source_typing_ok_mods_def] >>
  drule_all_then strip_assume_tac runtimeUnitShapeModsTheory.lower_vyper_runtime_unit_source_unit_ok_mods >>
  drule_then strip_assume_tac linkedRawUnitShapeTheory.lower_vyper_runtime_unit_raw_shape_mods >>
  drule_then assume_tac linkedRawUnitShapeTheory.lower_vyper_runtime_unit_global_reserved_mods >>
  qpat_assum `run_venom_pipeline _ _ _ _ _ runtime_unit = _`
    (strip_assume_tac o MATCH_MP venomPipelineDriverPropsTheory.run_venom_pipeline_success_boundary) >>
  drule_then assume_tac linkedOutputLayoutTheory.lower_vyper_runtime_unit_data_empty_mods >>
  drule_all_then assume_tac (SIMP_RULE bool_ss [] (Q.INST [`deploy` |-> `F`] o2_output_data_refs_ok)) >>
  `runtime_out.po_unit.cu_data_segment = []` by
    (mp_tac (Q.SPECL [`K T`,`K T`,`K T`,`rpolicy`,`o2_pipeline_spec`,`runtime_unit`,`runtime_out`]
       o1SymStaticDataTheory.run_venom_pipeline_bytes_only) >> simp[]) >>
  `unit_data_label_refs runtime_out.po_unit = []` by simp[venomCompilerWfTheory.unit_data_label_refs_def] >>
  drule_all_then assume_tac (SIMP_RULE bool_ss [] (Q.SPEC `F` o2_output_unit_shape_idle_fwd)) >>
  drule_all_then assume_tac (SIMP_RULE bool_ss [] (Q.SPEC `F` o2_output_label_flow_idle_fwd)) >>
  `!fn inst. MEM fn runtime_unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
     ~MEM (Label "runtime_begin") inst.inst_operands` by
    (rpt strip_tac >> drule_all (Q.INST [`source_checks` |-> `({"runtime_begin"},F)`]
       linkedRuntimeLabelReadinessTheory.lower_vyper_runtime_unit_label_checks_mods) >>
     simp[runtimeLabelInvariantTheory.source_inst_ok_def, listTheory.EVERY_MEM,
          runtimeLabelInvariantTheory.rb_operand_ok_for_def] >>
     qexists_tac `Label "runtime_begin"` >> simp[]) >>
  `(?fn inst. MEM fn runtime_unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
       MEM (Label "runtime_begin") inst.inst_operands) ==>
     EXISTS (\ds. ds.ds_label = "runtime_begin") runtime_unit.cu_data_segment` by metis_tac[] >>
  drule_all_then assume_tac (SIMP_RULE bool_ss [] (Q.SPEC `F` o2_output_sym_static_idle_fwd)) >>
  `assemble prog' <> []` by metis_tac[e2eCorrectnessTheory.finalized_assembly_nonempty] >>
  `call_state_rel_mods mods exps (assemble prog') am tx es` by fs[] >>
  mp_tac (Q.SPECL [`mods`,`exps`,`prog`,`prog'`,`am`,`tx`,`es`,`cplan`]
    linkedCallEntryTheory.opt_entry_asm_rels_own_mods) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qabbrev_tac `vs = opt_entry_state_own prog prog' cplan es` >>
  `code_layout_valid vs /\ unit_data_layout runtime_out.po_unit vs` by
    (simp[Abbr `vs`, e2eEntryTheory.opt_entry_state_own_def] >> conj_tac
     >- metis_tac[o2DriverOwedRowsTheory.o2_call_entry_code_layout_valid_mods, o2DriverOwedRowsTheory.lo_reloc_code_end]
     >> irule o2DriverOwedRowsTheory.o2_call_entry_data_layout_mods >> simp[] >> metis_tac[]) >>
  `o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
    vs.vs_initial_fmp = n2w cplan.cp_initial_fmp` by
    simp[Abbr `vs`, e2eEntryTheory.opt_entry_state_own_def,
         unitTransformDefsTheory.o1_initial_state_ok_def,
         SIMP_RULE bool_ss [codegenEntryRelTheory.initial_codegen_state_rel_def]
           e2eEntryTheory.entry_venom_state_fresh] >>
  `fixed_region_reserved 0 runtime_unit.cu_context /\
    reserved_intervals_wf runtime_unit.cu_context.ctx_global_reserved` by
    simp[ptrDisciplineTheory.fixed_region_reserved_def, staticLayoutDefsTheory.reserved_intervals_wf_def] >>
  `vs = (entry_venom_state prog' cplan es with
          <|vs_labels := n2w o_f lo_reloc prog prog'; vs_alloca_next := 0|>)` by
    simp[NoAsms, Abbr `vs`, e2eEntryTheory.opt_entry_state_own_def,
         e2eEntryTheory.entry_venom_state_fresh, venomStateTheory.venom_state_component_equality] >>
  drule_all_then strip_assume_tac
    (SIMP_RULE bool_ss [] (Q.SPEC `F` o2_start_state_fmp_plain)) >>
  `initial_venom_state_rel_mods mods am tx vs` by
    (simp[Abbr `vs`] >> metis_tac[linkedCallEntryTheory.opt_entry_initial_venom_state_rel_mods]) >>
  qpat_x_assum `!p l es. ?reserved fmp. _`
    (qspecl_then [`prog'`,`(n2w : num -> 256 word) o_f lo_reloc prog prog'`,`es`] mp_tac) >>
  qpat_assum `vs = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >> strip_tac >>
  `raw_variant vs.vs_initial_fmp vs vs` by
    simp[o1PassContractTheory.raw_variant_def, o1PassContractTheory.gas_variant_def,
         venomStateTheory.venom_state_component_equality] >>
  `LENGTH vs.vs_call_ctx.cc_calldata < 2 ** 64` by
    (mp_tac (Q.INST [`bc` |-> `runtime_bc`, `fmp` |-> `(vs:venom_state).vs_initial_fmp`,
       `L` |-> `(n2w : num -> 256 word) o_f lo_reloc prog prog'`]
       o2DriverOwedRowsTheory.raw_variant_call_entry_calldata_bound_mods) >>
     rewrite_tac[GSYM e2eEntryTheory.opt_entry_state_own_def] >> metis_tac[]) >>
  `vs.vs_call_ctx.cc_calldata = tx.calldata /\ vs.vs_call_ctx.cc_static = tx.is_static` by
    fs[sourceUnitExecutionModsTheory.initial_venom_state_rel_mods_def,
       vyperLoweringCorrectTheory.venom_env_rel_def, loweringStateRelDefsTheory.call_ctx_rel_def] >>
  `LENGTH vs.vs_call_ctx.cc_calldata < dimword (:256)` by
    (irule vyperArithTheory.lt_dimword_256 >> qexists_tac `64` >> simp[]) >>
  mp_tac (SIMP_RULE bool_ss [] (Q.INST [`deploy` |-> `F`, `unit` |-> `runtime_unit`,
    `out` |-> `runtime_out`, `vs_out` |-> `vs`, `layouts` |-> `am.layouts`, `addr` |-> `tx.target`]
    (INST_TYPE [alpha |-> ``:160 word``] (SPEC_ALL o2_run_venom_pipeline_some_fuel_idle_fwd)))) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  rename1 `raw_variant fmp vi vs` >>
  `vi = vs with <|vs_fmp := fmp; vs_initial_fmp := fmp; vs_gas_readings := vi.vs_gas_readings|>` by
    (qpat_assum `raw_variant fmp vi vs` mp_tac >> simp[NoAsms, o1PassContractTheory.raw_variant_def,
       o1PassContractTheory.gas_variant_def, venomStateTheory.venom_state_component_equality] >>
     metis_tac[]) >>
  `initial_venom_state_rel_mods mods am tx vi /\ code_layout_valid vi` by
    (qpat_assum `initial_venom_state_rel_mods mods am tx vs` mp_tac >>
     qpat_assum `code_layout_valid vs` mp_tac >> qpat_assum `vi = _` SUBST1_TAC >>
     simp[NoAsms, sourceUnitExecutionModsTheory.initial_venom_state_rel_mods_def,
          vyperLoweringCorrectTheory.venom_env_rel_def, lowerDloadDefsTheory.code_layout_valid_def] >>
     rpt strip_tac >> qpat_assum `vs.vs_code = tx.code` (fn th => PURE_REWRITE_TAC [GSYM th])
     >- (qexists_tac `prefix` >> first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  `vi.vs_initial_fmp = fmp /\ vi.vs_call_ctx = vs.vs_call_ctx` by
    (qpat_assum `vi = _` SUBST1_TAC >> simp[NoAsms]) >>
  `w2n fmp < 2 ** 254 /\
    unit_alloca_budget runtime_unit.cu_context + 32 * ctx_dload_count runtime_unit.cu_context <= w2n fmp` by
    decide_tac >>
  `account_code_lengths_ok vi.vs_accounts /\ ~vi.vs_halted /\ vi.vs_fmp = vi.vs_initial_fmp` by
    (qpat_assum `initial_venom_state_rel_mods mods am tx vi`
       (strip_assume_tac o REWRITE_RULE [sourceUnitExecutionModsTheory.initial_venom_state_rel_mods_def]) >>
     simp[loweringBudgetAccountCodesTheory.initial_account_codes_after_transfer]) >>
  `LENGTH vi.vs_call_ctx.cc_calldata < 2 ** 64` by metis_tac[] >>
  `!fn. MEM fn runtime_unit.cu_context.ctx_functions ==>
     function_dalloca_windows
       (\chunk k. raw_call_dalloca_chunk chunk k \/ create_copy_dalloca_chunk chunk k \/
         create_blueprint_dalloca_chunk chunk k \/ inf_return_dalloca_chunk chunk k) fn` by
    (qpat_assum `source_typing_ok_mods mods exps am tx`
       (qx_choose_then `checked` (map_every assume_tac o CONJUNCTS) o
        REWRITE_RULE [source_typing_ok_mods_def]) >>
     mp_tac (Q.INST [`unit` |-> `runtime_unit`, `rp` |-> `rpolicy`,
        `layouts` |-> `am.layouts`, `addr` |-> `tx.target`, `art` |-> `checked`,
        `window` |-> `\chunk k. raw_call_dalloca_chunk chunk k \/
          create_copy_dalloca_chunk chunk k \/ create_blueprint_dalloca_chunk chunk k \/
          inf_return_dalloca_chunk chunk k`]
       (Q.INST_TYPE [`:'a` |-> `:160 word`]
         linkedRuntimeDallocaWindowsTheory.lower_vyper_runtime_unit_dalloca_windows_mods)) >> simp[]) >>
  `!fn inst s. raw_reachable (vi with vs_outcomes := []) runtime_unit.cu_context fn inst s ==>
     dalloca_fmp_headroom inst s` by
    (mp_tac (Q.INST [`ctx` |-> `runtime_unit.cu_context`, `vi` |-> `vi with vs_outcomes := []`]
       runtimePeakMemoryProofTheory.raw_headroom_from_dalloca_windows) >>
     simp[NoAsms, exprSimHypsDefsTheory.outcomes_accounts_typed_def] >>
     impl_tac >- (qpat_assum `vi.vs_initial_fmp = fmp` (fn th => PURE_REWRITE_TAC [th]) >>
       fs[]) >> simp[]) >>
  mp_tac (Q.SPECL [`mods`,`exps`,`rpolicy`,`runtime_unit`,`am`,`tx`,`vi`]
    linkedRuntimeCalldataRejectTheory.lower_vyper_runtime_unit_reverts_mods) >>
  impl_tac >- (qpat_assum `vi.vs_call_ctx = vs.vs_call_ctx` (fn th => PURE_REWRITE_TAC [th]) >>
    qpat_assum `vs.vs_call_ctx.cc_calldata = tx.calldata` (fn th => PURE_REWRITE_TAC [th]) >>
    fs[] >> strip_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  rename1 `lookup_function "__entry" runtime_unit.cu_context.ctx_functions = SOME src_fn` >>
  rename1 `gas_path_mem _ src_fn _ n (Abort Revert_abort abort_state)` >>
  qabbrev_tac `D = <|d_stor := K (K UNIV); d_trans := K (K UNIV); d_imm := K UNIV; d_ret := K UNIV|>` >>
  `dead_wf D` by simp[Abbr `D`, ptrDisciplineTheory.dead_wf_def] >>
  mp_tac (Q.SPECL [`mods`,`exps`,`rpolicy`,`runtime_unit`,`src_fn`,
    `vi with <|vs_prev_bb := NONE; vs_current_bb := "__entry"; vs_inst_idx := 0|>`,`n`,`Abort Revert_abort abort_state`]
    linkedUnitMemoryTheory.lower_vyper_runtime_unit_exit_mem_safe_blocks_mods) >>
  impl_tac >- simp[fragExecTheory.exit_result_def] >> strip_tac >>
  mp_tac (Q.SPECL [`mods`,`exps`,`rpolicy`,`runtime_unit`,`vi`,`src_fn`,`"__entry"`,`D`]
    linkedUnitMemoryTheory.lower_vyper_runtime_unit_ptr_taint_mods) >>
  impl_tac >- simp[] >> strip_tac >>
  `raw_unit_memory_ok runtime_unit.cu_context vi` by
    (Cases_on `ctx_has_dalloca runtime_unit.cu_context`
     >- (qspecl_then [`0`,`runtime_unit.cu_context`,`"__entry"`,`src_fn`,`"__entry"`,`vi`]
           mp_tac ctorDeployMemoryFrontierTheory.lowered_unit_checked_dalloca_facts >>
         impl_tac >- asm_rewrite_tac[] >> strip_tac >>
         qspecl_then [`mods`,`exps`,`rpolicy`,`runtime_unit`,`am`,`tx`,`vi`,`src_fn`,`"__entry"`,`D`]
           mp_tac linkedUnitMemoryTheory.lower_vyper_runtime_unit_memory_ok_from_no_wrap_mods >>
         impl_tac >- asm_rewrite_tac[] >> simp[]) >>
     qspecl_then [`mods`,`exps`,`rpolicy`,`runtime_unit`,`am`,`tx`,`vi`,`src_fn`,`"__entry"`,`D`]
       mp_tac linkedUnitMemoryTheory.lower_vyper_runtime_unit_memory_ok_mods >> simp[]) >>
  drule_all_then assume_tac linkedUnitMemoryTheory.lower_vyper_runtime_unit_dload_offset_ok_mods >>
  drule_all_then assume_tac linkedUnitMemoryTheory.lower_vyper_runtime_unit_dload_in_section_mods >>
  `mem_inv dload_headroom_ok runtime_unit.cu_context vi` by
    (qspecl_then [`mods`,`exps`,`rpolicy`,`runtime_unit`,`am`,`tx`,`vi`]
       mp_tac linkedUnitMemoryTheory.lower_vyper_runtime_unit_dload_headroom_ok_mods >> simp[]) >>
  `vs.vs_outcomes = MAP SND (call_trace es)` by
    simp[NoAsms, Abbr `vs`, e2eEntryTheory.opt_entry_state_own_def, e2eEntryTheory.entry_venom_state_def] >>
  `outcomes_accounts_typed (SOME vs.vs_outcomes)` by
    (qpat_assum `vs.vs_outcomes = _` SUBST1_TAC >>
     `wf_state es /\ balance_bounded (2 ** 256 - 1) es /\ returndata_bounded es` by fs[call_state_rel_mods_def, evm_state_ok_def] >>
     drule_all call_trace_outcomes_bounded >> simp[exprSimHypsDefsTheory.outcomes_accounts_typed_def, listTheory.EVERY_MEM]) >>
  qexistsl [`rpolicy`,`runtime_unit`,`runtime_out`,`art`,`walk_pre`,`walk_supply`,
            `vs`,`fmp`,`vi`,`D`,`prog`,`prog'`,`cplan`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (strip_tac >> first_assum ACCEPT_TAC)
  >- (qexistsl [`fuel`,`abort_state`] >> asm_rewrite_tac[])
  >- (strip_tac >>
      qpat_assum `!D. dead_wf D /\ _ ==> _` (qspec_then `D` mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `run_pipeline_stages rpolicy _ _ _ = SOME (walk_pre,walk_supply)`
        (fn th => PURE_REWRITE_TAC [th]) >> first_assum ACCEPT_TAC) >>
  simp[Abbr `vs`]
QED

Triviality idle_fwd_rejected_static_code_end:
  ^(gen_all ``^rejected_driver_inputs /\
    raw_variant fmp vi vs /\ vs.vs_call_ctx.cc_static /\
    LENGTH vs.vs_data_section < dimword (:256) DIV 2 /\
    mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
      s.vs_code = vi.vs_code /\ s.vs_data_section = vi.vs_data_section)
      runtime_unit.cu_context vi ==>
    code_end_offset_ok_at ShapeO2 (raw_reachable vs) runtime_out.po_unit.cu_context``)
Proof
  cheat
QED

Triviality idle_fwd_rejected_raw_to_frame:
  ^(gen_all ``^rejected_inputs /\ ^rejected_raw_facts ==> ^rejected_result``)
Proof
  rpt gen_tac >> strip_tac >>
  rename1 `run_context raw_fuel runtime_unit.cu_context vi = Abort Revert_abort raw_post` >>
  `LENGTH tx.calldata < 2 ** 64` by
    (qpat_assum `vs.vs_call_ctx.cc_calldata = tx.calldata`
       (fn th => PURE_REWRITE_TAC [GSYM th]) >> first_assum ACCEPT_TAC) >>
  `vs.vs_call_ctx.cc_static ==> static_write_free runtime_unit.cu_context vi` by
    (strip_tac >>
     mp_tac (Q.INST [`unit` |-> `runtime_unit`, `vs0` |-> `vs`, `vs` |-> `vi`]
       o2StaticHeadlineStatementsTheory.call_gas_static_write_free_mods) >>
     fs[fmp_variant_room_def]) >>
  qpat_x_assum `(vs.vs_call_ctx.cc_static ==> static_write_free _ vi) ==> _`
    (fn th => first_assum (strip_assume_tac o MATCH_MP th)) >>
  qpat_x_assum `!fuel u. run_context fuel runtime_unit.cu_context vi = _ ==> _`
    (qspecl_then [`raw_fuel`,`raw_post`] (fn th =>
       qpat_assum `run_context raw_fuel runtime_unit.cu_context vi = _`
         (strip_assume_tac o MATCH_MP th))) >>
  rename1 `run_context out_fuel runtime_out.po_unit.cu_context vs = Abort Revert_abort post` >>
  `terminates (run_context raw_fuel runtime_unit.cu_context vi)` by simp[passSimulationDefsTheory.terminates_def] >>
  qpat_assum `generate_context_plan _ = SOME cplan`
    (strip_assume_tac o MATCH_MP contextPlanLayoutPropsTheory.generate_context_plan_spill_gap) >>
  qpat_assum `generate_context_plan _ = SOME cplan`
    (assume_tac o CONJUNCT1 o
     MATCH_MP contextPlanLayoutPropsTheory.generate_context_plan_spill_coverage) >>
  `!eom. max_live_eom runtime_out.po_unit.cu_context = SOME eom ==>
     w2n vs.vs_initial_fmp = 0 \/ eom < w2n vs.vs_initial_fmp` by
    (qpat_assum `vs.vs_initial_fmp = _` (fn th => PURE_REWRITE_TAC [th]) >>
     asm_simp_tac (srw_ss()) [wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD]) >>
  qpat_x_assum `(!eom. max_live_eom _ = SOME eom ==> _) ==> o1_lowered_inv _ _ \/ _`
    (fn th => first_assum (assume_tac o MATCH_MP th)) >>
  `o1_lowered_inv runtime_out.po_unit.cu_context vs` by
    (qpat_x_assum `o1_lowered_inv _ _ \/ _`
       (DISJ_CASES_THEN2 ACCEPT_TAC (DISJ_CASES_THEN (assume_tac o CONJUNCT2))) >>
     qpat_x_assum `!n. terminates (run_context n runtime_unit.cu_context vi) ==> _`
       (qspec_then `raw_fuel` mp_tac) >> simp[]) >>
  `LENGTH vs.vs_data_section < dimword (:256) DIV 2` by
    (mp_tac (Q.INST [`prefix` |-> `assemble prog'`, `vs` |-> `vs`]
       e2eCorrectnessTheory.data_section_length_bound) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  `code_end_offset_ok_at ShapeO2 (raw_reachable vs) runtime_out.po_unit.cu_context` by
    (Cases_on `vs.vs_call_ctx.cc_static`
     >- (mp_tac (SPEC_ALL idle_fwd_rejected_static_code_end) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
     mp_tac (SIMP_RULE bool_ss [] (Q.INST
       [`deploy` |-> `F`, `unit` |-> `runtime_unit`, `out` |-> `runtime_out`,
        `vs_in` |-> `vi`, `vs_out` |-> `vs`, `layouts` |-> `am.layouts`, `addr` |-> `tx.target`]
       (INST_TYPE [alpha |-> ``:160 word``]
         (SPEC_ALL o2IdleFwdDriverTheory.o2_code_end_offset_ok_idle_fwd_nonstatic)))) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  qspecl_then [`runtime_out`,`cplan`,`vs`] mp_tac e2eProducersTheory.o1_pipeline_memory_obligations_raw >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `generate_context_plan _ = SOME cplan`
    (assume_tac o MATCH_MP contextPlanLayoutPropsTheory.generate_context_plan_layout_wf) >>
  qpat_assum `unit_wf runtime_out.po_unit` (strip_assume_tac o
    REWRITE_RULE [venomCompilerWfTheory.unit_wf_def, venomWfTheory.venom_wf_def]) >>
  qpat_assum `unit_shape_ok_at ShapeO2 runtime_out.po_unit`
    (strip_assume_tac o REWRITE_RULE [unit_shape_ok_at_def]) >>
  `codegen_context_obligations (raw_reachable vs) runtime_out.po_unit.cu_context cplan` by
    (PURE_REWRITE_TAC [codegen_context_obligations_def, reachable_call_graph_acyclic_def] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     rpt strip_tac >> drule_all_then (fn th => PURE_REWRITE_TAC [th]) entry_fn_first_lookup >>
     first_assum ACCEPT_TAC) >>
  `(fin = K SOME ==> initial_ctx_rel cplan prog runtime_out.po_unit.cu_context vs es)` by
    (strip_tac >>
     `prog' = prog` by
       (qpat_assum `fin = K SOME` (fn th => qpat_assum `fin rpolicy prog = SOME prog'`
          (ACCEPT_TAC o GSYM o REWRITE_RULE [th, combinTheory.K_THM, optionTheory.SOME_11]))) >>
     `vs = entry_venom_state prog cplan es` by
       (qpat_assum `vs = opt_entry_state_own _ _ _ _` mp_tac >> simp[opt_entry_state_own_identity]) >>
     qpat_assum `vs = entry_venom_state _ _ _` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `call_state_rel_mods mods exps runtime_bc am tx es`
       (strip_assume_tac o REWRITE_RULE [call_state_rel_mods_def]) >>
     qpat_assum `frame_tx_rel tx es ctxt` (strip_assume_tac o
       REWRITE_RULE [frame_tx_rel_def, tx_block_fields_rel_def, loweringStateRelDefsTheory.tx_env_ok_def]) >>
     `es.txParams.blockNumber < dimword (:256)` by
       (irule vyperArithTheory.lt_dimword_256 >> qexists_tac `255` >>
        qpat_assum `es.txParams.blockNumber = tx.block_number` (fn th => PURE_REWRITE_TAC [th]) >>
        conj_tac >- first_assum ACCEPT_TAC >> decide_tac) >>
     qspecl_then [`ShapeO2`,`prog`,`es`,`runtime_out.po_unit`,`cplan`,`ctxt`,`rb`,`rest`,`mr`]
       mp_tac o2OutputUnitScratchTheory.entry_venom_state_initial_ctx_rel_frame_at >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[] >>
       qpat_assum `vs = entry_venom_state _ _ _` (fn hv =>
         qpat_assum `prog' = prog` (fn hp =>
           qpat_assum `vs.vs_code = _` (ACCEPT_TAC o REWRITE_RULE [hv,hp])))) >>
     disch_then ACCEPT_TAC) >>
  qspecl_then [`ShapeO2`,`out_fuel`,`fin`,`rpolicy`,`runtime_out.po_unit`,
               `cplan`,`prog`,`prog'`,`raw_reachable vs`,`vs`,`es`]
    mp_tac codegenTopsAtShapeScratchTheory.codegen_correct_fin_at >>
  impl_tac >- (simp_tac bool_ss [] >> rpt conj_tac
    >~ [`fin = asm_opt_finalizer ==> _`]
    >- (strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  strip_tac >> (qexistsl [`r`,`es'`] >> conj_tac >- first_assum ACCEPT_TAC)
  >- (disj1_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `venom_frame_rel es r es' _` mp_tac >>
  qpat_assum `run_context out_fuel runtime_out.po_unit.cu_context vs = _`
    (fn th => PURE_REWRITE_TAC [th, codegenCorrectnessTheory.venom_frame_rel_def]) >>
  simp[] >> strip_tac >> disj2_tac >>
  irule (SRULE [vfmExecutionTheory.vfm_abort_def] (Q.INST [`exc` |-> `Reverted`]
    frameGasTheory.frame_inst_raises_frame_raises)) >>
  qexists_tac `Revert` >> first_assum ACCEPT_TAC
QED

(* The top's case of a call whose selector the dispatch rejects, the counterpart
   of linked_runtime_rejection in vyper_call_correct_guarded_mods.  The premises
   are the top's without the two on storage, which this case does not read; the
   conclusion is the NONE case of calldata_result_rel_mods_o2_untied.  Static
   and non-static entries.  Givers: lower_vyper_runtime_unit_reverts_mods
   (linkedRuntimeCalldataReject) for the lowered run, a revert with no data;
   o2_run_venom_pipeline_some_fuel_idle_fwd (o2IdleFwdSomeFuel) for the
   compiled revert and its data, and o2_code_end_offset_ok_idle_fwd_nonstatic
   (o2IdleFwdDriver) for the non-static codegen bound. *)
Theorem vyper_call_rejected_mods_o2_idle_fwd:
  !fin policy mods exps deploy_bc runtime_bc am tx es.
    fin IN accepted_finalizers /\
    compile_vyper_o2_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
    source_typing_ok_mods mods exps am tx /\
    call_state_rel_mods mods exps runtime_bc am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    calldata_dispatch_mods mods exps tx.calldata = NONE ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_resource_starved es r es' \/
       frame_raises es Reverted /\
       ?lgs. frame_outcome es r es' (SOME Reverted) [] lgs)
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (SPEC_ALL idle_fwd_rejected_raw) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  mp_tac (SPEC_ALL idle_fwd_rejected_raw_to_frame) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
               qexistsl [`fuel`,`u`] >> asm_rewrite_tac[]) >>
  disch_then ACCEPT_TAC
QED
