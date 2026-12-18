(* Preserve the selected certificate's CREATE-size clause at the actual
   terminating context run, not merely at a block-local execution. *)
Theory sourceUnitCreateSizeRun
Ancestors
  e2eModsSourceBoundary
  sourceUnitExecutionMods sourceUnitExecution sourceUnitEntryRun
  e2eModsDefs vyperInterpreter fragExec

Theorem source_unit_create_size_run_mods:
  !shadow_ctx marks mods exps ret am tx unit vs.
    source_unit_execution_correct_with_mods shadow_ctx marks mods exps ret am tx unit vs /\
    call_storage_ok am tx vs.vs_outcomes
      (gas_explicit marks vs.vs_gas_readings) /\
    ~source_exempt_mods mods
      (call_external (SOME vs.vs_outcomes)
         (gas_explicit marks vs.vs_gas_readings) am tx) /\
    (!fn bb. lookup_function "__entry" unit.cu_context.ctx_functions = SOME fn /\
             lookup_block "__entry" fn.fn_blocks = SOME bb ==>
             phi_prefix_length bb.bb_instructions = 0) ==>
    ?fuel. exit_result (run_context fuel unit.cu_context vs) /\
      create_size_exit_ok unit.cu_context
        (FST (call_external (SOME vs.vs_outcomes)
          (gas_explicit marks vs.vs_gas_readings) am tx))
        (run_context fuel unit.cu_context vs)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `source_unit_execution_correct_with_mods _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [source_unit_execution_correct_with_mods_def])
  >- (qpat_x_assum `!tail. ~_` (qspec_then `[]` mp_tac) >> simp[])
  >- (qpat_x_assum `!tail. call_external_trace _ _ _ _ = _`
        (qspec_then `[]` assume_tac) >> fs[] >>
      drule call_external_trace_result >> strip_tac >> gvs[]) >>
  qpat_x_assum `!tail. call_external_trace _ _ _ _ = _`
    (qspec_then `[]` (assume_tac o SIMP_RULE (srw_ss()) [])) >>
  drule call_external_trace_result >> strip_tac >>
  drule_all gas_origin_entry_exit_run_context >>
  disch_then (qx_choose_then `fuel` assume_tac) >>
  qexists_tac `fuel` >> simp[]
QED

Theorem source_unit_create_size_run:
  !marks tops ret am tx unit vs.
    source_unit_execution_correct_at marks tops ret am tx unit vs /\
    call_storage_ok am tx vs.vs_outcomes
      (gas_explicit marks vs.vs_gas_readings) /\
    ~source_exempt tops
      (call_external (SOME vs.vs_outcomes)
         (gas_explicit marks vs.vs_gas_readings) am tx) /\
    (!fn bb. lookup_function "__entry" unit.cu_context.ctx_functions = SOME fn /\
             lookup_block "__entry" fn.fn_blocks = SOME bb ==>
             phi_prefix_length bb.bb_instructions = 0) ==>
    ?fuel. exit_result (run_context fuel unit.cu_context vs) /\
      create_size_exit_ok unit.cu_context
        (FST (call_external (SOME vs.vs_outcomes)
          (gas_explicit marks vs.vs_gas_readings) am tx))
        (run_context fuel unit.cu_context vs)
Proof
  metis_tac[source_unit_create_size_run_mods, source_unit_execution_correct_at_def,
            source_unit_execution_correct_with_mods_singleton, source_exempt_mods_singleton]
QED
