Theory e2eO2StaticExit
Ancestors
  staticWriteExit e2eDefs sourceUnitExecution sourceUnitExecutionMods createSizeExit
  compileVyper compileUnit gasSummary venomRunBounded vyperStorageFootprint
  venomExecSemantics venomState venomInst venomCompilerTypes
  vyperInterpreter vyperValue
  acceptedContextPhi linkedRawUnitShape ctorDeployRunBounded passSimulationDefs
  fragGasOrigin fragGasMode fragGasPathMem fragExec arithmetic

Definition static_write_exit_ok_def:
  static_write_exit_ok marks am tx unit vs <=>
    ALL_DISTINCT (FLAT (MAP fn_labels unit.cu_context.ctx_functions)) ==>
    !fuel inst reached tail.
      tx.is_static /\
      static_write_abort_at unit.cu_context
        (run_context fuel unit.cu_context vs) inst reached /\
      call_storage_ok am tx vs.vs_outcomes
        (gas_explicit marks vs.vs_gas_readings ++ tail) ==>
      FST (call_external (SOME vs.vs_outcomes)
             (gas_explicit marks vs.vs_gas_readings ++ tail) am tx) =
        INR (Error (RuntimeError
          (if inst_create_size_ok inst reached then "write in static context"
           else "create initcode too large")))
End

Definition static_write_exit_requests_ok_def:
  static_write_exit_requests_ok marks am tx unit vs <=>
    !fuel inst reached tail res am' rqs obs H.
      tx.is_static /\
      static_write_abort_at unit.cu_context
        (run_context fuel unit.cu_context vs) inst reached /\
      call_storage_ok am tx vs.vs_outcomes
        (gas_explicit marks vs.vs_gas_readings ++ tail) /\
      call_external_trace (SOME vs.vs_outcomes)
        (gas_explicit marks vs.vs_gas_readings ++ tail) am tx =
        (res, am', rqs, obs) /\
      valid_horizon
        (initial_evaluation_context am.sources am.layouts tx NONE)
        (initial_state am []) H obs ==>
      static_write_request_agreement H tx.target unit.cu_context rqs
        (run_context fuel unit.cu_context vs)
End

Definition lowered_static_write_exit_ok_stmt_def:
  lowered_static_write_exit_ok_stmt <=>
    !marks tops ret am tx rp unit vs.
      lower_vyper_runtime_unit tops rp = SOME unit /\
      source_unit_execution_correct_at marks tops ret am tx unit vs ==>
      static_write_exit_ok marks am tx unit vs /\
      static_write_exit_requests_ok marks am tx unit vs
End

Definition lowered_static_write_exit_ok_stmt_mods_def:
  lowered_static_write_exit_ok_stmt_mods <=>
    !marks mods exps ret am tx rp unit vs.
      lower_vyper_runtime_unit_mods mods exps rp = SOME unit /\
      (?shadow_ctx. source_unit_execution_correct_with_mods
         shadow_ctx marks mods exps ret am tx unit vs) ==>
      static_write_exit_ok marks am tx unit vs /\
      static_write_exit_requests_ok marks am tx unit vs
End


(* The certificate's entry path fixes the result of every terminating run. *)
Theorem static_write_certificate_exit[local]:
  source_unit_execution_correct_with_mods shadow_ctx marks mods exps ret am tx unit vs /\
  (!fn bb. lookup_function "__entry" unit.cu_context.ctx_functions = SOME fn /\
           lookup_block "__entry" fn.fn_blocks = SOME bb ==>
           phi_prefix_length bb.bb_instructions = 0) /\
  tx.is_static /\
  call_storage_ok am tx vs.vs_outcomes
    (gas_explicit marks vs.vs_gas_readings ++ tail) /\
  static_write_abort_at unit.cu_context
    (run_context fuel unit.cu_context vs) inst reached ==>
  ?res am' rqs obs.
    call_external_trace (SOME vs.vs_outcomes)
      (gas_explicit marks vs.vs_gas_readings ++ tail) am tx = (res, am', rqs, obs) /\
    static_write_result_ok unit.cu_context res (run_context fuel unit.cu_context vs) /\
    !H. valid_horizon
          (initial_evaluation_context am.sources am.layouts tx NONE)
          (initial_state am []) H obs ==>
        static_write_request_agreement H tx.target unit.cu_context rqs
          (run_context fuel unit.cu_context vs)
Proof
  strip_tac >>
  qpat_x_assum `source_unit_execution_correct_with_mods _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [source_unit_execution_correct_with_mods_def])
  >- (qpat_x_assum `!tail. ~_` (qspec_then `tail` mp_tac) >> simp[])
  >> drule gas_origin_path_erase >> simp[gas_marked_path_def] >> strip_tac >>
  drule gas_path_mem_exec >> strip_tac
  >- metis_tac[exit_result_def] >>
  qmatch_asmsub_abbrev_tac `run_from n unit.cu_context func entry` >>
  `?bb. lookup_block "__entry" func.fn_blocks = SOME bb` by
    (Cases_on `lookup_block "__entry" func.fn_blocks` >> simp[] >>
     qpat_x_assum `run_from _ _ _ _ = _` mp_tac >>
     simp[Abbr `entry`, run_from_def] >> metis_tac[exit_result_not_error]) >>
  `phi_prefix_length bb.bb_instructions = 0` by metis_tac[] >>
  `lookup_block entry.vs_current_bb func.fn_blocks = SOME bb` by simp[Abbr `entry`] >>
  `entry with vs_inst_idx := 0 = entry` by simp[Abbr `entry`] >>
  `run_context (SUC n) unit.cu_context vs =
      run_blocks (SUC n) unit.cu_context func entry` by
    (qunabbrev_tac `entry` >> irule run_context_run_blocks >> simp[]) >>
  `run_context (SUC n) unit.cu_context vs = r` by
    (drule_all run_blocks_run_from_no_phi >> simp[]) >>
  `terminates r` by (Cases_on `r` >> fs[exit_result_def, terminates_def]) >>
  `terminates (run_context fuel unit.cu_context vs)` by
    fs[static_write_abort_at_def, terminates_def] >>
  `run_context (MAX fuel (SUC n)) unit.cu_context vs = r` by
    (mp_tac (Q.SPECL [`SUC n`, `MAX fuel (SUC n)`, `unit.cu_context`, `vs`]
       run_context_terminates_mono) >> simp[MAX_DEF]) >>
  `run_context fuel unit.cu_context vs = r` by
    (mp_tac (Q.SPECL [`fuel`, `MAX fuel (SUC n)`, `unit.cu_context`, `vs`]
       run_context_terminates_mono) >> simp[MAX_DEF]) >>
  simp[] >> rpt strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H obs ==> _`
    (drule_then (ACCEPT_TAC o cj 2))
QED

Theorem static_write_certificate_guarantees[local]:
  source_unit_execution_correct_with_mods shadow_ctx marks mods exps ret am tx unit vs /\
  (!fn bb. lookup_function "__entry" unit.cu_context.ctx_functions = SOME fn /\
           lookup_block "__entry" fn.fn_blocks = SOME bb ==>
           phi_prefix_length bb.bb_instructions = 0) ==>
  static_write_exit_ok marks am tx unit vs /\
  static_write_exit_requests_ok marks am tx unit vs
Proof
  strip_tac >> conj_tac
  >- (rw[static_write_exit_ok_def] >>
      drule_all static_write_certificate_exit >> strip_tac >>
      drule call_external_trace_result >> strip_tac >> simp[] >>
      fs[static_write_result_ok_def]) >>
  rw[static_write_exit_requests_ok_def] >>
  drule_all static_write_certificate_exit >> strip_tac >> gvs[]
QED

Theorem lowered_static_write_exit_ok:
  lowered_static_write_exit_ok_stmt
Proof
  rewrite_tac[lowered_static_write_exit_ok_stmt_def,
              source_unit_execution_correct_at_def] >>
  rpt gen_tac >> strip_tac >>
  irule static_write_certificate_guarantees >> conj_tac
  >- metis_tac[lower_vyper_runtime_unit_block_phi] >>
  qexistsl_tac [`[]`, `[(NONE,tops)]`, `ret`, `shadow_ctx`] >>
  simp[source_unit_execution_correct_with_mods_singleton]
QED

Theorem lowered_static_write_exit_ok_mods:
  lowered_static_write_exit_ok_stmt_mods
Proof
  rewrite_tac[lowered_static_write_exit_ok_stmt_mods_def] >>
  rpt gen_tac >> strip_tac >>
  drule lower_vyper_runtime_unit_raw_shape_mods >> strip_tac >>
  irule static_write_certificate_guarantees >> conj_tac
  >- metis_tac[lowering_context_ok_block_phi] >>
  qexistsl_tac [`exps`, `mods`, `ret`, `shadow_ctx`] >> simp[]
QED
