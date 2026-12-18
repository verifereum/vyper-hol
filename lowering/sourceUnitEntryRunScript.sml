Theory sourceUnitEntryRun
Ancestors
  fragGasOrigin fragGasMode fragGasPathMem fragExec fragContinuationPtr venomExecSemantics

Theorem gas_origin_entry_exit_run_context:
  ctx.ctx_entry = SOME "__entry" /\
  lookup_function "__entry" ctx.ctx_functions = SOME func /\
  fn_entry_label func = SOME "__entry" /\
  gas_origin_path T explicit ctx func
    (vs with <|vs_prev_bb := NONE; vs_current_bb := "__entry"; vs_inst_idx := 0|>)
    marks r /\
  exit_result r ==>
  ?fuel. run_context fuel ctx vs = r
Proof
  strip_tac >>
  drule gas_origin_path_erase >> simp[gas_marked_path_def] >> strip_tac >>
  drule gas_path_mem_exec >> strip_tac
  >- metis_tac[exit_result_def] >>
  qmatch_asmsub_abbrev_tac `run_from fuel ctx func entry` >>
  `?bb. lookup_block "__entry" func.fn_blocks = SOME bb` by
    (Cases_on `lookup_block "__entry" func.fn_blocks` >> simp[] >>
     qpat_x_assum `run_from _ _ _ _ = _` mp_tac >>
     simp[Abbr `entry`, run_from_def] >> metis_tac[exit_result_not_error]) >>
  `~entry.vs_halted` by
    (qpat_x_assum `gas_path_mem _ _ _ _ _` (mp_tac o ONCE_REWRITE_RULE [gas_path_mem_cases]) >>
     simp[gas_path_mem_edge_def, Abbr `entry`] >> metis_tac[]) >>
  `phi_prefix_length bb.bb_instructions = 0` by
    (mp_tac (Q.SPECL [`fuel`, `ctx`, `func`, `entry`, `bb`] run_from_nonerror_no_phi) >>
     simp[Abbr `entry`] >> metis_tac[exit_result_not_error]) >>
  `lookup_block entry.vs_current_bb func.fn_blocks = SOME bb` by simp[Abbr `entry`] >>
  `entry with vs_inst_idx := 0 = entry` by simp[Abbr `entry`] >>
  qexists_tac `SUC fuel` >>
  `run_context (SUC fuel) ctx vs = run_blocks (SUC fuel) ctx func entry` by
    (qunabbrev_tac `entry` >> irule run_context_run_blocks >> simp[]) >>
  drule_all run_blocks_run_from_no_phi >> simp[]
QED
