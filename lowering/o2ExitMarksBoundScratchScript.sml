(* Scratch statement: at a certificate whose run exits, the marks are no more
   than the lowered unit's GAS events at one fuel. *)
Theory o2ExitMarksBoundScratch
Ancestors
  linkedRuntimeFuel fragGasOrigin gasExplicitSites gasEvents gasEventsFuel
  fragExec linkedRawUnitShape compileUnit venomExecSemantics venomInst
  venomState list fragContinuationPtr passSimulationDefs arithmetic

Theorem lower_vyper_runtime_unit_exit_marks_bounded_mods:
  lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit ==>
  ?fuel. !shadow_ctx func vs marks r.
    unit.cu_context.ctx_entry = SOME "__entry" /\
    lookup_function "__entry" unit.cu_context.ctx_functions = SOME func /\
    fn_entry_label func = SOME "__entry" /\
    exit_result r /\
    gas_origin_path T (gas_explicit_sites unit.cu_context shadow_ctx)
      unit.cu_context func
      (vs with <| vs_prev_bb := NONE; vs_current_bb := "__entry";
                  vs_inst_idx := 0 |>) marks r ==>
    LENGTH marks <=
      LENGTH (gas_events_blocks fuel unit.cu_context func
        (vs with <| vs_prev_bb := NONE; vs_current_bb := "__entry";
                    vs_inst_idx := 0 |>))
Proof
  strip_tac >> drule lower_vyper_runtime_unit_uniform_fuel_mods >> strip_tac >>
  rename1 `!n s. terminates (run_context n unit.cu_context s) ==> terminates (run_context bound unit.cu_context s)` >>
  qexists_tac `bound` >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `start = vs with <|vs_prev_bb := NONE; vs_current_bb := "__entry"; vs_inst_idx := 0|>` >>
  drule_all gas_origin_path_events >> strip_tac >>
  rename1 `run_from cert_fuel unit.cu_context func start = r` >>
  `~start.vs_halted` by
    (qpat_assum `gas_origin_path _ _ _ _ start _ _`
       (mp_tac o ONCE_REWRITE_RULE [gas_origin_path_cases]) >>
     rpt strip_tac >> fs[gas_origin_edge_def]) >>
  `start.vs_inst_idx = 0 /\ (start with vs_inst_idx := 0) = start` by simp[Abbr `start`] >>
  `!e. run_from cert_fuel unit.cu_context func start <> Error e` by
    metis_tac[exit_result_not_error] >>
  `phi_prefix_length bb.bb_instructions = 0` by
    (qspecl_then [`cert_fuel`,`unit.cu_context`,`func`,`start`,`bb`] mp_tac
       run_from_nonerror_no_phi >> simp[]) >>
  `!n. run_context n unit.cu_context vs = run_blocks n unit.cu_context func start` by
    (gen_tac >> simp[Abbr `start`] >> irule run_context_run_blocks >> simp[]) >>
  `run_blocks (SUC cert_fuel) unit.cu_context func start = r` by
    (qspecl_then [`cert_fuel`,`unit.cu_context`,`func`,`start`,`bb`] mp_tac
       run_blocks_run_from_no_phi >> simp[]) >>
  `LENGTH marks = LENGTH (gas_events_blocks (SUC cert_fuel) unit.cu_context func start)` by
    (`eval_phis start bb.bb_instructions = OK start` by simp[eval_phis_no_phi] >>
     mp_tac (Q.INST [`n` |-> `cert_fuel`, `ctx` |-> `unit.cu_context`, `func` |-> `func`,
                     `s` |-> `start`, `p` |-> `start`, `bb` |-> `bb`] gas_events_blocks_current_entry) >>
     simp[Excl "exec_block_def"] >>
     qpat_assum `marks = MAP _ _` (fn th => PURE_REWRITE_TAC [th, LENGTH_MAP]) >>
     simp[Excl "exec_block_def"]) >>
  `terminates (run_context (SUC cert_fuel) unit.cu_context vs)` by
    (qpat_assum `!n. run_context n _ vs = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[] >> Cases_on `r` >> fs[exit_result_def, terminates_def]) >>
  `!e. run_blocks bound unit.cu_context func start <> Error e` by
    (gen_tac >> strip_tac >>
     qpat_assum `!n s. terminates _ ==> terminates _`
       (qspecl_then [`SUC cert_fuel`,`vs`] mp_tac) >>
     fs[terminates_def]) >>
  qpat_assum `LENGTH marks = _` (fn th => PURE_REWRITE_TAC [th]) >>
  Cases_on `SUC cert_fuel <= bound`
  >- (mp_tac (Q.SPECL [`SUC cert_fuel`,`unit.cu_context`,`func`,`start`,`bound`]
       (cj 3 gas_events_fuel_extension)) >> simp[] >>
      strip_tac >> simp[]) >>
  `bound <= SUC cert_fuel` by decide_tac >>
  mp_tac (Q.SPECL [`bound`,`unit.cu_context`,`func`,`start`,`SUC cert_fuel`]
    (cj 3 gas_events_fuel_extension)) >>
  asm_rewrite_tac[] >> strip_tac >> simp[]
QED
