Theory gasPadFrameReplay
Ancestors
  gasEventPadding gasEvents gasCount gasOracleReplay frameContinuationReplay
  removeUnusedGasProofs ptrSafeRun stateEquiv venomExecSemantics venomInst venomState
  list rich_list

Theorem block_run_pad_align:
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  get_instruction b s.vs_inst_idx = SOME i /\
  c = (if i.inst_opcode = GAS then 1 else 0) /\
  gas_event_pad (\e. F) (gas_events_step 0 X g.fn_name i s)
    s.vs_gas_readings t.vs_gas_readings /\
  step_inst 0 X i (s with vs_gas_readings := t.vs_gas_readings) = OK u ==>
  !fuel. block_run fuel X g b s =
    block_run fuel X g b
      (u with <| vs_gas_readings := DROP c s.vs_gas_readings;
                   vs_inst_idx := SUC s.vs_inst_idx |>) /\
    block_run fuel X g b
      (s with vs_gas_readings :=
         gas_prefix c t.vs_gas_readings ++ DROP c s.vs_gas_readings) =
    block_run fuel X g b s
Proof
  strip_tac >>
  `gas_prefix c s.vs_gas_readings = gas_prefix c t.vs_gas_readings` by
    (Cases_on `i.inst_opcode = GAS` >>
     fs[Once gas_events_step_def, gas_event_pad_def]) >>
  qabbrev_tac `sa = s with vs_gas_readings := t.vs_gas_readings` >>
  `gas_count_step 0 X i sa = c` by simp[Once gas_count_step_def] >>
  `step_inst 0 X i s = OK (u with vs_gas_readings := DROP c s.vs_gas_readings)` by
    (mp_tac (Q.SPECL [`0`, `X`, `i`, `sa`, `0`, `s.vs_gas_readings`]
       remove_unused_step_successful_prefix_threshold) >>
     simp[Abbr `sa`] >>
     Cases_on `step_inst 0 X i s` >> gvs[lift_result_def]) >>
  `!fuel. step_inst fuel X i s = OK (u with vs_gas_readings := DROP c s.vs_gas_readings)` by
    metis_tac[step_inst_non_invoke] >>
  `!fuel. block_run fuel X g b s =
     block_run fuel X g b (u with <| vs_gas_readings := DROP c s.vs_gas_readings;
                                    vs_inst_idx := SUC s.vs_inst_idx |>)` by
    (gen_tac >>
     mp_tac (Q.SPECL [`fuel`, `X`, `g`, `b`, `s`, `i`,
       `u with vs_gas_readings := DROP c s.vs_gas_readings`] block_run_step) >>
     simp[]) >>
  gen_tac >> conj_tac >- simp[] >>
  mp_tac (Q.INST [`C` |-> `X`, `g` |-> `g`, `b` |-> `b`, `i` |-> `i`,
       `s` |-> `sa`, `u` |-> `u`, `pre` |-> `gas_prefix c t.vs_gas_readings`]
       frame_step_continue_replay) >>
  simp[Abbr `sa`]
QED
