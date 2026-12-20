Theory gasZeroExtend
Ancestors
  gasOracleReplay stateEquiv venomExecSemantics venomState list rich_list arithmetic

Theorem gas_prefix_length_eq[local]:
  gas_prefix n xs = gas_prefix m ys ==> n = m
Proof
  disch_then (mp_tac o AP_TERM ``LENGTH : (256 word) list -> num``) >>
  simp[gas_prefix_def, LENGTH_TAKE_EQ]
QED

Theorem run_blocks_zero_extend:
  (!k. gas_prefix k s.vs_gas_readings = gas_prefix k gs) ==>
  lift_result
    (\a b. b = (a with vs_gas_readings := b.vs_gas_readings) /\
           !k. gas_prefix k a.vs_gas_readings = gas_prefix k b.vs_gas_readings)
    (\a b. b = (a with vs_gas_readings := b.vs_gas_readings) /\
           !k. gas_prefix k a.vs_gas_readings = gas_prefix k b.vs_gas_readings)
    (\a b. b = (a with vs_gas_readings := b.vs_gas_readings) /\
           !k. gas_prefix k a.vs_gas_readings = gas_prefix k b.vs_gas_readings)
    (run_blocks fuel X g s)
    (run_blocks fuel X g (s with vs_gas_readings := gs))
Proof
  strip_tac >>
  `!n k. gas_prefix k (DROP n s.vs_gas_readings) =
         gas_prefix k (DROP n gs)` by
    (rpt gen_tac >>
     qpat_assum `!k. gas_prefix k _ = gas_prefix k gs`
       (qspec_then `n` assume_tac) >>
     qpat_assum `!k. gas_prefix k _ = gas_prefix k gs`
       (qspec_then `n + k` mp_tac) >>
     simp[gas_prefix_add] >> fs[]) >>
  mp_tac (cj 1 gas_replay_fuel) >>
  disch_then (qspecl_then [`fuel`, `X`, `g`, `s`] mp_tac) >>
  simp[gas_replay_def] >> disch_then (qx_choose_then `n` assume_tac) >>
  mp_tac (cj 1 gas_replay_fuel) >>
  disch_then (qspecl_then [`fuel`, `X`, `g`,
    `s with vs_gas_readings := gs`] mp_tac) >>
  simp[gas_replay_def] >> disch_then (qx_choose_then `m` assume_tac) >>
  `gas_prefix (m + n) gs = gas_prefix (n + m) gs` by
    simp[ADD_COMM] >>
  qpat_x_assum `gas_replay_at n _ s` mp_tac >>
  simp[gas_replay_at_def] >>
  disch_then (qspec_then `gas_prefix m (DROP n gs)` mp_tac) >>
  pure_once_rewrite_tac[GSYM gas_prefix_add] >> strip_tac >>
  qpat_x_assum `gas_replay_at m _ _` mp_tac >>
  simp[gas_replay_at_def] >>
  disch_then (qspec_then `gas_prefix n (DROP m gs)` mp_tac) >>
  pure_once_rewrite_tac[GSYM gas_prefix_add] >> strip_tac >>
  qabbrev_tac `r = run_blocks fuel X g
    (s with vs_gas_readings := gas_prefix (n + m) gs)` >>
  qabbrev_tac `a = run_blocks fuel X g s` >>
  qabbrev_tac `b = run_blocks fuel X g (s with vs_gas_readings := gs)` >>
  Cases_on `a` >> gvs[] >> Cases_on `r` >> gvs[lift_result_def] >>
  Cases_on `b` >> gvs[lift_result_def] >>
  `n = m` by
    (qpat_assum `(_ with vs_gas_readings := _) = (_ with vs_gas_readings := _)`
       (mp_tac o AP_TERM ``\u:venom_state. u.vs_gas_readings``) >>
     simp[] >> disch_then (mp_tac o MATCH_MP gas_prefix_length_eq) >> simp[]) >>
  gvs[venom_state_component_equality]
QED
