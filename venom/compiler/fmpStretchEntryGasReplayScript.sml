Theory fmpStretchEntryGasReplay
Ancestors
  o2FmpLoweringHandoffDefs frameReachableGasReplay gasOracleReplay
  removeUnusedGasProofs venomState list rich_list

Theorem fmp_stretch_entry_gas_of_reach:
  frame_reachable F vs X stk PG G tn g ei s ==>
  ?n p.
    p = gas_prefix n vs.vs_gas_readings /\
    s.vs_gas_readings = DROP n vs.vs_gas_readings /\
    (vs.vs_gas_readings = p ++ s.vs_gas_readings \/
     s.vs_gas_readings = [] /\ isPREFIX vs.vs_gas_readings p /\
     EVERY ($= 0w) (DROP (LENGTH vs.vs_gas_readings) p)) /\
    (!gs. ?stk_gs. stack_gas_variant stk stk_gs /\
       frame_reachable F (vs with vs_gas_readings := p ++ gs) X stk_gs
         PG G tn g ei (s with vs_gas_readings := gs))
Proof
  strip_tac >> drule frame_reachable_gas_replay >> strip_tac >>
  qexistsl [`n`, `gas_prefix n vs.vs_gas_readings`] >> simp[] >>
  conj_tac
  >- (Cases_on `n <= LENGTH vs.vs_gas_readings`
      >- (disj1_tac >> simp[gas_prefix_def, TAKE_APPEND1, TAKE_DROP]) >>
      disj2_tac >>
      simp[gas_prefix_def, TAKE_APPEND2,
           DROP_LENGTH_TOO_LONG, DROP_LENGTH_APPEND, EVERY_REPLICATE] >>
      irule EVERY_TAKE >> simp[]) >>
  gen_tac >>
  first_x_assum (qspec_then `gas_prefix n vs.vs_gas_readings ++ gs` mp_tac) >>
  simp[remove_unused_gas_prefix_append, stack_gas_variant_def]
QED
