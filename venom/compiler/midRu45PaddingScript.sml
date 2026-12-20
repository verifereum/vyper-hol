Theory midRu45Padding
Ancestors
  gasEventPadding gasOracleReplay gasEvents gasCount gasEventsFuel
  o2GasEventsCausal o2RunStackEvents removeUnusedGasProofs
  venomExecSemantics venomState venomInst stateEquiv list rich_list arithmetic

Theorem gas_event_pad_append:
  !es tail src tgt.
    gas_event_pad del (es ++ tail) src tgt <=>
    gas_event_pad del es src tgt /\
    gas_event_pad del tail (DROP (LENGTH es) src)
      (DROP (LENGTH (FILTER (\e. ~del e) es)) tgt)
Proof
  Induct >> simp[gas_event_pad_def] >> rpt gen_tac >>
  Cases_on `del h` >> Cases_on `src` >> Cases_on `tgt` >> simp[gas_event_pad_def,CONJ_ASSOC]
QED

Theorem gas_event_pad_kept_prefix:
  !es src tgt.
    EVERY (\e. ~del e) es ==>
    (gas_event_pad del es src tgt <=> gas_prefix (LENGTH es) src = gas_prefix (LENGTH es) tgt)
Proof
  Induct >> simp[gas_event_pad_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `src` >> Cases_on `tgt` >>
  simp[gas_prefix_suc,SIMP_RULE (srw_ss()) [] (Q.INST [`n` |-> `0`] gas_prefix_suc)]
QED

Theorem gas_event_pad_prefix:
  isPREFIX es events /\ gas_event_pad del events src tgt ==>
  gas_event_pad del es src tgt
Proof
  simp[IS_PREFIX_APPEND] >> strip_tac >> gvs[gas_event_pad_append]
QED

Triviality take_short_equal:
  !n xs ys. TAKE n xs = TAKE n ys /\ LENGTH xs < n ==> xs = ys
Proof
  Induct >> simp[] >> rpt gen_tac >> Cases_on `xs` >> Cases_on `ys` >> simp[] >> metis_tac[]
QED

Theorem gas_events_blocks_prefix_equal:
  gas_prefix (LENGTH (gas_events_blocks fuel C fn s)) gs =
    gas_prefix (LENGTH (gas_events_blocks fuel C fn s)) s.vs_gas_readings ==>
  gas_events_blocks fuel C fn (s with vs_gas_readings := gs) = gas_events_blocks fuel C fn s
Proof
  strip_tac >> drule (cj 3 gas_events_prefix_causal) >> strip_tac >>
  `LENGTH (gas_events_blocks fuel C fn s) < SUC (LENGTH (gas_events_blocks fuel C fn s))` by simp[] >>
  metis_tac[take_short_equal]
QED

Theorem gas_blocks_prefix_result:
  gas_prefix (LENGTH (gas_events_blocks fuel C fn s)) gs =
    gas_prefix (LENGTH (gas_events_blocks fuel C fn s)) s.vs_gas_readings ==>
  gas_events_blocks fuel C fn (s with vs_gas_readings := gs) = gas_events_blocks fuel C fn s /\
  lift_result
    (\u v. v = u with vs_gas_readings := DROP (LENGTH (gas_events_blocks fuel C fn s)) gs)
    (\u v. v = u with vs_gas_readings := DROP (LENGTH (gas_events_blocks fuel C fn s)) gs)
    (\u v. v = u with vs_gas_readings := DROP (LENGTH (gas_events_blocks fuel C fn s)) gs)
    (run_blocks fuel C fn s) (run_blocks fuel C fn (s with vs_gas_readings := gs))
Proof
  strip_tac >> drule gas_events_blocks_prefix_equal >> strip_tac >> simp[] >>
  Cases_on `?e. run_blocks fuel C fn s = Error e`
  >- (`?e. run_blocks fuel C fn (s with vs_gas_readings := gs) = Error e` by
      (spose_not_then assume_tac >>
       `gas_prefix (gas_count_blocks fuel C fn (s with vs_gas_readings := gs)) s.vs_gas_readings =
         gas_prefix (gas_count_blocks fuel C fn (s with vs_gas_readings := gs)) gs` by fs[GSYM gas_events_length] >>
       mp_tac (Q.SPECL [`fuel`,`C`,`fn`,`s with vs_gas_readings := gs`,`fuel`,`s.vs_gas_readings`]
         remove_unused_blocks_successful_prefix_threshold) >> simp[] >> metis_tac[]) >>
      gvs[lift_result_def]) >>
  mp_tac (Q.SPECL [`fuel`,`C`,`fn`,`s`,`fuel`,`gs`] remove_unused_blocks_successful_prefix_threshold) >>
  simp[GSYM gas_events_length] >> metis_tac[]
QED

Theorem gas_events_step_prefix_equal:
  gas_prefix (LENGTH (gas_events_step fuel C owner i s)) gs =
    gas_prefix (LENGTH (gas_events_step fuel C owner i s)) s.vs_gas_readings ==>
  gas_events_step fuel C owner i (s with vs_gas_readings := gs) = gas_events_step fuel C owner i s
Proof
  strip_tac >> drule (cj 1 gas_events_prefix_causal) >> strip_tac >>
  `LENGTH (gas_events_step fuel C owner i s) < SUC (LENGTH (gas_events_step fuel C owner i s))` by simp[] >>
  metis_tac[take_short_equal]
QED

Theorem gas_step_prefix_result:
  gas_prefix (LENGTH (gas_events_step fuel C owner i s)) gs =
    gas_prefix (LENGTH (gas_events_step fuel C owner i s)) s.vs_gas_readings ==>
  gas_events_step fuel C owner i (s with vs_gas_readings := gs) = gas_events_step fuel C owner i s /\
  lift_result
    (\u v. v = u with vs_gas_readings := DROP (LENGTH (gas_events_step fuel C owner i s)) gs)
    (\u v. v = u with vs_gas_readings := DROP (LENGTH (gas_events_step fuel C owner i s)) gs)
    (\u v. v = u with vs_gas_readings := DROP (LENGTH (gas_events_step fuel C owner i s)) gs)
    (step_inst fuel C i s) (step_inst fuel C i (s with vs_gas_readings := gs))
Proof
  strip_tac >> drule gas_events_step_prefix_equal >> strip_tac >> simp[] >>
  Cases_on `?e. step_inst fuel C i s = Error e`
  >- (`?e. step_inst fuel C i (s with vs_gas_readings := gs) = Error e` by
      (spose_not_then assume_tac >>
       `gas_prefix (gas_count_step fuel C i (s with vs_gas_readings := gs)) s.vs_gas_readings =
         gas_prefix (gas_count_step fuel C i (s with vs_gas_readings := gs)) gs` by metis_tac[cj 1 gas_events_length] >>
       mp_tac (Q.SPECL [`fuel`,`C`,`i`,`s with vs_gas_readings := gs`,`fuel`,`s.vs_gas_readings`]
         remove_unused_step_successful_prefix_threshold) >> simp[] >> metis_tac[]) >>
      gvs[lift_result_def]) >>
  mp_tac (Q.SPECL [`fuel`,`C`,`i`,`s`,`fuel`,`gs`] remove_unused_step_successful_prefix_threshold) >>
  fs[gas_events_length] >> metis_tac[]
QED
