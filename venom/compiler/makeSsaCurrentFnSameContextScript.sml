Theory makeSsaCurrentFnSameContext
Ancestors
  o1PassLift stateEquiv makeSsaPresortOrigin o1MakeSsaParams
  venomInst venomWf list pred_set
  o2PassContract makeSsaPresortNamedCertificate makeSsaPresortLockstep
  makeSsaPresortSim makeSsaOrderExec stateEquivProps
  gasFocusMakeSsaPresortFinite gasFocusMakeSsaSuccessor gasFocusMakeSsaOrder
  midAc49EventPrefix midRu45Padding

Theorem frame_result_rel_or_eq_result_equiv_univ:
  r = r' \/ frame_result_rel r r' ==> result_equiv UNIV r r'
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[frame_result_rel_def, result_equiv_def, execution_equiv_def, state_equiv_def] >>
  metis_tac[]
QED

Theorem make_ssa_presort_params_in_range:
  current_structural_certificate sp f f0 sp' A H events /\
  wf_function f /\ fn_inst_wf f /\ ir_supply_covers_fn sp f /\
  ir_supply_inst_ok sp /\ make_ssa_params_in_range f s ==>
  make_ssa_params_in_range f0 s
Proof
  strip_tac >> simp[make_ssa_params_in_range_def] >> rpt strip_tac >>
  `~MEM param.inst_opcode [PHI; ASSIGN; NOP]` by simp[] >>
  drule_all make_ssa_presort_inst_origin >> strip_tac >>
  gvs[make_ssa_params_in_range_def] >> metis_tac[]
QED

Theorem make_ssa_current_fn_result_equiv:
  o1_fn_shape_at shape X f /\ make_ssa_precondition f /\
  ir_supply_covers_fn sp f /\ ir_supply_inst_ok sp /\
  make_ssa_current_fn sp f = (h,sp') /\
  fn_entry_state f s /\ make_ssa_params_in_range f s ==>
  !fuel. result_equiv UNIV (run_blocks fuel X f s) (run_blocks fuel X h s)
Proof
  strip_tac >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ first_block_no_phi f` by
    (Cases_on `shape` >> fs[o1_fn_shape_at_def, o1PassContractTheory.o1_fn_shape_def]) >>
  `?f0 A H events.
    h = f0 with fn_blocks := MAP make_ssa_order_block f0.fn_blocks /\
    wf_function f0 /\ fn_inst_wf f0 /\ wf_ssa f0 /\
    current_structural_certificate sp f f0 sp' A H events` by
    (fs[makeSsaCurrentPlacementDefsTheory.make_ssa_precondition_def] >> irule make_ssa_current_fn_presort_wf_ssa >>
     asm_rewrite_tac[]) >>
  `fn_entry_label f0 = fn_entry_label f /\ first_block_no_phi f0` by
    (irule make_ssa_presort_entry_shape >> metis_tac[]) >>
  `make_ssa_params_in_range f0 s` by metis_tac[make_ssa_presort_params_in_range] >>
  `!fuel. result_equiv UNIV (run_blocks fuel X f s) (run_blocks fuel X f0 s)` by
    (irule make_ssa_presort_result_equiv >> metis_tac[]) >>
  gen_tac >>
  `result_equiv UNIV (run_blocks fuel X f0 s) (run_blocks fuel X h s)` by
    (irule frame_result_rel_or_eq_result_equiv_univ >>
     qpat_x_assum `h = _` SUBST1_TAC >>
     irule make_ssa_order_run_blocks >>
     fs[make_ssa_params_in_range_def, is_param_opcode_iff] >> metis_tac[]) >>
  metis_tac[result_equiv_trans]
QED

Theorem make_ssa_current_fn_padded_events:
  o1_fn_shape_at shape X f /\ make_ssa_precondition f /\
  ir_supply_covers_fn sp f /\ ir_supply_inst_ok sp /\
  make_ssa_current_fn sp f = (h,sp') /\
  fn_entry_state f s /\ make_ssa_params_in_range f s /\
  (!fuel. gas_event_pad (\e. F) (gas_events_blocks fuel X f s)
                       s.vs_gas_readings rs) ==>
  (!fuel. ((?ir u. run_blocks fuel X f s = IntRet ir u) \/
           (?u. run_blocks fuel X f s = Halt u)) ==>
     gas_events_blocks fuel X h (s with vs_gas_readings := rs) =
     gas_events_blocks fuel X f s) /\
  (!fuel. ?fuel' extra.
     gas_events_blocks fuel' X h (s with vs_gas_readings := rs) =
     gas_events_blocks fuel X f s ++ extra)
Proof
  strip_tac >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ first_block_no_phi f` by
    (Cases_on `shape` >> fs[o1_fn_shape_at_def, o1PassContractTheory.o1_fn_shape_def]) >>
  `?f0 A H events.
    h = f0 with fn_blocks := MAP make_ssa_order_block f0.fn_blocks /\
    wf_function f0 /\ fn_inst_wf f0 /\ wf_ssa f0 /\
    current_structural_certificate sp f f0 sp' A H events` by
    (fs[makeSsaCurrentPlacementDefsTheory.make_ssa_precondition_def] >>
     irule make_ssa_current_fn_presort_wf_ssa >> asm_rewrite_tac[]) >>
  `fn_entry_label f0 = fn_entry_label f /\ first_block_no_phi f0` by
    (irule make_ssa_presort_entry_shape >> metis_tac[]) >>
  `make_ssa_params_in_range f0 s` by metis_tac[make_ssa_presort_params_in_range] >>
  qabbrev_tac `t = s with vs_gas_readings := rs` >>
  `fn_entry_state f t /\ make_ssa_params_in_range f0 t` by
    (fs[Abbr `t`, fn_entry_state_def, make_ssa_params_in_range_def] >> metis_tac[]) >>
  `!fuel. ?extra.
    gas_events_blocks fuel X f0 t = gas_events_blocks fuel X f t ++ extra /\
    (terminates (run_blocks fuel X f t) ==> extra = [])` by
    (gen_tac >> mp_tac make_ssa_presort_same_context_events >>
     impl_tac >- (rpt gen_tac >> MATCH_ACCEPT_TAC current_focus_prepared_successor) >>
     disch_then (qspecl_then [`sp`,`f`,`f0`,`sp'`,`t`,`fuel`,`X`,`A`,`H`,`events`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  `!fuel. gas_events_blocks fuel X f0 t = gas_events_blocks fuel X h t` by
    (qpat_x_assum `h = _` SUBST1_TAC >> irule make_ssa_order_gas_events >> simp[]) >>
  `!fuel. gas_events_blocks fuel X f t = gas_events_blocks fuel X f s` by
    (gen_tac >> simp[Abbr `t`] >> irule gas_events_blocks_prefix_equal >>
     fs[gas_event_pad_no_deletions]) >>
  conj_tac
  >- (rpt strip_tac >>
      `terminates (run_blocks fuel X f t)` by
        (mp_tac (Q.INST [`C` |-> `X`, `fn` |-> `f`, `gs` |-> `rs`] gas_blocks_prefix_result) >>
         impl_tac >- fs[gas_event_pad_no_deletions] >>
         simp[GSYM markerTheory.Abbrev_def] >> strip_tac >>
         Cases_on `run_blocks fuel X f t` >> gvs[lift_result_def, passSimulationDefsTheory.terminates_def]) >>
      metis_tac[APPEND_NIL]) >>
  gen_tac >> qexists_tac `fuel` >> metis_tac[]
QED
