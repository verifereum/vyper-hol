Theory makeSsaCurrentFnSameContext
Ancestors
  o1PassLift stateEquiv makeSsaPresortOrigin o1MakeSsaParams
  venomInst venomWf list pred_set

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
