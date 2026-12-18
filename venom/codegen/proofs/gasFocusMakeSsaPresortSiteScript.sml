Theory gasFocusMakeSsaPresortSite
Ancestors
  makeSsaCurrentLockstep makeSsaPresortBlockShape makeSsaCurrentSourceCuts
  gasEvents venomInst venomWf list

Theorem make_ssa_presort_paired_gas_site:
  wf_function fn /\ current_structural_certificate s fn fn0 s' A H events /\
  fn0.fn_name = fn.fn_name /\
  lookup_block l fn.fn_blocks = SOME bb /\
  lookup_block l fn0.fn_blocks = SOME bb0 /\
  phi_prefix_length bb.bb_instructions <= k /\
  k < LENGTH bb.bb_instructions /\
  i = EL k bb.bb_instructions /\
  i0 = EL (make_ssa_pos fn fn0 l k) bb0.bb_instructions /\
  i.inst_opcode = GAS ==>
  gas_events_step fuel' C' fn0.fn_name i0 st' =
  gas_events_step fuel C fn.fn_name i st
Proof
  strip_tac >>
  drule_all make_ssa_presort_block_shape >> strip_tac >>
  gvs[make_ssa_pos_def, gas_events_step_def]
QED
