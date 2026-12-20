Theory o1ContractMakeSsaPresortDefs
Ancestors
  makeSsaOrderCtx makeSsaCurrentSourceCuts makeSsaDefs irSupply venomFnScheduleRunner venomWf

Definition make_ssa_presort_run_def:
  make_ssa_presort_run fn fn0 <=>
    ?s s' A H events.
    ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
    make_ssa_current_fn s fn = (ordered_fn fn0,s') /\
    current_structural_certificate s fn fn0 s' A H events /\
    wf_function fn0 /\ fn_inst_wf fn0 /\ wf_ssa fn0
End
