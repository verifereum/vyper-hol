(* Fixed-filling finite GAS-event transport through either MakeSSA stage. *)
Theory gasFocusMakeSsaStageEvents
Ancestors
  makeSsaCurrentPlacementDefs
  gasFocusMakeSsaPresortContext
  gasFocusMakeSsaOrder o1ContractMakeSsaPresort o1ContractMakeSsaPresortDefs o1MakeSsaRowFour
  makeSsaOrderCtx o1MakeSsaParams makeSsaDefs o1FrameLockstep
  o1PassLift o1PassContract gasEvents venomInst venomWf list option

Triviality make_ssa_stage_row_four_presort:
  o1_ctx_shape C /\ EVERY (o1_fn_row 4) C.ctx_functions /\
  LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  ordered_ctx C0 = C0
Proof
  strip_tac >>
  simp[venom_context_component_equality, LIST_EQ_REWRITE, EL_MAP] >>
  fs[LIST_REL_EL_EQN] >> rpt strip_tac >>
  rename1 `k < LENGTH C0.ctx_functions` >>
  `k < LENGTH C.ctx_functions` by gvs[] >>
  qpat_assum `!n. _ ==> make_ssa_presort_run _ _`
    (qspec_then `k` (mp_tac o (fn th => MP th
      (ASSUME ``k < LENGTH C.ctx_functions``)))) >>
  simp_tac pure_ss [make_ssa_presort_run_def] >> strip_tac >>
  `MEM (EL k C.ctx_functions) C.ctx_functions` by simp[EL_MEM] >>
  `o1_fn_shape C (EL k C.ctx_functions) /\ o1_fn_row 4 (EL k C.ctx_functions)` by
    metis_tac[EVERY_MEM, o1_ctx_shape_def] >>
  drule_all row_four_make_ssa_presort_identity >> simp[ir_function_component_equality]
QED

Triviality make_ssa_presort_order_events:
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  (ctx_invoke_param_arity_ok C \/ EVERY (o1_fn_row 4) C.ctx_functions) /\
  C0.ctx_entry = C.ctx_entry /\ LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions /\
  C0.ctx_entry = SOME name /\ lookup_function name C0.ctx_functions = SOME fn0 ==>
  gas_events_blocks fuel C0 fn0 st =
  gas_events_blocks fuel (ordered_ctx C0) (ordered_fn fn0) st
Proof
  strip_tac
  >- (`ctx_invoke_param_arity_ok C0` by metis_tac[make_ssa_presort_arity] >>
      `EVERY (\fn. wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn) C0.ctx_functions` by
        metis_tac[make_ssa_presort_wf] >>
      `entry_fn_no_params fn0` by metis_tac[make_ssa_presort_no_entry_params] >>
      metis_tac[make_ssa_order_ctx_gas_events, lookup_function_MEM,
        make_ssa_no_entry_params_in_range]) >>
  `ordered_ctx C0 = C0` by metis_tac[make_ssa_stage_row_four_presort] >>
  `lookup_function name (ordered_ctx C0).ctx_functions = SOME (ordered_fn fn0)` by
    (qpat_x_assum `ordered_ctx C0 = C0` (K ALL_TAC) >> simp[lookup_function_map]) >>
  metis_tac[SOME_11]
QED

Theorem make_ssa_stage_gas_events_upto:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  (ctx_invoke_param_arity_ok C \/ EVERY (o1_fn_row 4) C.ctx_functions) /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  C.ctx_entry = SOME name /\
  lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  n <= LENGTH (gas_events_blocks fuel C fn
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) ==>
  ?fuel' fn'.
    C'.ctx_entry = SOME name /\
    lookup_function name C'.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl /\
    n <= LENGTH (gas_events_blocks fuel' C' fn'
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) /\
    TAKE n (gas_events_blocks fuel' C' fn'
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) =
    TAKE n (gas_events_blocks fuel C fn
      (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))
Proof
  strip_tac >> drule_all make_ssa_stage_presort >> strip_tac >>
  `?fn0. lookup_function name C0.ctx_functions = SOME fn0 /\
    fn_entry_label fn0 = SOME lbl` by
    (drule_all make_ssa_presort_lookup_events >>
     disch_then (qspec_then `name` mp_tac) >>
     Cases_on `lookup_function name C0.ctx_functions` >> simp[OPTREL_def]) >>
  qabbrev_tac `st = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `fn_entry_state fn st` by simp[Abbr `st`, fn_entry_state_def] >>
  `?m extra. gas_events_blocks m C0 fn0 st = gas_events_blocks fuel C fn st ++ extra` by
    (drule_all make_ssa_presort_context_events >>
     disch_then (qspec_then `fuel` mp_tac) >>
     simp[] >> metis_tac[]) >>
  `C0.ctx_entry = SOME name` by simp[] >>
  `gas_events_blocks m (ordered_ctx C0) (ordered_fn fn0) st =
   gas_events_blocks fuel C fn st ++ extra` by
    (mp_tac (Q.INST [`fuel` |-> `m`, `st` |-> `st`, `C` |-> `C`,
       `C0` |-> `C0`, `fn0` |-> `fn0`, `name` |-> `name`]
       make_ssa_presort_order_events) >> simp[]) >>
  qexistsl_tac [`m`, `ordered_fn fn0`] >>
  simp[lookup_function_map] >> metis_tac[LENGTH_APPEND, TAKE_APPEND1, arithmeticTheory.LESS_EQ_TRANS,
    arithmeticTheory.LESS_EQ_ADD]
QED
