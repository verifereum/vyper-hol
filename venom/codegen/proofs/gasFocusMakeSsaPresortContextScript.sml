Theory gasFocusMakeSsaPresortContext
Ancestors
  o2PassContract
  gasEventsContext gasFocusMakeSsaSuccessor gasFocusMakeSsaPresortFinite
  o1ContractMakeSsaPresort o1FrameLockstep o1PassLift o1PassContract
  makeSsaPresortLockstep o1ContractMakeSsaPresortDefs makeSsaOrderCtx makeSsaDefs venomWf list option
  makeSsaCurrentPlacementDefs

Theorem make_ssa_presort_lookup_events_at:
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  C0.ctx_entry = C.ctx_entry /\ LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  !nm. OPTREL (\f g. fn_entry_label g = fn_entry_label f /\
    o1_fn_shape_at shape C f /\ make_ssa_precondition f /\ make_ssa_presort_run f g)
    (lookup_function nm C.ctx_functions) (lookup_function nm C0.ctx_functions)
Proof
  strip_tac >> drule_all make_ssa_presort_lockstep_at >>
  disch_then (qspec_then `FEMPTY` mp_tac) >>
  simp[lockstep_ctx_def] >> strip_tac >>
  drule list_rel_lookup_function >> simp[] >>
  disch_then (fn th => gen_tac >> qspec_then `nm` mp_tac th) >>
  Cases_on `lookup_function nm C.ctx_functions` >>
  Cases_on `lookup_function nm C0.ctx_functions` >>
  simp[OPTREL_def]
QED

Theorem make_ssa_presort_lookup_events:
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  C0.ctx_entry = C.ctx_entry /\ LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  !nm. OPTREL (\f g. fn_entry_label g = fn_entry_label f /\
    o1_fn_shape C f /\ make_ssa_precondition f /\ make_ssa_presort_run f g)
    (lookup_function nm C.ctx_functions) (lookup_function nm C0.ctx_functions)
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1, o1_fn_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_presort_lookup_events_at))
QED

Theorem make_ssa_presort_context_events_at:
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  C0.ctx_entry = C.ctx_entry /\ LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  !fuel nm fn fn0 st.
    lookup_function nm C.ctx_functions = SOME fn /\
    lookup_function nm C0.ctx_functions = SOME fn0 /\ fn_entry_state fn st ==>
    ?m extra.
      gas_events_blocks m C0 fn0 st = gas_events_blocks fuel C fn st ++ extra /\
      (terminates (run_blocks fuel C fn st) ==>
        extra = [] /\ frame_result_rel (run_blocks fuel C fn st)
          (run_blocks m C0 fn0 st))
Proof
  strip_tac >> drule_all make_ssa_presort_lookup_events_at >> strip_tac >>
  `!name. OPTREL (\f g. fn_entry_label g = fn_entry_label f)
    (lookup_function name C.ctx_functions) (lookup_function name C0.ctx_functions)` by
    (gen_tac >> first_x_assum (qspec_then `name` mp_tac) >>
     Cases_on `lookup_function name C.ctx_functions` >>
     Cases_on `lookup_function name C0.ctx_functions` >> simp[OPTREL_def]) >>
  completeInduct_on `fuel` >> rpt gen_tac >> strip_tac >>
  `?m extra.
    gas_events_blocks m C0 fn st = gas_events_blocks fuel C fn st ++ extra /\
    (terminates (run_blocks fuel C fn st) ==>
      extra = [] /\ frame_result_rel (run_blocks fuel C fn st)
        (run_blocks m C0 fn st))` by
    (irule gas_events_blocks_same_caller >> simp[] >> rpt strip_tac >>
     first_x_assum irule >> simp[] >> metis_tac[]) >>
  qpat_assum `!nm. OPTREL (\f g. _ /\ _) _ _`
    (qspec_then `nm` (strip_assume_tac o SIMP_RULE (srw_ss())
      [OPTREL_def, ASSUME ``lookup_function nm C.ctx_functions = SOME fn``,
       ASSUME ``lookup_function nm C0.ctx_functions = SOME fn0``])) >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\ first_block_no_phi fn` by
    (Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  fs[make_ssa_presort_run_def] >>
  mp_tac (Q.INST [`fn'` |-> `ordered_fn fn0`, `fn0` |-> `fn0`]
    make_ssa_presort_entry_shape) >> simp[] >> strip_tac >>
  mp_tac make_ssa_presort_same_context_events >>
  impl_tac >- (rpt gen_tac >> MATCH_ACCEPT_TAC current_focus_prepared_successor) >>
  disch_then drule_all >>
  disch_then (qspecl_then [`m`, `C0`] strip_assume_tac) >>
  qexistsl_tac [`m`, `extra ++ extra'`] >>
  conj_tac >- simp[APPEND_ASSOC] >>
  strip_tac >>
  `extra = [] /\ frame_result_rel (run_blocks fuel C fn st)
    (run_blocks m C0 fn st)` by metis_tac[] >>
  `terminates (run_blocks m C0 fn st)` by
    metis_tac[frame_result_rel_terminates] >>
  gvs[] >> metis_tac[frame_result_rel_trans]
QED

Theorem make_ssa_presort_context_events:
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions /\
  C0.ctx_entry = C.ctx_entry /\ LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  !fuel nm fn fn0 st.
    lookup_function nm C.ctx_functions = SOME fn /\
    lookup_function nm C0.ctx_functions = SOME fn0 /\ fn_entry_state fn st ==>
    ?m extra.
      gas_events_blocks m C0 fn0 st = gas_events_blocks fuel C fn st ++ extra /\
      (terminates (run_blocks fuel C fn st) ==>
        extra = [] /\ frame_result_rel (run_blocks fuel C fn st)
          (run_blocks m C0 fn0 st))
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_presort_context_events_at))
QED
