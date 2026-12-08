Theory makeSsaSecondReadWindowTrial
Ancestors
  makeSsaReadWindowTrial o1ContractMakeSsaReplay o1PassContract venomPassSchedule
  decodeAbortDefs list arithmetic

Theorem make_ssa_second_run_read_window_anchored:
  ctx_pass_stage rpolicy (EL 4 o1_fn_passes) (o1_walk_view rpolicy 4) C C' /\
  o1_ctx_shape C /\ o1_inv D 4 C vs /\
  n < LENGTH C.ctx_functions /\
  lookup_block lbl (EL n C.ctx_functions).fn_blocks = SOME bb /\
  read_window_anchored bb.bb_instructions k m ==>
  ?bb' d. lookup_block lbl (EL n C'.ctx_functions).fn_blocks = SOME bb' /\
    LENGTH bb'.bb_instructions = d + LENGTH bb.bb_instructions /\
    read_window_anchored bb'.bb_instructions (d + k) (d + m)
Proof
  simp[o1_fn_passes_def, o1_inv_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `o1_fn_shape C (EL n C.ctx_functions) /\ make_ssa_input_ok (EL n C.ctx_functions)` by
    fs[o1_ctx_shape_def, EVERY_EL] >>
  qpat_x_assum `ctx_pass_stage _ _ _ _ _` (strip_assume_tac o
    REWRITE_RULE [ctx_pass_stage_def, LIST_REL_EL_EQN]) >>
  first_x_assum (qspec_then `n` mp_tac) >> simp[] >> strip_tac >>
  drule make_ssa_pass_step_replay >>
  disch_then (qx_choosel_then [`t`, `t'`] strip_assume_tac) >>
  mp_tac (Q.INST [`fn` |-> `EL n C.ctx_functions`, `fn'` |-> `EL n C'.ctx_functions`,
                   `s` |-> `t`, `s'` |-> `t'`, `q` |-> `lbl`] make_ssa_current_fn_read_window_anchored) >>
  fs[o1_fn_shape_def, make_ssa_input_ok_def]
QED
