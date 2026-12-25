Theory o1MakeSsaStageFrame
Ancestors
  o2PassContract dftPacketShapeFacts[qualified]
  o1ContractMakeSsaPresort o1ContractMakeSsaPresortDefs o1PassLift o1PassContract
  makeSsaPresortFrameSim makeSsaPresortFrameRf makeSsaPresortLockstep
  makeSsaCurrentSourceCuts makeSsaOrderCtx makeSsaOrderFrameSim
  simplifyCfgSimTools venomInst venomWf list
  makeSsaCurrentPlacementDefs

Theorem make_ssa_stage_named_frame_at:
  ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape_at shape C /\ EVERY make_ssa_precondition C.ctx_functions ==>
  LIST_REL (\fn fn'. fn'.fn_name = fn.fn_name /\
                     fn_entry_label fn' = fn_entry_label fn /\
                     frame_sim L C C' fn fn' /\
                     frame_sim_rf L C C' fn fn')
    C.ctx_functions C'.ctx_functions
Proof
  strip_tac >> drule_all make_ssa_stage_presort_at >> strip_tac >>
  `ctx_bisim C C0` by metis_tac[make_ssa_stage_presort_bisim_at] >>
  drule make_ssa_presort_wf >> strip_tac >>
  `LENGTH C.ctx_functions = LENGTH C0.ctx_functions` by metis_tac[LIST_REL_LENGTH] >>
  simp[LIST_REL_EL_EQN, EL_MAP] >> gen_tac >> strip_tac >>
  qabbrev_tac `fn = EL n C.ctx_functions` >>
  qabbrev_tac `fn0 = EL n C0.ctx_functions` >>
  `n < LENGTH C.ctx_functions` by simp[] >>
  `MEM fn C.ctx_functions` by simp[Abbr `fn`, EL_MEM] >>
  `o1_fn_shape_at shape C fn /\ make_ssa_precondition fn` by
    metis_tac[dftPacketShapeFactsTheory.dft_packet_shape_member_fn, EVERY_MEM] >>
  `make_ssa_presort_run fn fn0` by fs[LIST_REL_EL_EQN, Abbr `fn`, Abbr `fn0`] >>
  qpat_x_assum `make_ssa_presort_run fn fn0`
    (strip_assume_tac o REWRITE_RULE [make_ssa_presort_run_def]) >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\ first_block_no_phi fn` by
    (Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def]) >>
  mp_tac (Q.INST [`fn'` |-> `ordered_fn fn0`, `fn0` |-> `fn0`]
    make_ssa_presort_entry_shape) >> simp[] >> strip_tac >>
  drule_all make_ssa_presort_frame_sim >> strip_tac >>
  drule_all make_ssa_presort_frame_sim_rf >> strip_tac >>
  `fn0.fn_name = fn.fn_name` by fs[current_structural_certificate_def] >>
  mp_tac (Q.INST [`C` |-> `C0`, `D` |-> `ordered_ctx C0`, `fn` |-> `fn0`]
    make_ssa_order_frame_sim) >> simp[] >>
  metis_tac[frame_sim_trans, frame_sim_rf_trans]
QED

Theorem make_ssa_stage_named_frame:
  ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY make_ssa_precondition C.ctx_functions ==>
  LIST_REL (\fn fn'. fn'.fn_name = fn.fn_name /\
                     fn_entry_label fn' = fn_entry_label fn /\
                     frame_sim L C C' fn fn' /\
                     frame_sim_rf L C C' fn fn')
    C.ctx_functions C'.ctx_functions
Proof
  MATCH_ACCEPT_TAC (PURE_REWRITE_RULE [o1_ctx_shape_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] make_ssa_stage_named_frame_at))
QED
