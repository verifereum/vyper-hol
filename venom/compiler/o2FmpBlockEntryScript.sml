Theory o2FmpBlockEntry
Ancestors
  o2FmpSourceSites o2FmpLoweringHandoffDefs o2PassContract o1PassContract
  fmpStageOpBase fmpStageOpCode fmpStageTermSimJump fmpStageFocus fmpStageRel
  decodeStopReach decodeAbortDefs ptrStaticDiscipline ptrDiscipline
  contextActiveInstProps contextCodegenRel unitShapeDefs o2UnitShapeDefs
  fmpRestoreCheck passSimulationDefs venomExecSemantics venomInst venomState finite_map list

Theorem fmp_stretch_jump_step:
  fmp_stretch_root D X X' vs' fmp eom /\
  frame_reachable (fmp_src_root vs' fmp gs) X stk PG G tn g bi sb /\
  active_inst g bi sb /\ ~sb.vs_halted /\ MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo T g g' PG G tn sb tb fl /\
  step_inst k X bi sb = OK (jump_to lbl sb) ==>
  ?bb. lookup_block tb.vs_current_bb g'.fn_blocks = SOME bb /\
    get_instruction bb tb.vs_inst_idx = SOME bi /\ active_inst g' bi tb /\
    ~ (jump_to lbl tb).vs_halted /\
    !k'. step_inst k' X' bi tb = OK (jump_to lbl tb) /\
         exec_block k' X' bb tb = OK (jump_to lbl tb)
Proof
  strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  `wf_function g /\ opaque_use_ok g` by
    (fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
     res_tac >> gvs[o1_fn_shape_at_def, fn_shape_ok_at_def]) >>
  `frame_reachable_while (\G tn g i s. ~decode_stop G tn g s)
     (fmp_src_root vs' fmp gs) X stk PG G tn g bi sb /\ ~decode_stop G tn g sb` by
    (irule frame_reachable_while_not_decode_stop >>
     gvs[MEM, pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
  `fmp_stage_input D X (fmp_src_root vs' fmp gs)` by fs[fmp_stretch_root_def] >>
  qpat_x_assum `fmp_stage_input _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def, o1_static_inv_def]) >>
  `all_reachable g` by fs[EVERY_MEM] >>
  rename1 `EVERY (fn_static_ptr_ok P) X.ctx_functions` >>
  `taint_ok g tn bi sb` by metis_tac[ptr_state_ok_def] >>
  `FDOM G SUBSET fn_pv P g` by
    (drule fmp_stage_prov_support >> disch_then (qspec_then `P` mp_tac) >> simp[]) >>
  `ptr_use_static_ok P (fn_pv P g) bi` by
    (irule fmp_static_use_retained >> fs[EVERY_MEM, MEM] >>
     metis_tac[active_inst_mem_fn_insts]) >>
  `terminates (OK (jump_to lbl sb))` by simp[terminates_def] >>
  drule_all fmp_focus_jump_result >>
  disch_then (qspec_then `X'` (qx_choose_then `dest` strip_assume_tac)) >>
  `pre_fmp_opcode bi.inst_opcode /\ is_terminator bi.inst_opcode /\
    ~MEM bi.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by
    fs[MEM, pre_fmp_opcode_def, is_terminator_def] >>
  `dest = lbl` by fs[jump_to_def, venom_state_component_equality] >>
  qpat_x_assum `dest = lbl` SUBST_ALL_TAC >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  `~T ==> ~is_terminator bi.inst_opcode` by simp[] >>
  drule_all fmp_frame_target_fetch_at >> strip_tac >>
  `~tb.vs_halted` by fs[] >>
  qexists_tac `bb` >> simp[jump_to_def] >>
  once_rewrite_tac [exec_block_def] >> simp[jump_to_def]
QED
