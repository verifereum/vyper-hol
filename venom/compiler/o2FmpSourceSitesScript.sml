Theory o2FmpSourceSites
Ancestors
  o2FmpCallEntry o2FmpLoweringHandoffDefs o2PassContract o1PassContract o1PassLift
  fmpStageRel fmpStageReclaimSound fmpSourceRestoreCertificate
  fmpRestoreCheck fmpRestoreErase fmpLowerDefs contextActiveInstProps
  ptrDiscipline venomExecSemantics venomInst venomState list finite_map words

Theorem fmp_stretch_source_sites_static:
  fmp_stretch_root D X X' vs' fmp eom /\ MEM fn X.ctx_functions ==>
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ all_reachable fn /\
  pre_fmp_syntax_ok fn /\ fn.fn_fmp_signature = NONE /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) /\
  ?P. fn_static_ptr_ok P fn
Proof
  strip_tac >>
  `fmp_stage_input D X (fmp_src_root vs' fmp [])` by fs[fmp_stretch_root_def] >>
  fs[fmp_stretch_root_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM,
     fmp_stage_input_def, o1_static_inv_def, fmp_free_ctx_def] >>
  metis_tac[]
QED

Theorem fmp_stretch_source_analysis[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\ fn.fn_fmp_signature = NONE ==>
  ?env states.
    fmp_base_analyze (fn_insts (strip_dalloca_restores fn)) = SOME env /\
    fmp_reclaim_states infos (strip_dalloca_restores fn) = SOME states /\
    erase_dalloca_restores infos fn = strip_dalloca_restores fn
Proof
  rw[fmp_stage_lowered_def] >>
  `(strip_dalloca_restores fn).fn_fmp_signature = NONE` by
    simp[strip_dalloca_restores_def] >>
  drule_all unsealed_fmp_lowering_reclaim_analysis >> simp[]
QED

Theorem fmp_stretch_source_next_sites:
  fmp_stretch_root D X X' vs' fmp eom /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  (!zs. ?stk_zs. stack_gas_variant stk stk_zs /\
     frame_reachable (fmp_src_root vs' fmp (p ++ zs)) X stk_zs PG G tn
       fn i (s with vs_gas_readings := zs)) /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn i s /\ i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  step_inst fuel X i s = OK u ==>
  source_frame_sites (w2n fmp) stk PG (step_prov PG G i u) fn
    (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  drule_all fmp_stretch_saved_floor >> strip_tac >>
  qpat_assum `!zs. ?stk_zs. _` (qspec_then `s.vs_gas_readings` strip_assume_tac) >>
  fs[] >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  drule_all fmp_stretch_source_analysis >> strip_tac >>
  Cases_on `i.inst_opcode = SETFMP`
  >- (irule source_restore_sites_from_floor >> simp[] >> metis_tac[]) >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `i.inst_opcode <> ALLOCA /\ pre_fmp_opcode i.inst_opcode` by
    (fs[EVERY_MEM, pre_fmp_syntax_ok_def] >> metis_tac[]) >>
  drule_all fmp_stretch_source_no_wrap >> strip_tac >>
  irule source_retained_sites >> simp[] >> metis_tac[]
QED

Theorem fmp_stretch_source_block_sites:
  fmp_stretch_root D X X' vs' fmp eom /\
  fmp_stage_lowered infos ctx runner fn fn' /\ MEM fn X.ctx_functions /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn i s /\ is_terminator i.inst_opcode /\
  step_inst fuel X i s = OK u /\ ~u.vs_halted /\ enters_block fn u v ==>
  source_frame_sites (w2n fmp) stk PG (entry_prov fn u G) fn v
Proof
  strip_tac >> drule_all fmp_stretch_source_sites_static >> strip_tac >>
  drule_all fmp_stretch_source_analysis >> strip_tac >>
  drule_all source_sites_erased_static >> strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA /\ i.inst_opcode <> SETFMP` by
    (Cases_on `i.inst_opcode` >> gvs[is_terminator_def]) >>
  `i.inst_opcode <> ALLOCA /\ pre_fmp_opcode i.inst_opcode` by
    (fs[EVERY_MEM, pre_fmp_syntax_ok_def] >> metis_tac[]) >>
  drule_all fmp_source_nonalloc_frontier >> strip_tac >>
  irule source_block_sites >> simp[] >> metis_tac[]
QED

Theorem fmp_stretch_invoke_result_sites:
  fmp_stretch_root D X X' vs' fmp eom /\ MEM fn X.ctx_functions /\
  source_frame_sites (w2n fmp) stk PG G fn s /\
  active_inst fn i s /\ i.inst_opcode = INVOKE /\
  fmp_stretch_res D X vr eom sm fl callee_stk g r r' /\
  invoke_result i.inst_outputs s r = OK u ==>
  source_frame_sites (w2n fmp) stk PG (DRESTRICT G (COMPL (set i.inst_outputs)))
    fn (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[fmp_stretch_res_def, invoke_result_def, AllCaseEqs()] >>
  strip_tac >> drule_all fmp_stretch_source_sites_static >> strip_tac >>
  drule_all source_sites_erased_static >> strip_tac >>
  drule_all source_return_vars >> strip_tac >>
  `u.vs_fmp = s.vs_fmp` by
    (drule ptrDisciplineEmptyTaintTheory.bind_outputs_allocation_frame >>
     simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  irule source_resumed_sites >> simp[] >> metis_tac[]
QED
