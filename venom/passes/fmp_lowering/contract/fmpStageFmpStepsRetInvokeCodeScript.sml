Theory fmpStageFmpStepsRetInvokeCode
Ancestors
  contextActiveInstProps[qualified] mem2varProofs[qualified]
  fmpCoverInvokeIndex fmpCoverInvokeOrigin fmpCoverObservedPublish
  fmpStageControl fmpStageOpBase fmpStageRel fmpLowerDefs
  o1PassContract contextCodegenRel venomExecSemantics venomInst
  fmpStageFmpStepsInvokePosition fmpStageFmpStepsRetInvokeObserved
  fmpStageFmpStepsRetInvokeOrigin fmpStageRunnerFacts
  concretizeAnalysisMetadataOwnership
  concretizeStageLookup fmpStepBridge fmpStepSupply irSupply venomWf
  venomFnScheduleRunner list

Theorem fmp_return_root_excluded:
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\
  (EL idx bb.bb_instructions).inst_opcode = INVOKE /\
  (fn_is_context_entry ctx fn ==> entry_fn_no_params fn) ==>
  !rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ lbl = rl ==>
    rp <> SUC idx
Proof
  rpt strip_tac >> gvs[] >>
  `INVOKE <> RETPC_PARAM` by simp[] >>
  metis_tac[fmp_stage_root_crossing]
QED

Theorem fmp_return_saved_invoke_code:
  fmp_stage_ctx rp D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ inst.inst_opcode = INVOKE /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tv s t ==>
  ?j. active_inst fn' j t /\ j.inst_opcode = INVOKE /\
      j.inst_id = inst.inst_id /\ j.inst_outputs = inst.inst_outputs
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn` by fs[o1_fn_shape_def] >>
  drule_all fmp_frame_invoke_at >> strip_tac >>
  drule_all fmp_cover_actual_nonpublish >> strip_tac >>
  `MEM j (fn_insts fn')` by
    metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  drule_all fmp_cover_invoke_origin >> strip_tac >>
  `i = inst` by metis_tac[mem2varProofsTheory.wf_fn_inst_id_inj] >>
  qexists_tac `j` >> simp[]
QED

Theorem fmp_return_saved_invoke_boundary:
  fmp_stage_ctx rp D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ inst.inst_opcode = INVOKE /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tv s t /\
  fmp_stage_lowered infos ctx runner fn fn' ==>
  ?j. active_inst fn' j t /\ j.inst_opcode = INVOKE /\
      j.inst_id = inst.inst_id /\ j.inst_outputs = inst.inst_outputs /\
      ~MEM runner j.inst_outputs /\
      (!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
        s.vs_current_bb = rl ==> rp <> SUC s.vs_inst_idx)
Proof
  strip_tac >> drule_all fmp_return_saved_invoke_code >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `~MEM runner inst.inst_outputs` by
    (spose_not_then assume_tac >>
     qpat_x_assum `fmp_stage_lowered _ _ _ _ _` mp_tac >>
     simp[fmp_stage_lowered_def] >> rpt strip_tac >> gvs[] >>
     Cases_on `fresh_ir_var sp` >> gvs[] >>
     `EVERY (\v. MEM v sp.irs_used_vars) (fn_ir_vars fn)` by
       gvs[ir_supply_covers_fn_def, list_subset_def] >>
     drule_all fresh_ir_var_outside_function >> strip_tac >>
     qpat_x_assum `~MEM _ (fn_ir_vars fn)` mp_tac >>
     simp[fmpStepSupplyTheory.fn_ir_vars_member] >>
     gvs[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
     metis_tac[]) >>
  qexists `j` >> simp[] >> rpt strip_tac >>
  `fn_is_context_entry ctx fn ==> entry_fn_no_params fn` by
    (drule_all fmp_stage_witness_pin >>
     gvs[o1_fn_shape_def]) >>
  gvs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (irule venomExecPropsTheory.MEM_lookup_block >>
     gvs[o1_fn_shape_def, wf_function_def, fn_labels_def]) >>
  metis_tac[fmp_return_root_excluded]
QED

Theorem fmp_return_invoke_local_nonclearing[local]:
  inst.inst_opcode = INVOKE /\
  fmp_lower_inst infos ctx runner sp inst = SOME ([j],sp') /\
  LENGTH j.inst_outputs = LENGTH inst.inst_outputs ==>
  ~fmp_clears_marks infos inst
Proof
  strip_tac >> drule_all fmp_lower_invoke_inst >> strip_tac >> gvs[] >>
  drule fmp_resolve_invoke_some >> strip_tac >>
  gvs[fmpReclaimDefsTheory.fmp_clears_marks_def,
      fmpReclaimDefsTheory.fmp_callee_info_def,
      fmpAnalysisDefsTheory.fmp_invoke_target_def] >>
  qpat_x_assum `(if _ then _ else _) = _` mp_tac >> rw[]
QED

Theorem fmp_return_saved_invoke_nonclearing:
  inst.inst_opcode = INVOKE /\
  (?sp sp'. fmp_lower_inst infos ctx runner sp inst = SOME ([j],sp')) /\
  j.inst_outputs = inst.inst_outputs ==>
  ~fmp_clears_marks infos inst
Proof
  strip_tac >> metis_tac[fmp_return_invoke_local_nonclearing]
QED
