Theory o2RunAssignElimCarry
Ancestors
  o2RunAssignElim o1ContractSue singleUseExpansionSupplySim o2UnitShapeDefs stackPlanTypes
  unitShapeDefs codegenRel assignElimFunction passTransformProofs
  ptrPhiUpdate venomExecutionReplayProps ctxLookupAgreeHelpers o2ScfgOpcodeAbsenceLocal o2ScfgOpcodeAbsenceEarly
  o2Keep2Step o2Keep2Access o2FmpFrameInvariant contextActiveInstProps dretDesugarDefs
  stateEquiv instIdxIndep runInstsExecBlockProps o1FrameLockstep
  o2AssignElimStop o2AssignElimRevert lowerDloadSafetyAmbient o2AssignElimGhost o2AssignElimCopyRun ptrSafeRun o2AssignElimWindow o2AssignElimAnchor o2RunKeepBoundary o2PtrRunDriver o2PtrRow taintAgreeReadWindow
  o1PassContract o2PassContract assignElimDefs passSharedDefs
  assignElimReach assignElimStep assignElimPassProofs venomWf
  venomInst venomState venomExecSemantics ptrDiscipline stateFrame
  contextCodegenRel decodeAbortDefs decodeWindowRun decodeWindowStutter decodeStopReach
  lowerDloadDefs unitMemInv o1ContractLowerDloadTaint
  list finite_map pred_set rich_list[qualified] irSupply
  assignElimStructure venomPassDispatcher unitTransformDefs venomFnInstsProofs
  assignElimMap passTransform o2AssignElimPtr frameHistoryCfg
  frameExecutionHistory simplifyCfgDataflow[qualified] venomWfProps
  arithmetic While allocaRemapSSA venomInstProps venomExecProps passSimulationProps
  frameRawProjection concretizePtrCoverageStaticMemReachability
  o2DseStale o2StaleRunCarry[qualified,ignore_grammar]
  frameExecutionPrefix[qualified,ignore_grammar] cseTransformProps[qualified,ignore_grammar]
  o2RemoveUnusedKeepShape[qualified,ignore_grammar] removeUnusedProofs[qualified,ignore_grammar]
  cseDefs[qualified,ignore_grammar] passSharedProps[qualified,ignore_grammar]
  passTransform[qualified,ignore_grammar]

Theorem keep2_idx_result:
  result_equiv (COMPL (set (fn_ir_vars fn) INTER set (fn_ir_vars fn')))
    (result_idx_zero r) (result_idx_zero r') ==>
  keep2_result_rel fn fn' r r'
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[result_idx_zero_def,exec_result_map_def,result_equiv_def,state_equiv_def,
    execution_equiv_def,keep2_state_lookup,execution_frame_def,lookup_var_def,
    keep2_result_rel_def] >> rpt strip_tac >> metis_tac[]
QED

Theorem ae_kept_vars:
  active_inst fn j t ==>
  (!v. MEM (Var v) j.inst_operands ==> MEM v (fn_ir_vars fn)) /\
  (!v. MEM v j.inst_outputs ==> MEM v (fn_ir_vars fn))
Proof
  simp[active_inst_def,fn_ir_vars_member] >>
  metis_tac[EL_MEM,operand_var_in_inst_uses]
QED

Theorem ae_eval_operands_map:
  !ops. (!op. MEM op ops ==> eval_operand (f op) t = eval_operand op s) ==>
  eval_operands (MAP f ops) t = eval_operands ops s
Proof
  Induct >> simp[eval_operands_def,DISJ_IMP_THM,FORALL_AND_THM]
QED

Theorem ae_param_subst[local]:
  inst_wf i /\ i.inst_opcode = PARAM ==>
  (subst_operands_map m i).inst_operands = i.inst_operands
Proof
  strip_tac >> fs[inst_wf_def] >>
  simp[subst_operands_map_def,subst_op_map_def]
QED

Theorem ae_keep2_inputs[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  frame_reachable F vs C stk PG G tn fn i s /\
  ae_keep2_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  inst_wf i /\ i.inst_opcode <> DRET /\ i.inst_opcode <> PHI /\
  fn' = assign_elim_function fn /\ active_inst fn i s /\ active_inst fn' j t /\
  PG = PG' /\ keep2_state_agrees fn fn' s t /\ keep2_ghosts fn fn' G tn G' tn' /\
  s.vs_gas_readings = t.vs_gas_readings /\ execution_frame s = execution_frame t /\
  j = subst_operands_map (assign_elim_copies fn) i /\
  (!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn)) /\
  (!v. MEM (Var v) j.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
  (!v. MEM v i.inst_outputs ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
  (!op. MEM op i.inst_operands ==>
       eval_operand (subst_op_map (assign_elim_copies fn) op) t = eval_operand op s /\
       op_prov G' (subst_op_map (assign_elim_copies fn) op) = op_prov G op /\
       op_taint tn' (subst_op_map (assign_elim_copies fn) op) = op_taint tn op) /\
  (?s0. fn_entry_state fn s0 /\ frame_reach C fn s0 i s)

Proof
  strip_tac >> drule frame_reachable_functions_member >> strip_tac >>
  `EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ ctx_wf C /\
   wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\ no_dret fn` by
    fs[o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM,
       o1_run_state_ok_def,o1_initial_state_ok_def] >>
  drule_all ae_frame_reach_value >> strip_tac >>
  `active_inst fn i s` by metis_tac[o1PassLiftTheory.frame_reach_active] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i` by
    (irule ld_active_lookup >> fs[fn_labels_def]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  `i.inst_opcode <> PHI` by metis_tac[frame_reachable_no_phi] >>
  `inst_wf i /\ i.inst_opcode <> DRET` by
    (fs[no_dret_def,fn_inst_wf_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  `lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\ active_inst fn' j t /\
   PG = PG' /\ keep2_state_agrees fn fn' s t /\ keep2_ghosts fn fn' G tn G' tn' /\
   j.inst_id = i.inst_id /\ s.vs_gas_readings = t.vs_gas_readings` by
    fs[ae_keep2_pair_def,keep2_pair_def,keep2_frames_agree_def,keep_paired_def] >>
  drule ae_stage_functions >> strip_tac >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  `!f. (assign_elim_function f).fn_name = f.fn_name` by
    simp[assign_elim_function_def,function_map_transform_def] >>
  `fn' = assign_elim_function fn` by
    (qpat_x_assum `lookup_function fn.fn_name C'.ctx_functions = SOME fn'` mp_tac >>
     simp[lookup_function_map]) >>
  `ALL_DISTINCT (fn_labels fn')` by fs[assignElimPreserveTheory.pin_labels] >>
  `?bb'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    t.vs_inst_idx < LENGTH bb'.bb_instructions /\ EL t.vs_inst_idx bb'.bb_instructions = j` by
    (irule ld_active_lookup >> fs[fn_labels_def]) >>
  `t.vs_current_bb = bb.bb_label` by fs[keep2_state_agrees_def] >>
  `j = subst_operands_map (assign_elim_copies fn) i` by
    (mp_tac (Q.INST [`n` |-> `t.vs_inst_idx`,`fn` |-> `fn`,
       `k` |-> `s.vs_inst_idx`,`bb` |-> `bb`,`bb'` |-> `bb'`] ae_stop_position) >>
     impl_tac >- metis_tac[] >> metis_tac[]) >>
  `!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn)` by metis_tac[ae_target_vars_source] >>
  `(!v. MEM (Var v) j.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
   (!v. MEM v i.inst_outputs ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn'))` by
    (drule ae_kept_vars >> fs[subst_operands_map_def] >> metis_tac[]) >>
  `execution_frame s = execution_frame t` by metis_tac[keep2_state_full_frame] >>
  `s.vs_labels = t.vs_labels` by metis_tac[execution_frame_fields] >>
  `!op. MEM op i.inst_operands ==>
       eval_operand (subst_op_map (assign_elim_copies fn) op) t = eval_operand op s /\
       op_prov G' (subst_op_map (assign_elim_copies fn) op) = op_prov G op /\
       op_taint tn' (subst_op_map (assign_elim_copies fn) op) = op_taint tn op` by
    (rpt strip_tac >>
     `eval_operand (subst_op_map (assign_elim_copies fn) op) s = eval_operand op s /\
      op_prov G (subst_op_map (assign_elim_copies fn) op) = op_prov G op /\
      op_taint tn (subst_op_map (assign_elim_copies fn) op) = op_taint tn op` by
       (irule ae_copy_agree >> metis_tac[]) >>
     `MEM (subst_op_map (assign_elim_copies fn) op) j.inst_operands` by
       (simp[subst_operands_map_def,MEM_MAP] >> metis_tac[]) >>
     Cases_on `subst_op_map (assign_elim_copies fn) op` >>
     fs[eval_operand_def,op_prov_def,op_taint_def,var_taint_def,
       keep2_state_lookup,keep2_ghosts_def] >> metis_tac[]) >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem ae_keep2_step:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  frame_reachable F vs C stk PG G tn fn i s /\
  ae_keep2_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  j = subst_operands_map (assign_elim_copies fn) i /\
  (j.inst_opcode <> INVOKE ==>
   !fuel.
     keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel C' j t) /\
     (!s1 t1. step_inst fuel C i s = OK s1 /\ step_inst fuel C' j t = OK t1 ==>
        s1.vs_gas_readings = t1.vs_gas_readings /\
        keep2_ghosts fn fn' (step_prov PG G i s1) (step_taint i s s1 tn)
          (step_prov PG' G' j t1) (step_taint j t t1 tn')) /\
     (!v1 s1 v2 t1. step_inst fuel C i s = IntRet v1 s1 /\
        step_inst fuel C' j t = IntRet v2 t1 ==>
        s1.vs_gas_readings = t1.vs_gas_readings) /\
     (!h h'. step_inst fuel C i s = Halt h /\ step_inst fuel C' j t = Halt h' ==>
        step_taint j t h' tn' with t_var := FEMPTY =
          step_taint i s h tn with t_var := FEMPTY /\
        ret_taint tn' j t = ret_taint tn i s)) /\
  (!nm ops. decode_invoke i = SOME (nm,ops) ==>
     ?ops'. decode_invoke j = SOME (nm,ops') /\
            eval_operands ops' t = eval_operands ops s /\
            MAP (op_prov G') ops' = MAP (op_prov G) ops)
Proof
  strip_tac >>
  drule_all ae_keep2_inputs >> strip_tac >>
  conj_tac >- simp[] >>
  `j.inst_opcode = i.inst_opcode` by simp[subst_operands_map_def] >>
  `i.inst_opcode = PARAM ==> j.inst_operands = i.inst_operands` by
    metis_tac[ae_param_subst] >>
  conj_tac
  >- (strip_tac >> gen_tac >>
      `step_inst fuel C j s = step_inst fuel C i s` by
        metis_tac[assign_elim_reached_subst_step] >>
      `step_inst fuel C' j t = step_inst fuel C j t` by simp[step_inst_non_invoke] >>
      `result_equiv (COMPL (set (fn_ir_vars fn) INTER set (fn_ir_vars fn')))
        (result_idx_zero (step_inst fuel C i s)) (result_idx_zero (step_inst fuel C' j t))` by
        metis_tac[keep2_step_result] >>
      drule keep2_result_full_frame >> strip_tac >>
      conj_tac >- metis_tac[keep2_idx_result] >>
      conj_tac
      >- (rpt strip_tac >>
          `keep2_state_agrees fn fn' s1 t1 /\ execution_frame s1 = execution_frame t1 /\
            s1.vs_gas_readings = t1.vs_gas_readings` by metis_tac[] >> simp[] >>
          mp_tac (Q.INST [`fn` |-> `fn`,`fn'` |-> `fn'`,`i` |-> `i`,`j` |-> `j`,
            `f` |-> `subst_op_map (assign_elim_copies fn)`,`PG` |-> `PG`,
            `s` |-> `s`,`t` |-> `t`,`s1` |-> `s1`,`t1` |-> `t1`,
            `G` |-> `G`,`G'` |-> `G'`,`tn` |-> `tn`,`tn'` |-> `tn'`]
            keep2_step_ghosts) >>
          impl_tac >- (fs[keep2_state_lookup,subst_operands_map_def] >> metis_tac[]) >>
          fs[]) >>
      conj_tac >- metis_tac[] >>
      rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
      `execution_frame h = execution_frame h'` by metis_tac[] >>
      `tn' with t_var := FEMPTY = tn with t_var := FEMPTY` by fs[keep2_ghosts_def] >>
      mp_tac (Q.INST [`i` |-> `i`,`j` |-> `j`,
        `f` |-> `subst_op_map (assign_elim_copies fn)`,`s` |-> `s`,`t` |-> `t`,
        `s1` |-> `h`,`t1` |-> `h'`,`tn` |-> `tn`,`tn'` |-> `tn'`]
        keep2_taint_step) >>
      impl_tac >- (fs[subst_operands_map_def] >> metis_tac[]) >> simp[]) >>
  rpt strip_tac >>
  `i.inst_operands = Label nm::ops` by
    (qpat_x_assum `decode_invoke i = SOME (nm,ops)` mp_tac >>
     Cases_on `i.inst_operands` >> simp[decode_invoke_def] >>
     Cases_on `h` >> simp[]) >>
  qexists_tac `MAP (subst_op_map (assign_elim_copies fn)) ops` >>
  simp[decode_invoke_def,subst_operands_map_def,subst_op_map_def] >>
  conj_tac
  >- (irule ae_eval_operands_map >> fs[]) >>
  simp[MAP_MAP_o] >> irule MAP_CONG >> simp[] >> fs[]
QED

Theorem ae_available_defined[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  idx < LENGTH bb.bb_instructions /\
  def_available_at fn bb (SOME (EL idx bb.bb_instructions)) v /\
  sue_boundary_defined fn bb idx s ==>
  v IN FDOM s.vs_vars
Proof
  strip_tac >> fs[def_available_at_def,sue_boundary_defined_def] >>
  Cases_on `def_bb.bb_label = bb.bb_label`
  >- (`def_bb = bb` by metis_tac[venomExecProofsTheory.same_label_same_block] >> gvs[] >>
      `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
      `j = idx` by metis_tac[venomExecProofsTheory.inst_ids_el_eq] >> gvs[] >>
      first_x_assum irule >> simp[] >> metis_tac[]) >>
  fs[strict_dom_vars_defined_def] >> metis_tac[]
QED

Theorem ae_source_deleted_ghost[local]:
  keep2_ghosts fn fn' G tn G' tn' /\
  i.inst_opcode = ASSIGN /\ i.inst_outputs = [x] /\ i.inst_operands = [op] /\
  ~MEM x (fn_ir_vars fn') ==>
  keep2_ghosts fn fn' (step_prov PG G i (update_var x w s))
    (step_taint i s (update_var x w s) tn) G' tn'
Proof
  strip_tac >>
  `new_site_bytes s (update_var x w s) = {}` by
    (simp[new_site_bytes_def,update_var_def,EXTENSION,flookup_thm] >> metis_tac[]) >>
  fs[keep2_ghosts_def] >>
  simp[step_prov_def,step_taint_def,FLOOKUP_set_prov,FLOOKUP_set_var_taint,
    mem_taint_def,step_writes_def,source_memory_write_ranges_def,
    written_taint_def,range_bytes_def,store_taint_def,imm_taint_def,
    adopt_reset_def,update_var_def] >>
  rpt strip_tac
  >- (Cases_on `MEM v (fn_ir_vars fn')` >> simp[] >> metis_tac[])
  >- (Cases_on `v = x` >> gvs[]) >>
  fs[update_var_def,taint_component_equality]
QED

Theorem ae_assign_not_label[local]:
  inst_shape_ok_at ShapeO2 i /\ i.inst_opcode = ASSIGN /\
  i.inst_operands = [op] ==> ~is_label_operand op
Proof
  strip_tac >> fs[inst_shape_ok_at_def] >>
  qpat_x_assum `o2_label_positions_ok i` mp_tac >>
  simp[o2_label_positions_ok_def] >>
  simp[label_positions_ok_def]
QED

Theorem ae_keep2_stutter:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\
  ae_deleted fn i /\
  keep2_frames_agree C' keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  s.vs_gas_readings = t.vs_gas_readings ==>
  ?s1. (!fuel. step_inst fuel C i s = OK s1) /\
       s1.vs_gas_readings = s.vs_gas_readings /\
       !i2. active_inst fn i2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) ==>
            keep2_frames_agree C' keep_paired stk PG
              (step_prov PG G i s1) (step_taint i s s1 tn) fn i2
              (s1 with vs_inst_idx := SUC s.vs_inst_idx)
              stk' PG' G' tn' fn' j t
Proof
  strip_tac >> drule frame_reachable_functions_member >> strip_tac >>
  `EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ ctx_wf C /\
   wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
   fn_shape_ok_at ShapeO2 fn` by
    fs[o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM,
       o1_run_state_ok_def,o1_initial_state_ok_def] >>
  drule_all ae_frame_reach_value >> strip_tac >>
  drule sue_frame_reach_defined >> strip_tac >>
  `sue_frame_defined fn s` by metis_tac[] >>
  fs[active_inst_def] >>
  `MEM i bb.bb_instructions /\ fn_reachable fn bb.bb_label /\
    sue_boundary_defined fn bb s.vs_inst_idx s` by
    (fs[sue_frame_defined_def] >> metis_tac[EL_MEM]) >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  `i.inst_opcode = ASSIGN /\ ?x op. i.inst_outputs = [x] /\ i.inst_operands = [op]` by
    metis_tac[assign_elim_forwardable_shape,ae_deleted_def] >>
  `~is_label_operand op` by
    (irule ae_assign_not_label >> fs[fn_shape_ok_at_def,EVERY_MEM] >> metis_tac[]) >>
  `!v. op = Var v ==> v IN FDOM s.vs_vars` by
    (rpt strip_tac >>
     `def_available_at fn bb (SOME i) v` by
       (irule def_on_all_paths_available >> simp[] >>
        qpat_x_assum `fn_defs_reach_uses fn` mp_tac >> simp[fn_defs_reach_uses_def] >>
        disch_then (qspecl_then [`bb`,`i`] mp_tac) >> simp[]) >>
     irule ae_available_defined >> metis_tac[]) >>
  `?w. eval_operand op s = SOME w` by
    (Cases_on `op` >> gvs[eval_operand_def,is_label_operand_def,lookup_var_def,FLOOKUP_DEF]) >>
  `lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
   keep2_ghosts fn fn' G tn G' tn' /\ keep2_state_agrees fn fn' s t` by
    fs[keep2_frames_agree_def] >>
  drule ae_stage_functions >> strip_tac >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  `!f. (assign_elim_function f).fn_name = f.fn_name` by
    simp[assign_elim_function_def,function_map_transform_def] >>
  `fn' = assign_elim_function fn` by
    (qpat_x_assum `lookup_function fn.fn_name C'.ctx_functions = SOME fn'` mp_tac >>
     simp[lookup_function_map]) >>
  `~MEM x (fn_ir_vars fn')` by
    (qpat_x_assum `fn' = assign_elim_function fn` SUBST_ALL_TAC >>
     irule ae_deleted_var_absent >> metis_tac[MEM]) >>
  qexists_tac `update_var x w s` >>
  conj_tac >- simp[step_inst_non_invoke,step_inst_base_def] >>
  conj_tac >- simp[update_var_def] >>
  rpt gen_tac >> strip_tac >>
  `keep2_state_agrees fn fn' (update_var x w s with vs_inst_idx := SUC s.vs_inst_idx) t` by
    (fs[keep2_state_lookup,execution_frame_def,update_var_def,lookup_var_def,FLOOKUP_UPDATE] >>
     rpt strip_tac >> metis_tac[]) >>
  `keep2_ghosts fn fn' (step_prov PG G i (update_var x w s))
       (step_taint i s (update_var x w s) tn) G' tn'` by
    (irule ae_source_deleted_ghost >> metis_tac[]) >>
  fs[keep2_frames_agree_def]
QED

Theorem keep2_alloc_bound_ok:
  keep2_state_agrees fn fn' s t ==> alloc_bound_ok s t
Proof
  simp[keep2_state_agrees_def, execution_frame_def,
       venom_state_component_equality, alloc_bound_ok_def,
       allocas_from_def, allocas_below_fmp_def] >> metis_tac[]
QED

Theorem ae_pullback_advance_history:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\ o2_src_pre D lo C vs ==>
  !n stk PG G tn fn i s hs h stk' PG' G' tn' fn' j t bb k.
    n = k - s.vs_inst_idx /\
    frame_history vs C stk PG G tn fn i s hs h /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn i s /\
    active_inst fn i s /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    s.vs_inst_idx <= k /\ k < LENGTH bb.bb_instructions /\
    keep_paired (EL k bb.bb_instructions) j /\
    (!p. s.vs_inst_idx <= p /\ p < k ==> ae_deleted fn (EL p bb.bb_instructions)) /\
    keep2_frames_agree C' keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    s.vs_gas_readings = t.vs_gas_readings ==>
    pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
      (ae_keep2_pair C') stk' PG' G' tn' fn' j t /\
    (j.inst_opcode = (EL k bb.bb_instructions).inst_opcode ==>
      (decode_stop G' tn' fn' t /\ !stale. dse_stale_access_ok stale j t) \/
      ?G2 tn2 u extra.
        frame_history vs C stk PG G2 tn2 fn (EL k bb.bb_instructions) u hs (h ++ extra) /\
        frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
          vs C stk PG G2 tn2 fn (EL k bb.bb_instructions) u /\
        ae_keep2_pair C' stk PG G2 tn2 fn (EL k bb.bb_instructions) u
          stk' PG' G' tn' fn' j t /\
        (!v. MEM v (fn_ir_vars fn') /\ v IN dse_stale_vars fn PG h ==>
             v IN dse_stale_vars fn PG (h ++ extra)))
Proof
  strip_tac >> completeInduct_on `n` >> rpt gen_tac >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `active_inst fn' j t /\ keep2_state_agrees fn fn' s t` by fs[keep2_frames_agree_def] >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn` by fs[o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  `EL s.vs_inst_idx bb.bb_instructions = i` by
    (fs[active_inst_def] >> `bb' = bb` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
     gvs[]) >>
  Cases_on `decode_stop G tn fn s`
  >- (`decode_stop G' tn' fn' t` by
        (drule_all ae_stop_transfer >> simp[stop_transfer_prefix_def] >>
         disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,
           `stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`,`bb`,`k`] mp_tac) >>
         simp[]) >>
      conj_tac
      >- (simp[pullback_or_stopped_def] >>
          disj2_tac >> qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] >>
          metis_tac[keep2_alloc_bound_ok]) >>
      Cases_on `s.vs_inst_idx = k`
      >- (fs[] >> strip_tac >> disj2_tac >> qexistsl_tac [`G`,`tn`,`s`,`[]`] >>
          fs[ae_keep2_pair_def,keep2_pair_def]) >>
      `s.vs_inst_idx < k` by decide_tac >>
      `ae_deleted fn i` by metis_tac[LESS_EQ_REFL] >>
      `i.inst_opcode = ASSIGN` by metis_tac[ae_deleted_def,assign_elim_forwardable_shape] >>
      strip_tac >> disj1_tac >> simp[] >>
      `decode_abort_prefix_at bb s` by metis_tac[decode_stop_at_block] >>
      `get_instruction bb s.vs_inst_idx = SOME i` by simp[get_instruction_def] >>
      `pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s` by
        (drule decodeAbortDefsTheory.decode_abort_prefix_nonread >> simp[] >> metis_tac[]) >>
      drule decodeAbortDefsTheory.pure_decode_run_first_fault_prefix >> strip_tac >>
      rename1 `decode_fault_at (EL q (DROP s.vs_inst_idx bb.bb_instructions)) (states q)` >>
      `q + s.vs_inst_idx < LENGTH bb.bb_instructions` by fs[LENGTH_DROP] >>
      `EL q (DROP s.vs_inst_idx bb.bb_instructions) = EL (q + s.vs_inst_idx) bb.bb_instructions` by
        simp[rich_listTheory.EL_DROP] >>
      `(EL (q + s.vs_inst_idx) bb.bb_instructions).inst_opcode = ASSERT` by
        (qpat_assum `decode_fault_at _ _` (mp_tac o REWRITE_RULE [decodeAbortDefsTheory.decode_fault_at_def]) >> simp[]) >>
      `k - s.vs_inst_idx <= q` by
        (CCONTR_TAC >> `s.vs_inst_idx <= q + s.vs_inst_idx /\ q + s.vs_inst_idx < k` by decide_tac >>
         `ae_deleted fn (EL (q + s.vs_inst_idx) bb.bb_instructions)` by metis_tac[] >>
         `(EL (q + s.vs_inst_idx) bb.bb_instructions).inst_opcode = ASSIGN` by
           metis_tac[ae_deleted_def,assign_elim_forwardable_shape] >> fs[]) >>
      `EL (k - s.vs_inst_idx) (DROP s.vs_inst_idx bb.bb_instructions) = EL k bb.bb_instructions` by
        simp[rich_listTheory.EL_DROP] >>
      Cases_on `k - s.vs_inst_idx = q`
      >- metis_tac[o2StaleRunCarryTheory.dse_stale_access_ok_window] >>
      `k - s.vs_inst_idx < q` by decide_tac >>
      metis_tac[o2StaleRunCarryTheory.dse_stale_access_ok_window]) >>
  Cases_on `s.vs_inst_idx = k`
  >- (conj_tac
      >- (simp[pullback_or_stopped_def,pullback_at_def] >> disj1_tac >>
          qexistsl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] >> fs[ae_keep2_pair_def,keep2_pair_def]) >>
      strip_tac >> disj2_tac >> qexistsl_tac [`G`,`tn`,`s`,`[]`] >> fs[ae_keep2_pair_def,keep2_pair_def]) >>
  `s.vs_inst_idx < k` by decide_tac >>
  `ae_deleted fn i` by metis_tac[LESS_EQ_REFL] >>
  `i.inst_opcode = ASSIGN` by metis_tac[ae_deleted_def,assign_elim_forwardable_shape] >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by simp[is_terminator_def] >>
  drule_all ae_keep2_stutter >> strip_tac >>
  `s1.vs_current_bb = s.vs_current_bb` by metis_tac[step_preserves_control_flow] >>
  qabbrev_tac `u = s1 with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `i2 = EL (SUC s.vs_inst_idx) bb.bb_instructions` >>
  `active_inst fn i2 u` by (simp[active_inst_def,Abbr`u`,Abbr`i2`] >> qexists_tac `bb` >> simp[]) >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG
    (step_prov PG G i s1) (step_taint i s s1 tn) fn i2 u` by
    (simp[Abbr`u`] >> irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >> metis_tac[]) >>
  `frame_history vs C stk PG (step_prov PG G i s1) (step_taint i s s1 tn) fn i2 u hs (h ++ [(i2,u)])` by
    (simp[Abbr`u`] >> irule frame_history_next >> metis_tac[]) >>
  `keep2_frames_agree C' keep_paired stk PG (step_prov PG G i s1)
    (step_taint i s s1 tn) fn i2 u stk' PG' G' tn' fn' j t` by metis_tac[Abbr`u`] >>
  qpat_x_assum `!m. m < n ==> _` (qspec_then `k - u.vs_inst_idx` mp_tac) >>
  impl_tac >- (simp[Abbr`u`] >> decide_tac) >>
  disch_then (qspecl_then [`stk`,`PG`,`step_prov PG G i s1`,`step_taint i s s1 tn`,
    `fn`,`i2`,`u`,`hs`,`h ++ [(i2,u)]`,`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`,`bb`,`k`] mp_tac) >>
  impl_tac >- (simp[Abbr`u`] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS,arithmeticTheory.LESS_EQ_SUC_REFL]) >>
  strip_tac >> conj_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qpat_assum `j.inst_opcode = (EL k bb.bb_instructions).inst_opcode ==> _`
    (fn th => strip_assume_tac (MATCH_MP th (ASSUME ``j.inst_opcode = (EL k bb.bb_instructions).inst_opcode``)))
  >- (disj1_tac >> simp[]) >>
  disj2_tac >> qexistsl_tac [`G2`,`tn2`,`u'`,`[(i2,u)] ++ extra`] >> PURE_REWRITE_TAC[GSYM APPEND_ASSOC] >> simp[] >>
  `EVERY wf_function C.ctx_functions /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\ ctx_wf C` by
    fs[o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `fn_reachable fn bb.bb_label` by metis_tac[ae_frame_block_reachable] >>
  `MEM i bb.bb_instructions` by metis_tac[EL_MEM,arithmeticTheory.LESS_TRANS] >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  `!f. (assign_elim_function f).fn_name = f.fn_name` by simp[assign_elim_function_def,function_map_transform_def] >>
  `fn' = assign_elim_function fn` by
    (`lookup_function fn.fn_name C'.ctx_functions = SOME fn'` by fs[keep2_frames_agree_def] >>
     drule ae_stage_functions >> strip_tac >>
     qpat_x_assum `lookup_function fn.fn_name C'.ctx_functions = SOME fn'` mp_tac >> simp[lookup_function_map]) >>
  `!v. MEM v (fn_ir_vars fn') ==> ~MEM v i.inst_outputs` by metis_tac[ae_deleted_var_absent] >>
  rpt strip_tac >>
  `v IN dse_stale_vars fn PG (h ++ [(i2,u)])` suffices_by metis_tac[] >>
  qpat_assum `frame_history vs C stk PG G tn fn i s hs h`
    (once_rewrite_tac o single o MATCH_MP dse_stale_vars_append) >>
  simp[dse_stale_step_def] >> rpt (CASE_TAC >> fs[]) >> metis_tac[]
QED

Theorem ae_pullback_advance[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\ o2_src_pre D lo C vs ==>
  !n stk PG G tn fn i s stk' PG' G' tn' fn' j t bb k.
    n = k - s.vs_inst_idx /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn i s /\
    active_inst fn i s /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    s.vs_inst_idx <= k /\ k < LENGTH bb.bb_instructions /\
    keep_paired (EL k bb.bb_instructions) j /\
    (!p. s.vs_inst_idx <= p /\ p < k ==> ae_deleted fn (EL p bb.bb_instructions)) /\
    keep2_frames_agree C' keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    s.vs_gas_readings = t.vs_gas_readings ==>
    pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
      (ae_keep2_pair C') stk' PG' G' tn' fn' j t
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `?hs h. frame_history vs C stk PG G tn fn i s hs h` by
    metis_tac[frame_reachable_has_history,frame_reachable_while_unrestricted] >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`vs` |-> `vs`,
    `rpolicy` |-> `rpolicy`,`view` |-> `view`,`D` |-> `D`,`lo` |-> `lo`]
    ae_pullback_advance_history) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`n`,`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`hs`,`h`,
    `stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`,`bb`,`k`] mp_tac) >> simp[]
QED

Theorem filter_head_position:
  FILTER P (DROP p (xs:instruction list)) = h::ys ==>
  ?k. p <= k /\ k < LENGTH xs /\ EL k xs = h /\
      (!n. p <= n /\ n < k ==> ~P (EL n xs))
Proof
  simp[FILTER_EQ_CONS] >> strip_tac >>
  qexists_tac `p + LENGTH l1` >>
  `LENGTH xs - p = LENGTH l1 + 1 + LENGTH l2` by
    (qpat_x_assum `DROP p xs = _` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[]) >>
  `p + LENGTH l1 < LENGTH xs` by decide_tac >> simp[] >>
  conj_tac
  >- (`EL (LENGTH l1) (DROP p xs) = h` by simp[EL_APPEND_EQN] >>
      mp_tac (Q.ISPECL [`LENGTH (l1:instruction list)`,`p:num`,`xs:instruction list`] EL_DROP) >>
      impl_tac >- decide_tac >> metis_tac[ADD_COMM]) >>
  rpt strip_tac >>
  `n - p < LENGTH l1 /\ p + (n-p) = n` by decide_tac >>
  `EL (n-p) (DROP p xs) = EL (n-p) l1` by simp[EL_APPEND_EQN] >>
  `EL (n-p) (DROP p xs) = EL n xs` by
    (mp_tac (Q.ISPECL [`n-p:num`,`p:num`,`xs:instruction list`] EL_DROP) >>
     impl_tac >- decide_tac >> metis_tac[ADD_COMM]) >>
  `MEM (EL (n-p) l1) l1` by metis_tac[EL_MEM] >>
  fs[FILTER_EQ_NIL,EVERY_MEM] >> metis_tac[]
QED

Theorem ae_pullback_suffix[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn i s /\
  active_inst fn i s /\
  keep2_frames_agree C' keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  s.vs_gas_readings = t.vs_gas_readings /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (?rest. MAP (subst_operands_map (assign_elim_copies fn))
    (FILTER (\i. ~ae_deleted fn i) (DROP s.vs_inst_idx bb.bb_instructions)) = j::rest) ==>
  pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ae_keep2_pair C') stk' PG' G' tn' fn' j t
Proof
  strip_tac >>
  Cases_on `FILTER (\i. ~ae_deleted fn i) (DROP s.vs_inst_idx bb.bb_instructions)` >>
  gvs[] >> drule (SIMP_RULE bool_ss [] (BETA_RULE (Q.INST [`P` |-> `\i. ~ae_deleted fn i`] filter_head_position))) >> strip_tac >>
  `keep_paired (EL k bb.bb_instructions) (subst_operands_map (assign_elim_copies fn) h)` by simp[keep_paired_def,subst_operands_map_def] >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`vs` |-> `vs`,
    `rpolicy` |-> `rpolicy`,`view` |-> `view`,`D` |-> `D`,`lo` |-> `lo`]
    ae_pullback_advance) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`k-s.vs_inst_idx`,`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,
    `stk'`,`PG'`,`G'`,`tn'`,`fn'`,`subst_operands_map (assign_elim_copies fn) h`,`t`,`bb`,`k`] mp_tac) >>
  simp[]
QED

Theorem ae_active_positions[local]:
  wf_function fn /\ fn_inst_wf fn /\ fn' = assign_elim_function fn /\
  active_inst fn i s /\ active_inst fn' j t /\
  s.vs_current_bb = t.vs_current_bb /\ keep_paired i j ==>
  ?bb bb'. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\
    t.vs_inst_idx < LENGTH bb'.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = i /\ EL t.vs_inst_idx bb'.bb_instructions = j /\
    ~ae_deleted fn i /\ j = subst_operands_map (assign_elim_copies fn) i /\
    DROP t.vs_inst_idx bb'.bb_instructions =
      MAP (subst_operands_map (assign_elim_copies fn))
        (FILTER (\i. ~ae_deleted fn i) (DROP s.vs_inst_idx bb.bb_instructions))
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn) /\ ALL_DISTINCT (fn_labels fn')` by
    fs[wf_function_def,assignElimPreserveTheory.pin_labels] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i` by
    (irule ld_active_lookup >> fs[fn_labels_def]) >>
  `?bb'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    t.vs_inst_idx < LENGTH bb'.bb_instructions /\ EL t.vs_inst_idx bb'.bb_instructions = j` by
    (irule ld_active_lookup >> fs[fn_labels_def]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  qexistsl_tac [`bb`,`bb'`] >> simp[] >>
  mp_tac (Q.INST [`n` |-> `t.vs_inst_idx`,`fn` |-> `fn`,`k` |-> `s.vs_inst_idx`,
    `bb` |-> `bb`,`bb'` |-> `bb'`] ae_stop_position) >>
  impl_tac >- (fs[keep_paired_def] >> metis_tac[]) >> simp[]
QED

Theorem ae_matched_fn[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  ctx_wf C /\ MEM fn C.ctx_functions /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  fn' = assign_elim_function fn
Proof
  strip_tac >> drule ae_stage_functions >> strip_tac >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  `!f. (assign_elim_function f).fn_name = f.fn_name` by
    simp[assign_elim_function_def,function_map_transform_def] >>
  qpat_x_assum `lookup_function fn.fn_name C'.ctx_functions = SOME fn'` mp_tac >>
  simp[lookup_function_map]
QED

Theorem ae_pullback_next_history:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  frame_history vs C stk PG G tn fn i s hs h /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG G tn fn i s /\
  ~decode_stop G tn fn s /\ ae_keep2_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ae_keep2_pair C') stk' PG' (step_prov PG' G' j t1)
    (step_taint j t t1 tn') fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx) /\
  ((decode_stop (step_prov PG' G' j t1) (step_taint j t t1 tn') fn'
       (t1 with vs_inst_idx := SUC t.vs_inst_idx) /\
    !stale. dse_stale_access_ok stale j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx)) \/
   ?G2 tn2 i2 u extra s1.
     step_inst fuel C i s = OK s1 /\
     j = subst_operands_map (assign_elim_copies fn) i /\
     j2 = subst_operands_map (assign_elim_copies fn) i2 /\
     frame_history vs C stk PG G2 tn2 fn i2 u hs (h ++ extra) /\
     frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
       vs C stk PG G2 tn2 fn i2 u /\
     ae_keep2_pair C' stk PG G2 tn2 fn i2 u stk' PG'
       (step_prov PG' G' j t1) (step_taint j t t1 tn') fn' j2
       (t1 with vs_inst_idx := SUC t.vs_inst_idx) /\
     (!v. MEM v (fn_ir_vars fn') /\ v IN dse_stale_step G (dse_stale_vars fn PG h) i s ==>
          v IN dse_stale_vars fn PG (h ++ extra)))

Proof
  strip_tac >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `ctx_wf C /\ wf_function fn /\ fn_inst_wf fn /\ EVERY wf_function C.ctx_functions /\
   vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM,o1_run_state_ok_def,o1_initial_state_ok_def] >>
  drule_all ae_frame_reach_value >> strip_tac >>
  `active_inst fn i s` by metis_tac[o1PassLiftTheory.frame_reach_active] >>
  drule_all ae_keep2_step >> strip_tac >>
  qpat_x_assum `j.inst_opcode <> INVOKE ==> !fuel. _`
    (mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `fuel` strip_assume_tac) >>
  `?s1. step_inst fuel C i s = OK s1` by
    (qpat_x_assum `keep2_result_rel fn fn' _ _` mp_tac >>
     qpat_assum `step_inst fuel C' j t = OK t1` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `step_inst fuel C i s` >> simp[keep2_result_rel_def]) >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by fs[subst_operands_map_def] >>
  `keep2_state_agrees fn fn' s1 t1 /\ s1.vs_gas_readings = t1.vs_gas_readings /\
   keep2_ghosts fn fn' (step_prov PG G i s1) (step_taint i s s1 tn)
     (step_prov PG' G' j t1) (step_taint j t t1 tn')` by
    metis_tac[keep2_result_rel_def] >>
  `lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    keep_paired i j /\ keep2_frames_agree C' keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t` by
    fs[ae_keep2_pair_def,keep2_pair_def,keep2_frames_agree_def] >>
  `s.vs_current_bb = t.vs_current_bb` by fs[keep2_frames_agree_def,keep2_state_agrees_def] >>
  `fn' = assign_elim_function fn` by metis_tac[ae_matched_fn] >>
  drule_all ae_active_positions >> strip_tac >>
  `s1.vs_current_bb = s.vs_current_bb /\ t1.vs_current_bb = t.vs_current_bb` by
    metis_tac[step_preserves_control_flow] >>
  qabbrev_tac `s2 = s1 with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `t2 = t1 with vs_inst_idx := SUC t.vs_inst_idx` >>
  `ALL_DISTINCT (fn_labels fn')` by fs[wf_function_def,assignElimPreserveTheory.pin_labels] >>
  `?b. lookup_block t2.vs_current_bb fn'.fn_blocks = SOME b /\
    t2.vs_inst_idx < LENGTH b.bb_instructions /\ EL t2.vs_inst_idx b.bb_instructions = j2` by
    (irule ld_active_lookup >> fs[fn_labels_def]) >>
  `b = bb'` by (fs[Abbr`t2`] >> metis_tac[optionTheory.SOME_11]) >>
  qpat_x_assum `b = bb'` SUBST_ALL_TAC >>
  `DROP (SUC t.vs_inst_idx) bb'.bb_instructions =
     MAP (subst_operands_map (assign_elim_copies fn))
       (FILTER (\i. ~ae_deleted fn i) (DROP (SUC s.vs_inst_idx) bb.bb_instructions))` by
    (qpat_x_assum `DROP t.vs_inst_idx _ = _` mp_tac >>
     `DROP t.vs_inst_idx bb'.bb_instructions = j::DROP (SUC t.vs_inst_idx) bb'.bb_instructions` by
       metis_tac[rich_listTheory.DROP_CONS_EL] >>
     `DROP s.vs_inst_idx bb.bb_instructions = i::DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
       metis_tac[rich_listTheory.DROP_CONS_EL] >>
     asm_rewrite_tac[] >> simp[]) >>
  `?rest. MAP (subst_operands_map (assign_elim_copies fn))
    (FILTER (\i. ~ae_deleted fn i) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)) = j2::rest` by
    (qexists_tac `DROP (SUC (SUC t.vs_inst_idx)) bb'.bb_instructions` >>
     fs[Abbr`t2`] >> metis_tac[rich_listTheory.DROP_CONS_EL]) >>
  `SUC s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (CCONTR_TAC >> `DROP (SUC s.vs_inst_idx) bb.bb_instructions = []` by simp[DROP_LENGTH_NIL] >>
     gvs[]) >>
  qabbrev_tac `i2 = EL (SUC s.vs_inst_idx) bb.bb_instructions` >>
  `active_inst fn i2 s2` by
    (simp[active_inst_def,Abbr`s2`,Abbr`i2`] >> qexists_tac `bb` >>
     simp[] >> metis_tac[lookup_block_MEM,lookup_block_label]) >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG
    (step_prov PG G i s1) (step_taint i s s1 tn) fn i2 s2` by
    (simp[Abbr`s2`] >>
     irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
     metis_tac[]) >>
  `keep2_state_agrees fn fn' s2 t2` by
    fs[keep2_state_lookup,execution_frame_def,lookup_var_def,Abbr`s2`,Abbr`t2`] >>
  `keep2_frames_agree C' keep_paired stk PG (step_prov PG G i s1) (step_taint i s s1 tn)
    fn i2 s2 stk' PG' (step_prov PG' G' j t1) (step_taint j t t1 tn') fn' j2 t2` by
    (fs[keep2_frames_agree_def,Abbr`t2`] >> metis_tac[]) >>
  Cases_on `FILTER (\i. ~ae_deleted fn i) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` >> fs[] >>
  rename1 `subst_operands_map (assign_elim_copies fn) kept = j2` >>
  drule (SIMP_RULE bool_ss [] (BETA_RULE (Q.INST [`P` |-> `\i. ~ae_deleted fn i`] filter_head_position))) >> strip_tac >>
  `keep_paired (EL k bb.bb_instructions) j2 /\ j2.inst_opcode = (EL k bb.bb_instructions).inst_opcode` by
    (qpat_assum `EL k bb.bb_instructions = kept` SUBST1_TAC >>
     qpat_x_assum `subst_operands_map (assign_elim_copies fn) kept = j2`
       (SUBST_ALL_TAC o SYM) >> simp[subst_operands_map_def,keep_paired_def]) >>
  `frame_history vs C stk PG (step_prov PG G i s1) (step_taint i s s1 tn)
     fn i2 s2 hs (h ++ [(i2,s2)])` by
    (simp[Abbr`s2`] >> irule frame_history_next >> simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`C` |-> `C`,`C'` |-> `C'`,`vs` |-> `vs`,`D` |-> `D`,
    `lo` |-> `lo`,`view` |-> `view`,`rpolicy` |-> `rpolicy`] ae_pullback_advance_history) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`k - s2.vs_inst_idx`,`stk`,`PG`,`step_prov PG G i s1`,
    `step_taint i s s1 tn`,`fn`,`i2`,`s2`,`hs`,`h ++ [(i2,s2)]`,
    `stk'`,`PG'`,`step_prov PG' G' j t1`,`step_taint j t t1 tn'`,`fn'`,`j2`,`t2`,`bb`,`k`] mp_tac) >>
  impl_tac >- gvs[Abbr`s2`,Abbr`t2`] >>
  simp[] >> strip_tac
  >- (disj1_tac >> simp[]) >>
  disj2_tac >>
  rename1 `frame_history vs C stk PG G2 tn2 fn kept arrived hs (_ ++ extra)` >>
  qexistsl_tac [`G2`,`tn2`,`kept`,`arrived`,`(i2,s2)::extra`] >>
  qpat_x_assum `frame_history _ _ _ _ _ _ _ _ _ _ ((h ++ [_]) ++ extra)`
    (mp_tac o ONCE_REWRITE_RULE [rich_listTheory.APPEND_ASSOC_CONS]) >>
  `dse_stale_vars fn PG (h ++ [(i2,s2)]) = dse_stale_step G (dse_stale_vars fn PG h) i s` by
    (qpat_assum `frame_history vs C stk PG G tn fn i s hs h`
       (once_rewrite_tac o single o MATCH_MP dse_stale_vars_append) >> simp[]) >>
  qpat_assum `!v. _ ==> v IN dse_stale_vars fn PG ((h ++ [_]) ++ extra)`
    (assume_tac o ONCE_REWRITE_RULE [rich_listTheory.APPEND_ASSOC_CONS]) >>
  gvs[Abbr`t2`]
QED

Theorem ae_pullback_next[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ae_keep2_pair C') stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel C' j t = OK t1 /\
  active_inst fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ae_keep2_pair C') stk' PG' (step_prov PG' G' j t1)
    (step_taint j t t1 tn') fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  qpat_x_assum `pullback_or_stopped F _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [pullback_or_stopped_def,pullback_at_def]) >>
  fs[] >>
  `?hs h. frame_history vs C stk PG G tn func i s hs h` by
    metis_tac[frame_reachable_has_history,frame_reachable_while_unrestricted] >>
  metis_tac[ae_pullback_next_history]
QED

Theorem keep2_common_phi_update:
  keep2_ghosts fn fn' G tn G' tn' /\
  (!v. MEM v outs ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) ==>
  keep2_ghosts fn fn' (set_prov G outs p) (tn with t_var := set_var_taint tn.t_var outs m)
    (set_prov G' outs p) (tn' with t_var := set_var_taint tn'.t_var outs m)
Proof
  simp[keep2_ghosts_def,FLOOKUP_set_prov,FLOOKUP_set_var_taint,op_taint_def,var_taint_def] >>
  rpt strip_tac >> Cases_on `MEM v outs` >> gvs[] >> metis_tac[]
QED

Theorem ae_same_phi_update:
  keep2_ghosts fn fn' G tn G' tn' /\
  (!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn)) /\
  (!v. MEM v outs ==> MEM v (fn_ir_vars fn')) ==>
  keep2_ghosts fn fn' (set_prov G outs p) (tn with t_var := set_var_taint tn.t_var outs m)
    (set_prov G' outs p) (tn' with t_var := set_var_taint tn'.t_var outs m)
Proof
  metis_tac[keep2_common_phi_update]
QED

Theorem ae_phi_operand_ghost:
  keep2_ghosts fn fn' G tn G' tn' /\
  (!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) ==>
  phi_prov prev G' i = phi_prov prev G i /\ phi_taint prev tn' i = phi_taint prev tn i
Proof
  strip_tac >> Cases_on `prev` >> simp[phi_prov_def,phi_taint_def] >>
  Cases_on `resolve_phi x i.inst_operands` >> simp[] >>
  Cases_on `x'` >> simp[op_prov_def,op_taint_def,var_taint_def] >>
  fs[keep2_ghosts_def] >> metis_tac[venomExecProofsTheory.resolve_phi_MEM_el]
QED

Theorem keep2_common_phi_ghosts:
  !xs. keep2_ghosts fn fn' G tn G' tn' /\
  (!i. MEM i xs /\ i.inst_opcode = PHI ==>
    (!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
    (!v. MEM v i.inst_outputs ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn'))) ==>
  keep2_ghosts fn fn' (phis_prov prev G xs) (tn with t_var := phis_taint prev tn xs)
    (phis_prov prev G' xs) (tn' with t_var := phis_taint prev tn' xs)
Proof
  Induct >> simp[phis_prov_def,phis_taint_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[] >>
  `phi_prov prev G' h = phi_prov prev G h /\ phi_taint prev tn' h = phi_taint prev tn h` by
    (irule ae_phi_operand_ghost >> metis_tac[]) >>
  `keep2_ghosts fn fn' (phis_prov prev G xs) (tn with t_var := phis_taint prev tn xs)
    (phis_prov prev G' xs) (tn' with t_var := phis_taint prev tn' xs)` by metis_tac[] >>
  `!v. MEM v h.inst_outputs ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')` by metis_tac[] >>
  qpat_assum `keep2_ghosts fn fn' (phis_prov prev G xs) _ _ _`
    (fn th => qpat_assum `!v. MEM v h.inst_outputs ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')`
        (mp_tac o Q.INST [`p` |-> `phi_prov prev G h`,`m` |-> `phi_taint prev tn h`] o
         MATCH_MP keep2_common_phi_update o CONJ th)) >>
  simp[]
QED

Theorem ae_same_phi_ghosts[local]:
  !xs. keep2_ghosts fn fn' G tn G' tn' /\
  (!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn)) /\
  (!i. MEM i xs /\ i.inst_opcode = PHI ==>
    (!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
    (!v. MEM v i.inst_outputs ==> MEM v (fn_ir_vars fn'))) ==>
  keep2_ghosts fn fn' (phis_prov prev G xs) (tn with t_var := phis_taint prev tn xs)
    (phis_prov prev G' xs) (tn' with t_var := phis_taint prev tn' xs)
Proof
  metis_tac[keep2_common_phi_ghosts]
QED

Theorem ae_phi_take[local]:
  !xs. EVERY (\i. i.inst_opcode <> PHI) (DROP (phi_prefix_length xs) xs) ==>
    TAKE (phi_prefix_length (FLAT (MAP (assign_elim_inst pv m) xs)))
      (FLAT (MAP (assign_elim_inst pv m) xs)) = TAKE (phi_prefix_length xs) xs
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `h.inst_opcode = PHI`
  >- (`~is_forwardable_assign pv h` by simp[is_forwardable_assign_def] >>
      simp[assign_elim_inst_def,phi_prefix_length_def]) >>
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI) (DROP (phi_prefix_length (h::xs)) (h::xs))` by
    simp[phi_prefix_length_def] >>
  drule pin_phi_prefix >>
  disch_then (qspecl_then [`pv`,`m`,`ARB:venom_state`] mp_tac) >>
  simp[phi_prefix_length_def]
QED

Theorem ae_enter_blocks[local]:
  wf_function fn /\ fn_inst_wf fn /\ fn' = assign_elim_function fn /\
  keep2_state_agrees fn fn' s t /\ s.vs_gas_readings = t.vs_gas_readings /\
  keep2_ghosts fn fn' G tn G' tn' /\
  enters_block fn' t t1 /\ active_inst fn' j t1 ==>
  ?s1 i bb rest. enters_block fn s s1 /\ active_inst fn i s1 /\
    keep2_state_agrees fn fn' s1 t1 /\ s1.vs_gas_readings = t1.vs_gas_readings /\
    keep2_ghosts fn fn' (entry_prov fn s G) (entry_taint_vars fn s tn)
      (entry_prov fn' t G') (entry_taint_vars fn' t tn') /\
    lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb /\
    MAP (subst_operands_map (assign_elim_copies fn))
      (FILTER (\i. ~ae_deleted fn i) (DROP s1.vs_inst_idx bb.bb_instructions)) = j::rest
Proof
  strip_tac >>
  `execution_frame s = execution_frame t` by metis_tac[keep2_state_full_frame] >>
  `s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb` by fs[keep2_state_agrees_def] >>
  fs[enters_block_def] >>
  `?bb0. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb0 /\
    bb = bb0 with bb_instructions :=
      FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) bb0.bb_instructions)` by
    (qpat_x_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb` mp_tac >>
     qpat_assum `fn' = assign_elim_function fn` (fn th => PURE_REWRITE_TAC [th,assign_elim_pin_lookup]) >>
     Cases_on `lookup_block t.vs_current_bb fn.fn_blocks` >> simp[]) >>
  `MEM bb0 fn.fn_blocks /\ bb0.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  `bb_well_formed bb0` by fs[wf_function_def] >>
  drule ao_main_block_nonphi_suffix >> strip_tac >>
  `phi_prefix_length bb.bb_instructions = phi_prefix_length bb0.bb_instructions /\
    DROP (phi_prefix_length bb0.bb_instructions) bb.bb_instructions =
      FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn))
        (DROP (phi_prefix_length bb0.bb_instructions) bb0.bb_instructions)) /\
    eval_phis t bb.bb_instructions = eval_phis t bb0.bb_instructions` by
    (drule pin_phi_prefix >> disch_then
      (qspecl_then [`phi_used_vars fn`,`assign_elim_copies fn`,`t`] strip_assume_tac) >> fs[] >> metis_tac[]) >>
  `TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions =
    TAKE (phi_prefix_length bb0.bb_instructions) bb0.bb_instructions` by
    (qpat_assum `bb = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[] >> irule ae_phi_take >> simp[]) >>
  `MEM bb fn'.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `!i. MEM i bb0.bb_instructions /\ i.inst_opcode = PHI ==> MEM i bb.bb_instructions` by
    (rpt strip_tac >>
     `MEM i (TAKE (phi_prefix_length bb0.bb_instructions) bb0.bb_instructions)` by
       (qpat_assum `MEM i bb0.bb_instructions` mp_tac >>
        PURE_ONCE_REWRITE_TAC [GSYM (Q.ISPECL [`phi_prefix_length bb0.bb_instructions`,
          `bb0.bb_instructions`] TAKE_DROP)] >>
        simp[MEM_APPEND] >> fs[EVERY_MEM] >> metis_tac[]) >>
     metis_tac[rich_listTheory.MEM_TAKE]) >>
  `!i. MEM i bb0.bb_instructions /\ i.inst_opcode = PHI ==>
        (!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
        (!v. MEM v i.inst_outputs ==> MEM v (fn_ir_vars fn'))` by
    (rpt strip_tac >> simp[fn_ir_vars_member] >> metis_tac[operand_var_in_inst_uses]) >>
  `state_equiv (COMPL (set (fn_ir_vars fn) INTER set (fn_ir_vars fn'))) t
      (s with vs_inst_idx := t.vs_inst_idx)` by
    fs[state_equiv_def,execution_equiv_def,keep2_state_lookup,lookup_var_def,execution_frame_def] >>
  `EVERY (\i. i.inst_opcode = PHI ==> !v. MEM (Var v) i.inst_operands ==>
    v NOTIN COMPL (set (fn_ir_vars fn) INTER set (fn_ir_vars fn'))) bb0.bb_instructions` by
    (simp[EVERY_MEM] >> metis_tac[]) >>
  `eval_phis t bb0.bb_instructions = OK s_phi` by metis_tac[] >>
  mp_tac (Q.SPECL [`t`,`s with vs_inst_idx := t.vs_inst_idx`,
    `COMPL (set (fn_ir_vars fn) INTER set (fn_ir_vars fn'))`,`bb0.bb_instructions`,`s_phi`]
    venomExecProofsTheory.eval_phis_state_equiv) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `?p. eval_phis s bb0.bb_instructions = OK p /\
       s2' = p with vs_inst_idx := t.vs_inst_idx` by
    (qpat_x_assum `eval_phis (s with vs_inst_idx := t.vs_inst_idx) _ = _` mp_tac >>
     PURE_REWRITE_TAC [eval_phis_idx] >> Cases_on `eval_phis s bb0.bb_instructions` >>
     simp[exec_result_map_def]) >>
  qabbrev_tac `s1 = p with vs_inst_idx := phi_prefix_length bb0.bb_instructions` >>
  qabbrev_tac `i = EL s1.vs_inst_idx bb0.bb_instructions` >>
  `s1.vs_current_bb = s.vs_current_bb` by
    (simp[Abbr`s1`] >> metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb]) >>
  `active_inst fn i s1` by
    (simp[active_inst_def,Abbr`s1`,Abbr`i`] >> qexists_tac `bb0` >>
     simp[venomExecProofsTheory.phi_prefix_length_lt_wf] >>
     metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb]) >>
  `ALL_DISTINCT (fn_labels fn')` by fs[wf_function_def,assignElimPreserveTheory.pin_labels] >>
  `?b. lookup_block s_phi.vs_current_bb fn'.fn_blocks = SOME b /\
    phi_prefix_length bb.bb_instructions < LENGTH b.bb_instructions /\
    EL (phi_prefix_length bb.bb_instructions) b.bb_instructions = j` by
    (mp_tac (Q.INST [`fn` |-> `fn'`,`inst` |-> `j`,
      `s` |-> `s_phi with vs_inst_idx := phi_prefix_length bb.bb_instructions`] ld_active_lookup) >>
     impl_tac >- (conj_tac >- fs[fn_labels_def] >> metis_tac[]) >> simp[]) >>
  `s_phi.vs_current_bb = t.vs_current_bb` by
    metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb] >>
  `b = bb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `b = bb` SUBST_ALL_TAC >>
  `DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions =
    j::DROP (SUC (phi_prefix_length bb.bb_instructions)) bb.bb_instructions` by
    metis_tac[rich_listTheory.DROP_CONS_EL] >>
  `FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn))
      (DROP (phi_prefix_length bb0.bb_instructions) bb0.bb_instructions)) =
    MAP (subst_operands_map (assign_elim_copies fn))
        (FILTER (\i. ~ae_deleted fn i) (DROP (phi_prefix_length bb0.bb_instructions) bb0.bb_instructions))` by
    (mp_tac (Q.INST [`fn` |-> `fn`,`bb` |-> `bb0`] ae_block_filter) >>
     impl_tac >- simp[] >> disch_then (qspec_then `DROP (phi_prefix_length bb0.bb_instructions) bb0.bb_instructions` mp_tac) >>
     impl_tac >- (rpt strip_tac >> drule rich_listTheory.MEM_DROP_IMP >> simp[]) >> simp[]) >>
  `keep2_state_agrees fn fn' s1 t1 /\ s1.vs_gas_readings = t1.vs_gas_readings` by
    fs[keep2_state_lookup,state_equiv_def,execution_equiv_def,execution_frame_def,lookup_var_def,
      Abbr`s1`] >>
  `keep2_ghosts fn fn' (entry_prov fn s G) (entry_taint_vars fn s tn)
      (entry_prov fn' t G') (entry_taint_vars fn' t tn')` by
    (PURE_REWRITE_TAC [entry_prov_def,entry_taint_vars_def] >>
     qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb0` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb` (fn th => PURE_REWRITE_TAC [th]) >>
     SIMP_TAC (srw_ss()) [] >>
     ONCE_REWRITE_TAC [phis_prov_prefix,phis_taint_prefix] >>
     qpat_assum `TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions = _`
       (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `s.vs_prev_bb = t.vs_prev_bb` (fn th => PURE_REWRITE_TAC [th]) >>
     irule ae_same_phi_ghosts >>
     conj_tac >- (rpt strip_tac >> imp_res_tac rich_listTheory.MEM_TAKE >> metis_tac[]) >>
     conj_tac >- metis_tac[ae_target_vars_source] >> first_assum ACCEPT_TAC) >>
  `enters_block fn s s1` by
    (simp[enters_block_def,Abbr`s1`] >> qexistsl_tac [`bb0`,`p`] >> simp[] >> metis_tac[]) >>
  `lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb0` by metis_tac[] >>
  `s1.vs_inst_idx = phi_prefix_length bb0.bb_instructions` by simp[Abbr`s1`] >>
  qexistsl_tac [`s1`,`i`,`bb0`,`DROP (SUC (phi_prefix_length bb.bb_instructions)) bb.bb_instructions`] >>
  rpt conj_tac >- (qexistsl_tac [`bb0`,`p`] >> simp[Abbr`s1`] >> metis_tac[])
  >- first_assum ACCEPT_TAC >- metis_tac[] >- simp[]
  >- metis_tac[] >- metis_tac[] >>
  qpat_assum `s1.vs_inst_idx = _` (fn th => PURE_REWRITE_TAC [th]) >>
  metis_tac[]
QED

Theorem ae_lookup_back[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  lookup_function name C'.ctx_functions = SOME fn' ==>
  ?f. lookup_function name C.ctx_functions = SOME f /\ fn' = assign_elim_function f
Proof
  strip_tac >> drule ae_stage_functions >> strip_tac >>
  `!f. (assign_elim_function f).fn_name = f.fn_name` by
    simp[assign_elim_function_def,function_map_transform_def] >>
  qpat_x_assum `lookup_function name C'.ctx_functions = SOME fn'` mp_tac >>
  simp[lookup_function_map] >> Cases_on `lookup_function name C.ctx_functions` >> simp[]
QED

Theorem ae_pullback_entry[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\ C'.ctx_entry = SOME name /\
  lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_label fn' = SOME lbl /\
  enters_block fn' (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) t /\
  active_inst fn' j t ==>
  pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ae_keep2_pair C') [] [] FEMPTY entry_taint fn' j t
Proof
  strip_tac >> drule_all ae_lookup_back >> strip_tac >>
  `MEM f C.ctx_functions /\ f.fn_name = name` by
    metis_tac[lookup_function_MEM,ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
  `wf_function f /\ fn_inst_wf f` by
    fs[o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `fn_entry_label f = SOME lbl` by metis_tac[pin_entry_label] >>
  `C.ctx_entry = SOME name` by fs[ctx_pass_stage_def] >>
  qabbrev_tac `z = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `keep2_state_agrees f fn' z z` by simp[keep2_state_agrees_def] >>
  `keep2_ghosts f fn' FEMPTY entry_taint FEMPTY entry_taint` by
    simp[keep2_ghosts_def,entry_taint_def,op_taint_def] >>
  mp_tac (Q.INST [`fn` |-> `f`,`fn'` |-> `fn'`,`s` |-> `z`,`t` |-> `z`,
    `t1` |-> `t`,`j` |-> `j`,`G` |-> `FEMPTY`,`G'` |-> `FEMPTY`,
    `tn` |-> `entry_taint`,`tn'` |-> `entry_taint`] ae_enter_blocks) >>
  impl_tac >- (rpt conj_tac >> simp[keep2_ghosts_def,entry_taint_def,op_taint_def]) >> strip_tac >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    [] [] FEMPTY entry_taint f i s1` by
    (irule frame_reachable_while_entry >> metis_tac[Abbr`z`]) >>
  `fn' = f with fn_blocks := fn'.fn_blocks` by
    simp[assign_elim_function_def,function_map_transform_def] >>
  `keep2_frames_agree C' keep_paired [] [] FEMPTY entry_taint f i s1
    [] [] FEMPTY entry_taint fn' j t` by fs[keep2_frames_agree_def,keep2_ghosts_def,entry_taint_def,op_taint_def] >>
  mp_tac (Q.INST [`fn` |-> `f`,`fn'` |-> `fn'`,`i` |-> `i`,`j` |-> `j`,
    `s` |-> `s1`,`t` |-> `t`,`stk` |-> `[]`,`stk'` |-> `[]`,
    `PG` |-> `[]`,`PG'` |-> `[]`,`G` |-> `FEMPTY`,`G'` |-> `FEMPTY`,
    `tn` |-> `entry_taint`,`tn'` |-> `entry_taint`,`bb` |-> `bb`,
    `C` |-> `C`,`C'` |-> `C'`,`vs` |-> `vs`,`D` |-> `D`,`lo` |-> `lo`,
    `view` |-> `view`,`rpolicy` |-> `rpolicy`] ae_pullback_suffix) >>
  impl_tac >- (rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
    >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
    >- fs[keep2_frames_agree_def,keep2_ghosts_def,entry_taint_def,op_taint_def]
    >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >> qexists_tac `rest` >> first_assum ACCEPT_TAC) >>
  simp[]
QED

Theorem ae_pullback_block[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ae_keep2_pair C') stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  is_terminator j.inst_opcode /\ step_inst fuel C' j t = OK t0 /\
  ~t0.vs_halted /\ enters_block fn' t0 t1 /\ active_inst fn' j2 t1 ==>
  pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ae_keep2_pair C') stk' PG' (entry_prov fn' t0 G')
    (entry_taint_vars fn' t0 tn') fn' j2 t1
Proof
  strip_tac >>
  qpat_x_assum `pullback_or_stopped F _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [pullback_or_stopped_def,pullback_at_def]) >>
  fs[] >>
  `frame_reachable F vs C stk PG G tn func i s` by metis_tac[frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `ctx_wf C /\ wf_function func /\ fn_inst_wf func /\ EVERY wf_function C.ctx_functions /\
   vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM,o1_run_state_ok_def,o1_initial_state_ok_def] >>
  drule_all ae_frame_reach_value >> strip_tac >>
  `active_inst func i s` by metis_tac[o1PassLiftTheory.frame_reach_active] >>
  drule_all ae_keep2_step >> strip_tac >>
  `j.inst_opcode <> INVOKE` by (qpat_assum `is_terminator j.inst_opcode` mp_tac >> rpt (pop_assum kall_tac) >> Cases_on `j.inst_opcode` >> simp[is_terminator_def]) >>
  qpat_x_assum `j.inst_opcode <> INVOKE ==> !fuel. _` mp_tac >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_then (qspec_then `fuel` strip_assume_tac) >>
  `?src_post. step_inst fuel C i s = OK src_post` by
    (qpat_x_assum `keep2_result_rel func fn' _ _` mp_tac >>
     qpat_assum `step_inst fuel C' j t = OK t0` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `step_inst fuel C i s` >> simp[keep2_result_rel_def]) >>
  `is_terminator i.inst_opcode` by fs[subst_operands_map_def] >>
  `keep2_state_agrees func fn' src_post t0 /\ src_post.vs_gas_readings = t0.vs_gas_readings` by
    metis_tac[keep2_result_rel_def] >>
  `~src_post.vs_halted` by fs[keep2_state_agrees_def,execution_frame_def] >>
  `lookup_function func.fn_name C'.ctx_functions = SOME fn' /\ keep2_ghosts func fn' G tn G' tn' /\
   keep2_frames_agree C' keep_paired stk PG G tn func i s stk' PG' G' tn' fn' j t` by
    fs[ae_keep2_pair_def,keep2_pair_def,keep2_frames_agree_def] >>
  `fn' = assign_elim_function func` by metis_tac[ae_matched_fn] >>
  mp_tac (Q.INST [`fn` |-> `func`,`fn'` |-> `fn'`,`s` |-> `src_post`,`t` |-> `t0`,
    `t1` |-> `t1`,`j` |-> `j2`,`G` |-> `G`,`G'` |-> `G'`,`tn` |-> `tn`,`tn'` |-> `tn'`]
    ae_enter_blocks) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C stk PG
    (entry_prov func src_post G) (entry_taint_vars func src_post tn) func i' s1` by
    (irule frame_reachable_while_block >> metis_tac[]) >>
  `keep2_frames_agree C' keep_paired stk PG (entry_prov func src_post G) (entry_taint_vars func src_post tn)
    func i' s1 stk' PG' (entry_prov fn' t0 G') (entry_taint_vars fn' t0 tn') fn' j2 t1` by
    (fs[keep2_frames_agree_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `func`,`fn'` |-> `fn'`,`i` |-> `i'`,`j` |-> `j2`,
    `s` |-> `s1`,`t` |-> `t1`,`stk` |-> `stk`,`stk'` |-> `stk'`,
    `PG` |-> `PG`,`PG'` |-> `PG'`,`G` |-> `entry_prov func src_post G`,`G'` |-> `entry_prov fn' t0 G'`,
    `tn` |-> `entry_taint_vars func src_post tn`,`tn'` |-> `entry_taint_vars fn' t0 tn'`,
    `bb` |-> `bb`,`C` |-> `C`,`C'` |-> `C'`,`vs` |-> `vs`,
    `D` |-> `D`,`lo` |-> `lo`,`view` |-> `view`,`rpolicy` |-> `rpolicy`] ae_pullback_suffix) >>
  impl_tac >- metis_tac[] >> simp[]
QED

Theorem ae_pullback_call[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ae_keep2_pair C') stk' PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\ j.inst_opcode = INVOKE /\
  decode_invoke j = SOME (nm,ops') /\ lookup_function nm C'.ctx_functions = SOME child' /\
  eval_operands ops' t = SOME args /\ setup_callee child' args t = SOME cs /\
  enters_block child' cs t1 /\ active_inst child' j2 t1 ==>
  pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ae_keep2_pair C')
    (<| cf_fn := fn'; cf_inst := j; cf_state := t; cf_params := PG'; cf_prov := G'; cf_tvar := tn'.t_var |> :: stk')
    (MAP (op_prov G') ops') FEMPTY (tn' with t_var := FEMPTY) child' j2 t1
Proof
  strip_tac >> drule_all ae_lookup_back >> strip_tac >>
  rename1 `lookup_function nm C.ctx_functions = SOME child` >>
  qpat_x_assum `pullback_or_stopped F _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [pullback_or_stopped_def,pullback_at_def]) >> fs[] >>
  `frame_reachable F vs C stk PG G tn func i s` by metis_tac[frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `MEM child C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `ctx_wf C /\ wf_function func /\ fn_inst_wf func /\ EVERY wf_function C.ctx_functions /\
   wf_function child /\ fn_inst_wf child /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM,o1_run_state_ok_def,o1_initial_state_ok_def] >>
  drule_all ae_frame_reach_value >> strip_tac >>
  `active_inst func i s` by metis_tac[o1PassLiftTheory.frame_reach_active] >>
  drule_all ae_keep2_step >> strip_tac >>
  `i.inst_opcode = INVOKE` by fs[subst_operands_map_def] >>
  `inst_wf i` by (fs[fn_inst_wf_def,active_inst_def] >> metis_tac[EL_MEM]) >>
  `?name ops. decode_invoke i = SOME (name,ops)` by
    (qpat_assum `inst_wf i` mp_tac >> PURE_REWRITE_TAC [inst_wf_def] >>
     qpat_assum `i.inst_opcode = INVOKE` (fn th => PURE_REWRITE_TAC [th]) >>
     SIMP_TAC (srw_ss()) [] >> strip_tac >> simp[decode_invoke_def]) >>
  `?aops. decode_invoke j = SOME (name,aops) /\ eval_operands aops t = eval_operands ops s /\
    MAP (op_prov G') aops = MAP (op_prov G) ops` by metis_tac[] >>
  `name = nm /\ aops = ops'` by metis_tac[optionTheory.SOME_11,pairTheory.PAIR_EQ] >>
  `decode_invoke i = SOME (nm,ops) /\ eval_operands ops s = SOME args /\
    MAP (op_prov G') ops' = MAP (op_prov G) ops` by metis_tac[] >>
  `s.vs_gas_readings = t.vs_gas_readings /\ keep2_state_agrees func fn' s t /\
    keep2_ghosts func fn' G tn G' tn' /\ keep_paired i j /\
    keep2_frames_agree C' keep_paired stk PG G tn func i s stk' PG' G' tn' fn' j t` by
    fs[ae_keep2_pair_def,keep2_pair_def,keep2_frames_agree_def] >>
  `execution_frame s = execution_frame t` by metis_tac[keep2_state_full_frame] >>
  `setup_callee child args s = SOME cs` by
    metis_tac[o1PassLiftTheory.setup_callee_execution_frame,pin_entry_label] >>
  `keep2_state_agrees child child' cs cs` by simp[keep2_state_agrees_def] >>
  `tn' with t_var := FEMPTY = tn with t_var := FEMPTY` by fs[keep2_ghosts_def] >>
  `keep2_ghosts child child' FEMPTY (tn with t_var := FEMPTY) FEMPTY (tn' with t_var := FEMPTY)` by
    simp[keep2_ghosts_def,op_taint_def] >>
  mp_tac (Q.INST [`fn` |-> `child`,`fn'` |-> `child'`,`s` |-> `cs`,`t` |-> `cs`,
    `t1` |-> `t1`,`j` |-> `j2`,`G` |-> `FEMPTY`,`G'` |-> `FEMPTY`,
    `tn` |-> `tn with t_var := FEMPTY`,`tn'` |-> `tn' with t_var := FEMPTY`] ae_enter_blocks) >>
  impl_tac >- (rpt conj_tac >> simp[keep2_ghosts_def,op_taint_def]) >> strip_tac >>
  qabbrev_tac `frame = <| cf_fn := func; cf_inst := i; cf_state := s; cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |>` >>
  qabbrev_tac `frame' = <| cf_fn := fn'; cf_inst := j; cf_state := t; cf_params := PG'; cf_prov := G'; cf_tvar := tn'.t_var |>` >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C
     (frame::stk) (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY) child i' s1` by
    (simp[Abbr`frame`] >> irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >> metis_tac[]) >>
  `child.fn_name = nm` by metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
  `child' = child with fn_blocks := child'.fn_blocks` by
    simp[assign_elim_function_def,function_map_transform_def] >>
  `keep2_frames_agree C' keep_paired (frame::stk) (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY)
    child i' s1 (frame'::stk') (MAP (op_prov G') ops') FEMPTY (tn' with t_var := FEMPTY) child' j2 t1` by
    (fs[keep2_frames_agree_def,Abbr`frame`,Abbr`frame'`,keep2_ghosts_def,op_taint_def,entry_taint_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `child`,`fn'` |-> `child'`,`i` |-> `i'`,`j` |-> `j2`,
    `s` |-> `s1`,`t` |-> `t1`,`stk` |-> `frame::stk`,`stk'` |-> `frame'::stk'`,
    `PG` |-> `MAP (op_prov G) ops`,`PG'` |-> `MAP (op_prov G') ops'`,
    `G` |-> `FEMPTY`,`G'` |-> `FEMPTY`,`tn` |-> `tn with t_var := FEMPTY`,`tn'` |-> `tn' with t_var := FEMPTY`,
    `bb` |-> `bb`,`C` |-> `C`,`C'` |-> `C'`,`vs` |-> `vs`,
    `D` |-> `D`,`lo` |-> `lo`,`view` |-> `view`,`rpolicy` |-> `rpolicy`] ae_pullback_suffix) >>
  impl_tac >- (rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
    >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
    >- (fs[keep2_frames_agree_def,Abbr`frame`,Abbr`frame'`,keep2_ghosts_def,op_taint_def,entry_taint_def] >> metis_tac[])
    >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >> qexists_tac `rest` >> first_assum ACCEPT_TAC) >>
  simp[Abbr`frame'`]
QED

Theorem keep2_bind_fold:
  !pairs s t. keep2_state_agrees fn fn' s t /\ s.vs_gas_readings = t.vs_gas_readings ==>
  keep2_state_agrees fn fn' (FOLDL (\st (v,w). update_var v w st) s pairs)
    (FOLDL (\st (v,w). update_var v w st) t pairs) /\
  (FOLDL (\st (v,w). update_var v w st) s pairs).vs_gas_readings =
    (FOLDL (\st (v,w). update_var v w st) t pairs).vs_gas_readings
Proof
  Induct >> simp[] >> gen_tac >> PairCases_on `h` >> rpt gen_tac >> strip_tac >>
  first_x_assum irule >> fs[keep2_state_lookup,execution_frame_def,update_var_def,lookup_var_def,FLOOKUP_UPDATE]
QED

Theorem keep2_return_bind:
  keep2_state_agrees fn fn' s t /\ execution_frame e = execution_frame e' /\
  bind_outputs outs ret.iret_values (adopt_return_fmp ret (merge_callee_state t e')) = SOME r' ==>
  ?r. bind_outputs outs ret.iret_values (adopt_return_fmp ret (merge_callee_state s e)) = SOME r /\
      keep2_state_agrees fn fn' r r' /\ r.vs_gas_readings = r'.vs_gas_readings
Proof
  strip_tac >>
  qabbrev_tac `b = adopt_return_fmp ret (merge_callee_state s e)` >>
  qabbrev_tac `b' = adopt_return_fmp ret (merge_callee_state t e')` >>
  `keep2_state_agrees fn fn' b b' /\ b.vs_gas_readings = b'.vs_gas_readings` by
    (Cases_on `ret.iret_adopt_fmp` >>
     fs[Abbr`b`,Abbr`b'`,adopt_return_fmp_def,merge_callee_state_def,keep2_state_lookup,execution_frame_def,lookup_var_def]) >>
  fs[bind_outputs_def,AllCaseEqs()] >>
  mp_tac (Q.INST [`fn` |-> `fn`,`fn'` |-> `fn'`] keep2_bind_fold) >>
  disch_then (qspecl_then [`ZIP (outs,ret.iret_values)`,`b`,`b'`] mp_tac) >> simp[]
QED

Theorem keep2_return_ghosts:
  keep2_ghosts fn fn' H (entry_taint with t_var := v) H' (entry_taint with t_var := v') /\
  tn' with t_var := FEMPTY = tn with t_var := FEMPTY ==>
  keep2_ghosts fn fn' (DRESTRICT H (COMPL (set outs)))
    (tn with t_var := DRESTRICT v (COMPL (set outs)))
    (DRESTRICT H' (COMPL (set outs)))
    (tn' with t_var := DRESTRICT v' (COMPL (set outs)))
Proof
  simp[keep2_ghosts_def,FLOOKUP_DRESTRICT,op_taint_def,var_taint_def] >> rpt strip_tac >>
  rw[] >> metis_tac[]
QED

Theorem ae_after_kept[local]:
  wf_function fn /\ fn_inst_wf fn /\ fn' = assign_elim_function fn /\
  active_inst fn i s /\ active_inst fn' j t /\ s.vs_current_bb = t.vs_current_bb /\
  keep_paired i j /\ s1.vs_current_bb = s.vs_current_bb /\ t1.vs_current_bb = t.vs_current_bb /\
  active_inst fn' j2 (t1 with vs_inst_idx := SUC t.vs_inst_idx) ==>
  j.inst_outputs = i.inst_outputs /\
  ?i2 bb rest. active_inst fn i2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) /\
    lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb /\
    MAP (subst_operands_map (assign_elim_copies fn))
      (FILTER (\i. ~ae_deleted fn i) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)) = j2::rest
Proof
  strip_tac >> drule_all ae_active_positions >> strip_tac >>
  conj_tac >- simp[subst_operands_map_def] >>
  `ALL_DISTINCT (fn_labels fn')` by fs[wf_function_def,assignElimPreserveTheory.pin_labels] >>
  `?b. lookup_block t1.vs_current_bb fn'.fn_blocks = SOME b /\
    SUC t.vs_inst_idx < LENGTH b.bb_instructions /\ EL (SUC t.vs_inst_idx) b.bb_instructions = j2` by
    (mp_tac (Q.INST [`fn` |-> `fn'`,`inst` |-> `j2`,`s` |-> `t1 with vs_inst_idx := SUC t.vs_inst_idx`] ld_active_lookup) >>
     impl_tac >- fs[fn_labels_def] >> simp[]) >>
  `b = bb'` by metis_tac[optionTheory.SOME_11] >> qpat_x_assum `b = bb'` SUBST_ALL_TAC >>
  `DROP (SUC t.vs_inst_idx) bb'.bb_instructions =
     MAP (subst_operands_map (assign_elim_copies fn))
       (FILTER (\i. ~ae_deleted fn i) (DROP (SUC s.vs_inst_idx) bb.bb_instructions))` by
    (qpat_x_assum `DROP t.vs_inst_idx _ = _` mp_tac >>
     `DROP t.vs_inst_idx bb'.bb_instructions = j::DROP (SUC t.vs_inst_idx) bb'.bb_instructions` by
       metis_tac[rich_listTheory.DROP_CONS_EL] >>
     `DROP s.vs_inst_idx bb.bb_instructions = i::DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
       metis_tac[rich_listTheory.DROP_CONS_EL] >> asm_rewrite_tac[] >> simp[]) >>
  `?rest. MAP (subst_operands_map (assign_elim_copies fn))
    (FILTER (\i. ~ae_deleted fn i) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)) = j2::rest` by
    metis_tac[rich_listTheory.DROP_CONS_EL] >>
  `SUC s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (CCONTR_TAC >> `DROP (SUC s.vs_inst_idx) bb.bb_instructions = []` by simp[DROP_LENGTH_NIL] >> gvs[]) >>
  qexistsl_tac [`EL (SUC s.vs_inst_idx) bb.bb_instructions`,`bb`,`rest`] >>
  rpt conj_tac >- (simp[active_inst_def] >> qexists_tac `bb` >> simp[] >> metis_tac[lookup_block_MEM,lookup_block_label]) >>
  metis_tac[]
QED

Theorem ae_pullback_return[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ae_keep2_pair C') (f'::stk') PG' G' tn' fn' j t /\
  active_inst fn' j t /\ ~decode_stop G' tn' fn' t /\
  step_inst fuel C' j t = IntRet ret e' /\
  bind_outputs f'.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f'.cf_state e')) = SOME t1 /\
  active_inst f'.cf_fn j2 (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx) ==>
  pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
    (ae_keep2_pair C') stk' f'.cf_params (DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs)))
    (tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs)))
    f'.cf_fn j2 (t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx)
Proof
  strip_tac >>
  qpat_x_assum `pullback_or_stopped F _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [pullback_or_stopped_def,pullback_at_def]) >> fs[] >>
  `frame_reachable F vs C stk PG G tn func i s` by metis_tac[frame_reachable_while_unrestricted] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `ctx_wf C /\ wf_function func /\ fn_inst_wf func /\ EVERY wf_function C.ctx_functions` by
    fs[o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  mp_tac (Q.SPECL [`vs`,`C`,`stk`,`PG`,`G`,`tn`,`func`,`i`,`s`]
    frameRawProjectionTheory.frame_reachable_prefix_stack) >> simp[] >> strip_tac >>
  `active_inst func i s` by metis_tac[frameExecutionPrefixTheory.execution_prefix_active] >>
  drule_all ae_keep2_step >> strip_tac >>
  `j.inst_opcode <> INVOKE` by metis_tac[step_inst_intret_not_invoke] >>
  qpat_x_assum `j.inst_opcode <> INVOKE ==> !fuel. _` mp_tac >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_then (qspec_then `fuel` strip_assume_tac) >>
  `?e. step_inst fuel C i s = IntRet ret e /\
       execution_frame (e with vs_gas_readings := []) = execution_frame (e' with vs_gas_readings := [])` by
    (qpat_x_assum `keep2_result_rel func fn' _ _` mp_tac >>
     qpat_assum `step_inst fuel C' j t = IntRet ret e'` (fn th => PURE_REWRITE_TAC [th]) >>
     Cases_on `step_inst fuel C i s` >> simp[keep2_result_rel_def] >> metis_tac[]) >>
  `e.vs_gas_readings = e'.vs_gas_readings` by metis_tac[] >>
  `execution_frame e = execution_frame e'` by fs[execution_frame_def] >>
  `keep2_ghosts func fn' G tn G' tn' /\ keep2_frames_agree C' keep_paired stk PG G tn func i s
     (f'::stk') PG' G' tn' fn' j t` by fs[ae_keep2_pair_def,keep2_pair_def,keep2_frames_agree_def] >>
  `tn' with t_var := FEMPTY = tn with t_var := FEMPTY` by fs[keep2_ghosts_def] >>
  namedCases_on `stk` ["","f ds"] >> fs[keep2_frames_agree_def] >>
  `active_inst f.cf_fn f.cf_inst f.cf_state` by fs[frameRawProjectionTheory.matched_prefix_stack_def] >>
  `wf_function f.cf_fn /\ fn_inst_wf f.cf_fn /\ MEM f.cf_fn C.ctx_functions` by
    fs[o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `f'.cf_fn = assign_elim_function f.cf_fn` by metis_tac[ae_matched_fn] >>
  `f.cf_state.vs_current_bb = f'.cf_state.vs_current_bb` by fs[keep2_state_agrees_def] >>
  mp_tac (Q.INST [`fn` |-> `f.cf_fn`,`fn'` |-> `f'.cf_fn`,`i` |-> `f.cf_inst`,`j` |-> `f'.cf_inst`,
    `s` |-> `f.cf_state`,`t` |-> `f'.cf_state`] ae_active_positions) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `f.cf_inst.inst_outputs = f'.cf_inst.inst_outputs` by fs[subst_operands_map_def] >>
  mp_tac (Q.INST [`fn` |-> `f.cf_fn`,`fn'` |-> `f'.cf_fn`,`s` |-> `f.cf_state`,`t` |-> `f'.cf_state`,
    `e` |-> `e`,`e'` |-> `e'`,`ret` |-> `ret`,`outs` |-> `f'.cf_inst.inst_outputs`,`r'` |-> `t1`] keep2_return_bind) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- fs[execution_frame_def] >> first_assum ACCEPT_TAC) >> strip_tac >>
  `bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state e)) = SOME r` by metis_tac[] >>
  `r.vs_current_bb = f.cf_state.vs_current_bb /\ t1.vs_current_bb = f'.cf_state.vs_current_bb` by
    metis_tac[return_binding_current_bb] >>
  mp_tac (Q.INST [`fn` |-> `f.cf_fn`,`fn'` |-> `f'.cf_fn`,`i` |-> `f.cf_inst`,`j` |-> `f'.cf_inst`,
    `s` |-> `f.cf_state`,`t` |-> `f'.cf_state`,`s1` |-> `r`,`t1` |-> `t1`,`j2` |-> `j2`] ae_after_kept) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  rename1 `lookup_block r.vs_current_bb f.cf_fn.fn_blocks = SOME rb` >>
  qabbrev_tac `rs = r with vs_inst_idx := SUC f.cf_state.vs_inst_idx` >>
  qabbrev_tac `rt = t1 with vs_inst_idx := SUC f'.cf_state.vs_inst_idx` >>
  qabbrev_tac `H = DRESTRICT f.cf_prov (COMPL (set f.cf_inst.inst_outputs))` >>
  qabbrev_tac `H' = DRESTRICT f'.cf_prov (COMPL (set f'.cf_inst.inst_outputs))` >>
  qabbrev_tac `un = tn with t_var := DRESTRICT f.cf_tvar (COMPL (set f.cf_inst.inst_outputs))` >>
  qabbrev_tac `un' = tn' with t_var := DRESTRICT f'.cf_tvar (COMPL (set f'.cf_inst.inst_outputs))` >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s) vs C ds f.cf_params H un f.cf_fn i2 rs` by
    (qpat_assum `Abbrev (H = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `Abbrev (un = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `Abbrev (rs = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     irule frame_reachable_while_ret >> metis_tac[]) >>
  `keep2_ghosts f.cf_fn f'.cf_fn H un H' un'` by
    (qpat_assum `Abbrev (H = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `Abbrev (H' = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `Abbrev (un = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `Abbrev (un' = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `f.cf_inst.inst_outputs = f'.cf_inst.inst_outputs` (fn th => PURE_REWRITE_TAC [th]) >>
     irule keep2_return_ghosts >> asm_rewrite_tac[]) >>
  `keep2_state_agrees f.cf_fn f'.cf_fn rs rt` by
    fs[keep2_state_lookup,execution_frame_def,lookup_var_def,Abbr`rs`,Abbr`rt`] >>
  `keep2_frames_agree C' keep_paired ds f.cf_params H un f.cf_fn i2 rs
    stk' f'.cf_params H' un' f'.cf_fn j2 rt` by fs[keep2_frames_agree_def] >>
  mp_tac (Q.INST [`fn` |-> `f.cf_fn`,`fn'` |-> `f'.cf_fn`,`i` |-> `i2`,`j` |-> `j2`,
    `s` |-> `rs`,`t` |-> `rt`,`stk` |-> `ds`,`stk'` |-> `stk'`,
    `PG` |-> `f.cf_params`,`PG'` |-> `f'.cf_params`,`G` |-> `H`,`G'` |-> `H'`,
    `tn` |-> `un`,`tn'` |-> `un'`,`bb` |-> `rb`,`C` |-> `C`,`C'` |-> `C'`,`vs` |-> `vs`,
    `D` |-> `D`,`lo` |-> `lo`,`view` |-> `view`,`rpolicy` |-> `rpolicy`] ae_pullback_suffix) >>
  impl_tac >- (fs[Abbr`rs`,Abbr`rt`] >> metis_tac[]) >>
  simp[Abbr`H'`,Abbr`un'`,Abbr`rt`]
QED

Theorem ae_keep2_pullback_cases:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs ==>
  pullback_cases F (\G tn fn i s. ~decode_stop G tn fn s) vs C'
    (pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C
       (ae_keep2_pair C'))
Proof
  strip_tac >> simp[pullback_cases_def,pullback_return_case_def] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- metis_tac[ae_pullback_entry]
  >- metis_tac[ae_pullback_next]
  >- metis_tac[ae_pullback_block]
  >- metis_tac[ae_pullback_call]
  >> metis_tac[ae_pullback_return]
QED

Theorem late_or_phi_elim_no_new_dalloca:
  ctx_pass_stage rpolicy pass view C C' /\
  MEM pass [CFP_Simple VP_RemoveUnusedVariables;
            CFP_Simple VP_AssignElimination; CFP_CSE 6;
            CFP_Simple VP_PhiElimination] ==>
  (ctx_has_dalloca C' ==> ctx_has_dalloca C)
Proof
  strip_tac >> CCONTR_TAC >> fs[ctx_has_dalloca_def,EXISTS_MEM] >>
  qpat_assum `ctx_pass_stage _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [ctx_pass_stage_def]) >>
  `?f. MEM f C.ctx_functions /\ ?observed s out. fn_pass_step rpolicy pass observed s f out /\ out.fpo_function = fn` by
    (qpat_x_assum `LIST_REL _ _ _` mp_tac >>
     simp[LIST_REL_EL_EQN] >> strip_tac >>
     qpat_assum `MEM fn C'.ctx_functions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     qexists_tac `EL n C.ctx_functions` >> conj_tac >- metis_tac[EL_MEM] >>
     first_x_assum (qspec_then `n` mp_tac) >> simp[] >> metis_tac[]) >>
  `EVERY (\i. i.inst_opcode <> DALLOCA) (fn_insts f)` by (fs[EVERY_MEM] >> metis_tac[]) >>
  fs[fn_pass_step_def] >>
  gvs[execute_configured_fn_pass_def,fn_pass_output_def]
  >~ [`MEM inst (fn_insts (phiTransform$transform_function f))`]
  >- (fs[EVERY_MEM] >>
      drule phiTransformTheory.phi_transform_function_inst_mem >> strip_tac >>
      gvs[phiTransformTheory.transform_inst_def,AllCaseEqs()] >> metis_tac[])
  >- (fs[EVERY_MEM,removeUnusedProofsTheory.remove_unused_function_instance] >>
      metis_tac[o2RemoveUnusedKeepShapeTheory.ru_function_inst_members])
  >- (imp_res_tac scfg_opcode_absence_assign_elim >> fs[EVERY_MEM] >> metis_tac[]) >>
  `!g. EVERY (\i. i.inst_opcode <> DALLOCA) (fn_insts g) ==>
       EVERY (\i. i.inst_opcode <> DALLOCA) (fn_insts (cse_single_pass 6 g))` by
    (gen_tac >> Cases_on `avail_analyze g` >> simp[cseDefsTheory.cse_single_pass_def] >>
     rw[EVERY_MEM,fn_insts_def,fn_insts_blocks_flat,MEM_FLAT,MEM_MAP,
        passTransformTheory.function_map_transform_def,cseDefsTheory.cse_block_transform_def,LET_THM] >>
     gvs[MEM_MAP] >>
     qmatch_abbrev_tac `(cse_inst cutoff ids dfg snapshot src_inst).inst_opcode <> DALLOCA` >>
     mp_tac (Q.INST [`cutoff` |-> `cutoff`,`ids` |-> `ids`,`dfg` |-> `dfg`,
                      `snapshot` |-> `snapshot`,`inst` |-> `src_inst`]
                    cseTransformPropsTheory.cse_inst_replay_cases) >>
     strip_tac >> gvs[passSharedDefsTheory.mk_assign_inst_def,passSharedDefsTheory.mk_nop_inst_def,Abbr`src_inst`] >>
     metis_tac[]) >>
  `EVERY (\i. i.inst_opcode <> DALLOCA) (fn_insts (cse_function 6 f))` by
    (Cases_on `cse_iterate 6 f` >> simp[cseDefsTheory.cse_function_def] >>
     qpat_x_assum `cse_iterate _ _ = _` mp_tac >>
     simp[cseDefsTheory.cse_iterate_def] >>
     qid_spec_tac `x` >> ho_match_mp_tac (GEN_ALL OWHILE_INV_IND) >> simp[]) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem late_no_new_dalloca:
  ctx_pass_stage rpolicy pass view C C' /\
  MEM pass [CFP_Simple VP_RemoveUnusedVariables;
            CFP_Simple VP_AssignElimination; CFP_CSE 6] ==>
  (ctx_has_dalloca C' ==> ctx_has_dalloca C)
Proof
  metis_tac[late_or_phi_elim_no_new_dalloca,MEM]
QED

Theorem ae_dload_count_list[local]:
  !xs. LENGTH (FILTER (\i. i.inst_opcode = DLOAD)
    (FLAT (MAP (assign_elim_inst pv m) xs))) =
    LENGTH (FILTER (\i. i.inst_opcode = DLOAD) xs)
Proof
  Induct >> simp[assign_elim_inst_def] >> gen_tac >>
  IF_CASES_TAC
  >- (drule assign_elim_forwardable_shape >> simp[]) >>
  IF_CASES_TAC >> simp[subst_operands_map_def] >> rw[]
QED

Theorem ae_dload_count_fn[local]:
  LENGTH (FILTER (\i. i.inst_opcode = DLOAD)
    (fn_insts (assign_elim_function fn))) =
  LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts fn))
Proof
  simp[assign_elim_function_def, function_map_transform_def, fn_insts_def] >>
  qspec_tac (`assign_elim_copies fn`, `m`) >>
  qspec_tac (`phi_used_vars fn`, `pv`) >>
  qspec_tac (`fn.fn_blocks`, `bbs`) >>
  Induct >> simp[fn_insts_blocks_def, FILTER_APPEND_DISTRIB, ae_dload_count_list]
QED

Theorem ae_dload_count:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' ==>
  ctx_dload_count C' = ctx_dload_count C
Proof
  strip_tac >> drule ae_stage_functions >>
  simp[ctx_dload_count_def, MAP_MAP_o, combinTheory.o_DEF, ae_dload_count_fn]
QED

Theorem ae_kept_revert[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  frame_reachable F vs C stk PG G tn fn i s /\
  ae_keep2_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  in_revert_forward fn s ==> in_revert_forward fn' t
Proof
  strip_tac >> drule_all ae_keep2_inputs >> strip_tac >> strip_tac >>
  `s.vs_current_bb = t.vs_current_bb /\ keep_paired i j` by
    fs[ae_keep2_pair_def,keep2_pair_def,keep2_state_agrees_def] >>
  drule_all ae_active_positions >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  `EVERY wf_function C.ctx_functions` by fs[o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `fn_reachable fn bb.bb_label` by metis_tac[ae_frame_block_reachable] >>
  `bb'.bb_instructions = FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) bb.bb_instructions)` by
    (`MEM bb' (assign_elim_function fn).fn_blocks /\ bb'.bb_label = bb.bb_label` by
       metis_tac[lookup_block_MEM,lookup_block_label] >>
     fs[pin_block_mem] >> gvs[] >> metis_tac[venomExecProofsTheory.same_label_same_block]) >>
  `bb'.bb_instructions = MAP (subst_operands_map (assign_elim_copies fn)) (FILTER (\i. ~ae_deleted fn i) bb.bb_instructions)` by
    metis_tac[ae_block_filter] >>
  `t.vs_inst_idx = LENGTH (FILTER (\i. ~ae_deleted fn i) (TAKE s.vs_inst_idx bb.bb_instructions))` by
    (mp_tac (Q.INST [`n` |-> `t.vs_inst_idx`,`fn` |-> `fn`,`k` |-> `s.vs_inst_idx`,
      `bb` |-> `bb`,`bb'` |-> `bb'`] ae_stop_position) >>
     impl_tac >- (fs[keep_paired_def] >> metis_tac[]) >> simp[]) >>
  `revert_forward_at bb s.vs_inst_idx` by fs[in_revert_forward_def] >>
  simp[in_revert_forward_def] >> metis_tac[ae_revert_forward_at]
QED

Theorem ae_keep2_boundary_run_ok:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs ==>
  boundary_run_ok F lo vs C (ae_keep2_pair C')
Proof
  strip_tac >> simp[boundary_run_ok_def] >> rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  drule_all ae_keep2_inputs >> strip_tac >>
  conj_tac >- (disj1_tac >> simp[ptr_state_ok_def] >>
    `source_memory_read_ranges j t = source_memory_read_ranges i s /\
     source_memory_write_ranges j t = source_memory_write_ranges i s` by
      (mp_tac (Q.INST [`f` |-> `subst_op_map (assign_elim_copies fn)`] keep2_ranges_map) >>
       simp[subst_operands_map_def,subst_op_map_def]) >>
    `in_revert_forward fn s ==> in_revert_forward fn' t` by metis_tac[ae_kept_revert] >>
    `access_ok lo G fn i s /\ taint_ok fn tn i s` by fs[ptr_state_ok_def] >>
    conj_tac
    >- (mp_tac (Q.INST [`f` |-> `subst_op_map (assign_elim_copies fn)`] keep2_access_map) >>
        impl_tac >- (simp[subst_operands_map_def,subst_op_map_def] >> metis_tac[]) >> simp[]) >>
    `tn'.t_mem = tn.t_mem` by
      (qpat_assum `keep2_ghosts _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [keep2_ghosts_def]) >>
       qpat_assum `tn' with t_var := FEMPTY = tn with t_var := FEMPTY`
         (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `\tn. tn.t_mem`)) >>
    mp_tac (Q.INST [`f` |-> `subst_op_map (assign_elim_copies fn)`] keep2_taint_map) >>
    impl_tac >- (fs[subst_operands_map_def,keep2_ghosts_def] >> metis_tac[]) >> simp[]) >>
  metis_tac[keep2_alloc_bound_ok]
QED

Theorem ae_keep2_ptr_run_carry:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs ==> ptr_run_ok F lo C' vs
Proof
  strip_tac >> fs[o2_src_pre_def] >>
  `ptr_run_ok F lo C vs` by metis_tac[ptr_discipline_of_run_ok] >>
  `lo <= vs.vs_alloca_next` by fs[ptr_run_ok_def] >>
  `ctx_has_dalloca C' ==> ctx_has_dalloca C`
    by metis_tac[late_no_new_dalloca, MEM] >>
  (* driver_ptr_run_carry and pulls_back_from_cases at vs' := vs *)
  metis_tac[driver_ptr_run_carry, pulls_back_from_cases,
            ae_keep2_pullback_cases, ae_keep2_boundary_run_ok, o2_src_pre_def]
QED

Theorem ae_unstopped_partner[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\ frame_reachable F vs C' stk' PG' G' tn' fn' j t /\
  ~MEM j.inst_opcode [MLOAD; ILOAD; SHA3] /\ ~pure_decode_opcode j.inst_opcode /\
  j.inst_opcode <> ASSERT /\ j.inst_opcode <> NOP ==>
  ?stk PG G tn fn i s. frame_reachable F vs C stk PG G tn fn i s /\
    ae_keep2_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' j t
Proof
  strip_tac >> drule_all frame_reachable_while_not_decode_stop >> strip_tac >>
  `pulls_back F vs vs C C' (ae_keep2_pair C')` by
    metis_tac[pulls_back_from_cases,ae_keep2_pullback_cases] >>
  qpat_x_assum `pulls_back F _ _ _ _ _` (mp_tac o REWRITE_RULE [pulls_back_def]) >>
  disch_then (qspecl_then [`stk'`,`PG'`,`G'`,`tn'`,`fn'`,`j`,`t`] mp_tac) >>
  simp[pullback_or_stopped_def,pullback_at_def] >>
  metis_tac[frame_reachable_while_unrestricted]
QED

Theorem ae_keep2_taint_within:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs ==> taint_within F D C' vs
Proof
  strip_tac >>
  mp_tac (Q.INST [`vs'` |-> `vs`] taint_within_observation_transport) >> impl_tac >- (
  `dead_wf D /\ taint_within F D C vs` by fs[o2_src_pre_def,src_inv_of_def] >>
  asm_rewrite_tac[] >> conj_tac
  >- (rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
      `~MEM j.inst_opcode [MLOAD; ILOAD; SHA3] /\ ~pure_decode_opcode j.inst_opcode /\
       j.inst_opcode <> ASSERT /\ j.inst_opcode <> NOP` by
        (spose_not_then assume_tac >>
         mp_tac (Q.INST [`inst` |-> `j`,`ctx` |-> `C'`,`s` |-> `t`] decode_window_no_taint_observations) >>
         impl_tac >- metis_tac[] >> metis_tac[prim_recTheory.LESS_REFL]) >>
      drule_all ae_unstopped_partner >>
      disch_then (qx_choose_then `stk0` (qx_choose_then `PG0` (qx_choose_then `G0`
        (qx_choose_then `tn` (qx_choose_then `fn0` (qx_choose_then `i` (qx_choose_then `s` strip_assume_tac))))))) >>
      drule_all ae_keep2_inputs >> strip_tac >>
      `j.inst_opcode = i.inst_opcode` by simp[subst_operands_map_def] >>
      `keep2_result_rel fn0 fn (step_inst fuel C i s) (step_inst fuel C' j t)` by metis_tac[ae_keep2_step] >>
      `?s'. step_inst fuel C i s = OK s' /\ keep2_state_agrees fn0 fn s' t'` by
        (Cases_on `step_inst fuel C i s` >> gvs[keep2_result_rel_def]) >>
      qexistsl_tac [`stk0`,`PG0`,`G0`,`tn`,`fn0`,`i`,`s`,`s'`,`fuel`] >>
      `s.vs_requests = t.vs_requests /\ s'.vs_requests = t'.vs_requests /\
       s.vs_accounts = t.vs_accounts /\ s.vs_transient = t.vs_transient /\ s.vs_call_ctx = t.vs_call_ctx` by
        fs[keep2_state_agrees_def,execution_frame_def,venom_state_component_equality] >>
      `tt.t_stor = tn.t_stor /\ tt.t_trans = tn.t_trans` by
        (qpat_assum `keep2_ghosts _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [keep2_ghosts_def]) >>
         qpat_assum `tt with t_var := FEMPTY = tn with t_var := FEMPTY`
           (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.AP_TERM `\tn. (tn.t_stor,tn.t_trans)`)) >>
      simp[storage_agree_except_def,word_agree_except_def] >> metis_tac[]) >>
  map_every qx_gen_tac [`h'`,`tt`,`Rt`] >> strip_tac >>
  qpat_x_assum `final_taint F _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [final_taint_def]) >>
  `~MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ ~pure_decode_opcode inst.inst_opcode /\
   inst.inst_opcode <> ASSERT /\ inst.inst_opcode <> NOP` by
    (spose_not_then assume_tac >>
     mp_tac (Q.INST [`inst` |-> `inst`,`ctx` |-> `C'`,`s` |-> `s`] decode_window_no_taint_observations) >>
     impl_tac >- metis_tac[] >> metis_tac[]) >>
  drule_all ae_unstopped_partner >>
  disch_then (qx_choose_then `stk0` (qx_choose_then `PG0` (qx_choose_then `G0`
    (qx_choose_then `tn` (qx_choose_then `fn0` (qx_choose_then `i` (qx_choose_then `s_src` strip_assume_tac))))))) >>
  drule_all ae_keep2_inputs >> strip_tac >>
  `inst.inst_opcode = i.inst_opcode` by simp[subst_operands_map_def] >>
  `keep2_result_rel fn0 fn (step_inst fuel C i s_src) (step_inst fuel C' inst s)` by metis_tac[ae_keep2_step] >>
  `?h. step_inst fuel C i s_src = Halt h /\
     execution_frame (h with vs_gas_readings := []) = execution_frame (h' with vs_gas_readings := [])` by
    (Cases_on `step_inst fuel C i s_src` >> gvs[keep2_result_rel_def]) >>
  `step_taint inst s h' T0 with t_var := FEMPTY = step_taint i s_src h tn with t_var := FEMPTY /\
   ret_taint T0 inst s = ret_taint tn i s_src` by metis_tac[ae_keep2_step] >>
  `tt.t_stor = (step_taint i s_src h tn).t_stor /\
   tt.t_trans = (step_taint i s_src h tn).t_trans /\
   tt.t_imm = (step_taint i s_src h tn).t_imm` by
    (qpat_assum `step_taint _ _ _ _ with t_var := FEMPTY = _`
      (mp_tac o Q.AP_TERM `\tn. (tn.t_stor,tn.t_trans,tn.t_imm)`) >> simp[]) >>
  `h.vs_accounts = h'.vs_accounts /\ h.vs_transient = h'.vs_transient /\
   h.vs_call_ctx = h'.vs_call_ctx /\ h.vs_immutables = h'.vs_immutables /\ h.vs_returndata = h'.vs_returndata` by
    (qpat_assum `execution_frame (h with vs_gas_readings := []) = _`
      (ACCEPT_TAC o SIMP_RULE (srw_ss()) [execution_frame_def] o Q.AP_TERM
       `\s. (s.vs_accounts,s.vs_transient,s.vs_call_ctx,s.vs_immutables,s.vs_returndata)`)) >>
  qexistsl_tac [`h`,`step_taint i s_src h tn`,`ret_taint tn i s_src`] >>
  conj_tac >- (simp[final_taint_def] >> qexistsl_tac [`stk0`,`PG0`,`G0`,`tn`,`fn0`,`i`,`s_src`,`fuel`] >> simp[] >> metis_tac[]) >>
  simp[storage_agree_except_def,word_agree_except_def,imms_agree_except_def]) >> simp[]
QED

Theorem ae_mem_exempt_kept:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  frame_reachable F vs C stk PG G tn fn i s /\
  ae_keep2_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  (in_revert_forward fn s ==> in_revert_forward fn' t) /\
  (decode_read_at fn i s ==> decode_read_at fn' j t)
Proof
  strip_tac >> conj_tac >- metis_tac[ae_kept_revert] >> strip_tac >>
  drule_all ae_keep2_inputs >> strip_tac >>
  `s.vs_current_bb = t.vs_current_bb /\ keep_paired i j` by
    fs[ae_keep2_pair_def,keep2_pair_def,keep2_state_agrees_def] >>
  drule_all ae_active_positions >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  `EVERY (\fn. wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn) C.ctx_functions /\
   EVERY wf_function C.ctx_functions` by fs[o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  drule_all ae_copy_ghost_reachable >> strip_tac >>
  `fn_reachable fn bb.bb_label` by metis_tac[ae_frame_block_reachable] >>
  `lookup_function fn.fn_name C'.ctx_functions = SOME fn'` by
    fs[ae_keep2_pair_def,keep2_pair_def,keep2_frames_agree_def] >>
  `lookup_block bb.bb_label fn'.fn_blocks = SOME bb'` by metis_tac[] >>
  `t.vs_inst_idx = LENGTH (FILTER (\i. ~ae_deleted fn i) (TAKE s.vs_inst_idx bb.bb_instructions))` by
    (mp_tac (Q.INST [`n` |-> `t.vs_inst_idx`,`fn` |-> `fn`,`k` |-> `s.vs_inst_idx`,
      `bb` |-> `bb`,`bb'` |-> `bb'`] ae_stop_position) >>
     impl_tac >- (fs[keep_paired_def] >> metis_tac[]) >> simp[]) >>
  `MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\ decode_abort_prefix_at bb s` by fs[decode_read_at_def] >>
  qpat_x_assum `decode_abort_prefix_at bb s` mp_tac >>
  PURE_REWRITE_TAC [decode_abort_prefix_at_def] >> asm_rewrite_tac[] >>
  disch_then (qx_choose_then `m` (qx_choose_then `source_post` (qx_choose_then `out` (map_every ASSUME_TAC o CONJUNCTS)))) >>
  mp_tac (Q.INST [`k` |-> `s.vs_inst_idx`] ae_window_anchored) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `k'` (qx_choose_then `m'` (map_every ASSUME_TAC o CONJUNCTS))) >>
  `k' = t.vs_inst_idx` by metis_tac[] >>
  qabbrev_tac `xs = TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` >>
  `i::xs = TAKE (SUC (m - s.vs_inst_idx)) (DROP s.vs_inst_idx bb.bb_instructions)` by
    (`DROP s.vs_inst_idx bb.bb_instructions = i::DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
       metis_tac[rich_listTheory.DROP_CONS_EL] >> simp[Abbr`xs`]) >>
  `?b pre post. MEM b fn.fn_blocks /\ fn_reachable fn b.bb_label /\ b.bb_instructions = pre ++ (i::xs) ++ post` by
    (mp_tac (Q.INST [`n` |-> `SUC (m-s.vs_inst_idx)`,`k` |-> `s.vs_inst_idx`] ae_window_slice) >> impl_tac >- simp[] >> metis_tac[]) >>
  `?matched. (!v. MEM v (fn_ir_vars fn') ==> matched v = SOME (Var v)) /\
    (!v r. FLOOKUP (assign_elim_copies fn) v = SOME r /\ def_available_at fn bb (SOME i) v ==> matched v = SOME r) /\
    (!v op. matched v = SOME op ==> lookup_var v s = eval_operand op t)` by
    (qpat_x_assum `fn' = assign_elim_function fn` SUBST_ALL_TAC >>
     mp_tac (Q.INST [`G` |-> `G`, `G'` |-> `G'`, `tn` |-> `tn`, `tn'` |-> `tn'`, `s` |-> `s`, `t` |-> `t`, `fn` |-> `fn`, `bb` |-> `bb`, `inst` |-> `i`, `s0` |-> `s0`, `C` |-> `C`] ae_stop_match) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qx_choose_then `matched` strip_assume_tac) >>
     qexists_tac `matched` >> asm_rewrite_tac[] >> metis_tac[]) >>
  `!v. MEM v (fn_ir_vars (assign_elim_function fn)) ==> lookup_var v t = lookup_var v s` by
     (qpat_assum `keep2_state_agrees fn fn' s t` (strip_assume_tac o REWRITE_RULE [keep2_state_lookup]) >> metis_tac[]) >>
  `!v r. FLOOKUP (assign_elim_copies fn) v = SOME r /\ def_available_at fn bb (SOME (EL s.vs_inst_idx bb.bb_instructions)) v ==>
       lookup_var v s = eval_operand r t` by metis_tac[] >>
  mp_tac (Q.INST [`p` |-> `s.vs_inst_idx`,`u` |-> `s`,`v` |-> `t`,`xs` |-> `i::xs`,
    `len` |-> `SUC (m-s.vs_inst_idx)`] ae_stop_window_inputs) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `t.vs_labels = s.vs_labels` by metis_tac[execution_frame_fields] >>
  mp_tac (Q.INST [`u` |-> `source_post`,`out` |-> `out`] ae_window_read_stutter) >>
  impl_tac >- (rpt conj_tac
    >- first_assum ACCEPT_TAC
    >- first_assum ACCEPT_TAC
    >- first_assum ACCEPT_TAC
    >- first_assum ACCEPT_TAC
    >- (qexistsl_tac [`b`,`pre`,`post`] >> asm_rewrite_tac[])
    >- first_assum ACCEPT_TAC
    >- first_assum ACCEPT_TAC
    >- first_assum ACCEPT_TAC
    >- first_assum ACCEPT_TAC
    >- first_assum ACCEPT_TAC
    >- first_assum ACCEPT_TAC
    >- first_assum ACCEPT_TAC >> first_assum ACCEPT_TAC) >>
  disch_then (CHOOSE_THEN (map_every ASSUME_TAC o CONJUNCTS)) >>
  PURE_REWRITE_TAC [decode_read_at_def] >> conj_tac
  >- (simp[subst_operands_map_def] >> first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
  qexists_tac `bb'` >> conj_tac >- metis_tac[] >>
  conj_tac >- (PURE_REWRITE_TAC [get_instruction_def] >> asm_rewrite_tac[] >> metis_tac[]) >>
  PURE_REWRITE_TAC [decode_abort_prefix_at_def] >>
  `MEM (EL t.vs_inst_idx bb'.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]` by
    (qpat_assum `EL t.vs_inst_idx bb'.bb_instructions = j` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `j = subst_operands_map _ i` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[subst_operands_map_def] >> first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
  qpat_assum `t.vs_inst_idx < LENGTH bb'.bb_instructions` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `MEM (EL t.vs_inst_idx bb'.bb_instructions).inst_opcode _` (fn th => PURE_REWRITE_TAC [th]) >>
  PURE_REWRITE_TAC [AND_CLAUSES,COND_CLAUSES] >>
  qpat_assum `EL t.vs_inst_idx bb'.bb_instructions = j` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `j = subst_operands_map _ i` (fn th => PURE_REWRITE_TAC [th]) >>
  qexistsl_tac [`m'`,`v`,`out`] >>
  rpt conj_tac
  >- (qpat_assum `k' = t.vs_inst_idx` (fn th => PURE_REWRITE_TAC [GSYM th]) >> first_assum ACCEPT_TAC)
  >- first_assum ACCEPT_TAC
  >- (simp[subst_operands_map_def] >> first_assum ACCEPT_TAC) >>
  `TAKE (m'-t.vs_inst_idx) (DROP (SUC t.vs_inst_idx) bb'.bb_instructions) =
    MAP (subst_operands_map (assign_elim_copies fn)) (FILTER (\i. ~ae_deleted fn i) xs)` by metis_tac[] >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  first_assum ACCEPT_TAC

QED

Theorem dload_headroom_transport:
  t.vs_alloca_next <= s.vs_alloca_next /\ t.vs_initial_fmp = s.vs_initial_fmp /\
  ctx_dload_count C' <= ctx_dload_count C /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) /\ dload_headroom_ok C (fn:ir_function) (i:instruction) s ==>
  dload_headroom_ok C' (fn':ir_function) (j:instruction) t
Proof
  simp[dload_headroom_ok_def,ctx_has_dalloca_def] >>
  rpt strip_tac >> res_tac >> res_tac >> decide_tac
QED

Theorem keep2_mem_list_rel:
  inst_wf i /\ i.inst_opcode <> DRET /\ j.inst_opcode = i.inst_opcode /\
  LIST_REL (\op newop. eval_operand newop t = eval_operand op s /\
                      (!w. op = Lit w ==> newop = op))
    i.inst_operands j.inst_operands /\
  execution_frame (s with vs_gas_readings := []) = execution_frame (t with vs_gas_readings := []) /\
  (mem_check_exempt fn i s ==> mem_check_exempt fn' j t) ==>
  (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' j t) /\
  (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' j t)
Proof
  strip_tac >>
  `t.vs_alloca_next = s.vs_alloca_next /\ t.vs_fmp = s.vs_fmp /\
   t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_code = s.vs_code /\
   t.vs_data_section = s.vs_data_section` by
    fs[execution_frame_def, venom_state_component_equality] >>
  drule_all_then strip_assume_tac keep2_ranges_list_rel >>
  conj_tac
  >- (simp[raw_mem_ok_def, inst_mem_ok_in_fn_def, inst_mem_below_frontiers_def,
           GSYM in_revert_forward_def, GSYM mem_check_exempt_def] >>
      disch_then (map_every ASSUME_TAC o CONJUNCTS) >> conj_tac >- metis_tac[] >>
      qpat_x_assum `dalloca_no_wrap i s` mp_tac >>
      rw[dalloca_no_wrap_def] >> gvs[LIST_REL_CONS2] >> metis_tac[]) >>
  rw[dload_offset_ok_def] >> gvs[LIST_REL_CONS2] >> metis_tac[]
QED

Theorem keep2_mem_map:
  inst_wf i /\ i.inst_opcode <> DRET /\ (!w. f (Lit w) = Lit w) /\
  j = i with inst_operands := MAP f i.inst_operands /\
  execution_frame (s with vs_gas_readings := []) = execution_frame (t with vs_gas_readings := []) /\
  (!op. MEM op i.inst_operands ==> eval_operand (f op) t = eval_operand op s) /\
  (in_revert_forward fn s ==> in_revert_forward fn' t) /\
  (decode_read_at fn i s ==> decode_read_at fn' j t) ==>
  (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' j t) /\
  (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' j t)
Proof
  strip_tac >> gvs[] >> irule keep2_mem_list_rel >>
  fs[LIST_REL_EL_EQN, EL_MAP, EL_MEM, mem_check_exempt_def] >> metis_tac[]
QED

Theorem ae_keep2_mem_carry:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  frame_reachable F vs C stk PG G tn fn i s /\
  ae_keep2_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' j t) /\
  (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' j t) /\
  (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' j t)
Proof
  strip_tac >>
  drule_all ae_keep2_inputs >> strip_tac >>
  drule_all ae_mem_exempt_kept >> strip_tac >>
  `execution_frame (s with vs_gas_readings := []) = execution_frame (t with vs_gas_readings := [])` by
    fs[keep2_state_agrees_def] >>
  `(raw_mem_ok C fn i s ==> raw_mem_ok C' fn' j t) /\
   (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' j t)` by
    (mp_tac (Q.INST [`f` |-> `subst_op_map (assign_elim_copies fn)`] keep2_mem_map) >>
     impl_tac >- (rpt conj_tac
       >- first_assum ACCEPT_TAC
       >- first_assum ACCEPT_TAC
       >- simp[subst_op_map_def]
       >- simp[subst_operands_map_def]
       >- first_assum ACCEPT_TAC
       >- metis_tac[]
       >- first_assum ACCEPT_TAC >>
       first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  asm_rewrite_tac[] >>
  strip_tac >> irule dload_headroom_transport >>
  drule ae_dload_count >> strip_tac >>
  `ctx_has_dalloca C' ==> ctx_has_dalloca C` by metis_tac[late_no_new_dalloca,listTheory.MEM] >>
  qexistsl_tac [`C`,`fn`,`i`,`s`] >>
  qpat_assum `execution_frame s = execution_frame t` (strip_assume_tac o MATCH_MP execution_frame_fields) >>
  simp[]

QED

(* decode_prefix_mem_carry over the three frame-pointer facts its proof reads. *)
Theorem decode_prefix_mem_frontier:
  active_inst fn' j t /\ in_decode_abort_prefix fn' t /\
  (!b. MEM b fn'.fn_blocks /\ b.bb_label = t.vs_current_bb ==>
       lookup_block t.vs_current_bb fn'.fn_blocks = SOME b) /\
  t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp /\
  t.vs_alloca_next <= s.vs_alloca_next /\
  ctx_dload_count C' <= ctx_dload_count C /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) ==>
  (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' j t) /\
  dload_offset_ok C' fn' j t /\
  (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' j t)
Proof
  strip_tac >>
  `?bb. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
        get_instruction bb t.vs_inst_idx = SOME j /\ decode_abort_prefix_at bb t` by
    (fs[active_inst_def,in_decode_abort_prefix_def] >>
     qpat_x_assum `!b. MEM b _ /\ _ ==> _` (qspec_then `bb` mp_tac) >> simp[get_instruction_def] >> strip_tac >> gvs[]) >>
  drule_all decode_abort_window >>
  disch_then (assume_tac o CONJUNCT1) >>
  `j.inst_opcode <> DALLOCA /\ j.inst_opcode <> DLOAD /\ j.inst_opcode <> DLOADBYTES` by
    (qpat_x_assum `MEM j.inst_opcode _ \/ _` mp_tac >>
     Cases_on `j.inst_opcode` >> simp[pure_decode_opcode_def,operand_only_opcode_def]) >>
  `inst_mem_ok_in_fn fn' j t` by
    (Cases_on `MEM j.inst_opcode [MLOAD; ILOAD; SHA3]`
     >- (simp[inst_mem_ok_in_fn_def,decode_read_at_def] >> metis_tac[]) >>
     `source_memory_read_ranges j t = [] /\ source_memory_write_ranges j t = []` by
       (qpat_x_assum `MEM j.inst_opcode _ \/ _` mp_tac >>
        Cases_on `j.inst_opcode` >> fs[pure_decode_opcode_def,operand_only_opcode_def,
           source_memory_read_ranges_def,source_memory_write_ranges_def]) >>
     simp[inst_mem_ok_in_fn_def,inst_mem_below_frontiers_def]) >>
  conj_tac
  >- (fs[raw_mem_ok_def,dalloca_no_wrap_def] >> decide_tac) >>
  simp[dload_offset_ok_def] >>
  strip_tac >> irule dload_headroom_transport >>
  qexistsl_tac [`C`,`fn`,`i`,`s`] >> fs[]

QED

Theorem decode_prefix_mem_carry:
  active_inst fn' j t /\ in_decode_abort_prefix fn' t /\
  (!b. MEM b fn'.fn_blocks /\ b.bb_label = t.vs_current_bb ==>
       lookup_block t.vs_current_bb fn'.fn_blocks = SOME b) /\
  alloc_bound_ok s t /\
  ctx_dload_count C' <= ctx_dload_count C /\
  (ctx_has_dalloca C' ==> ctx_has_dalloca C) ==>
  (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' j t) /\
  dload_offset_ok C' fn' j t /\
  (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' j t)
Proof
  strip_tac >>
  qpat_x_assum `alloc_bound_ok s t` (strip_assume_tac o REWRITE_RULE [alloc_bound_ok_def]) >>
  metis_tac[decode_prefix_mem_frontier]
QED

Theorem pullback_mem_coverage:
  EVERY wf_function C.ctx_functions /\ pulls_back F vs vs' C C' B /\
  (!stk PG G tn fn i s stk' PG' G' tn' fn' j t.
    B stk PG G tn fn i s stk' PG' G' tn' fn' j t ==> alloc_bound_ok s t) /\
  raw_reachable vs' C' fn' j t ==>
  ?fn i s. raw_reachable vs C fn i s /\ pullback_mem_pair vs C B fn i s fn' j t
Proof
  strip_tac >>
  drule ptr_raw_reachable_frame >> strip_tac >>
  `active_inst fn' j t` by metis_tac[contextRawReachableTheory.raw_reachable_active] >>
  drule frame_reachable_decode_stop_fields >> strip_tac
  >- (qpat_assum `pulls_back F _ _ _ _ _` (mp_tac o REWRITE_RULE [pulls_back_def]) >>
      disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn'`,`j`,`t`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      PURE_REWRITE_TAC [pullback_or_stopped_def,pullback_at_def] >> strip_tac
      >- (simp[pullback_mem_pair_def] >> metis_tac[frame_reachable_while_unrestricted,frameRawProjectionTheory.frame_reachable_raw]) >>
      simp[pullback_mem_pair_def] >> fs[decode_stop_def] >>
      metis_tac[frame_reachable_while_unrestricted,frameRawProjectionTheory.frame_reachable_raw]) >>
  `in_decode_abort_prefix fn' t` by metis_tac[pure_decode_take_prefix,decode_pure_suffix_abort_prefix] >>
  `?fn i s. raw_reachable vs C fn i s /\ alloc_bound_ok s s0` by
    (qpat_assum `pulls_back F _ _ _ _ _` (mp_tac o REWRITE_RULE [pulls_back_def]) >>
     disch_then (qspecl_then [`stk`,`PG`,`G0`,`tn0`,`fn'`,`i0`,`s0`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     simp[pullback_or_stopped_def,pullback_at_def] >> strip_tac >>
     metis_tac[frame_reachable_while_unrestricted,frameRawProjectionTheory.frame_reachable_raw]) >>
  qexistsl_tac [`fn`,`i`,`s`] >> simp[pullback_mem_pair_def] >>
  disj2_tac >>
  qpat_x_assum `alloc_bound_ok s s0` mp_tac >>
  PURE_REWRITE_TAC [alloc_bound_ok_def,allocas_from_def,allocas_below_fmp_def] >>
  qpat_assum `t.vs_allocas = s0.vs_allocas` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `t.vs_alloca_next = s0.vs_alloca_next` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `t.vs_initial_fmp = s0.vs_initial_fmp` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `t.vs_fmp = s0.vs_fmp` (fn th => PURE_REWRITE_TAC [th]) >>
  simp[]
QED

(* pullback_mem_coverage for a pull-back that never stops: every reached
   target state has a paired guarded one with the same frame pointers, and
   is that state or lies on the decode prefix after it. *)
Theorem pullback_plain_coverage:
  pulls_back_plain F vs vs' C C' B /\ raw_reachable vs' C' fn' j t ==>
  ?stk PG G tn fn i s stk' PG' G' tn' j0 t0.
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn i s /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
      vs' C' stk' PG' G' tn' fn' j0 t0 /\
    B stk PG G tn fn i s stk' PG' G' tn' fn' j0 t0 /\
    t.vs_fmp = t0.vs_fmp /\ t.vs_initial_fmp = t0.vs_initial_fmp /\
    t.vs_alloca_next = t0.vs_alloca_next /\
    (j0 = j /\ t0 = t /\ ~decode_stop G' tn' fn' t \/
     active_inst fn' j t /\ in_decode_abort_prefix fn' t /\
     !b. MEM b fn'.fn_blocks /\ b.bb_label = t.vs_current_bb ==>
         lookup_block t.vs_current_bb fn'.fn_blocks = SOME b)
Proof
  strip_tac >>
  drule ptr_raw_reachable_frame >> strip_tac >>
  `active_inst fn' j t` by metis_tac[contextRawReachableTheory.raw_reachable_active] >>
  drule frame_reachable_decode_stop_fields >> strip_tac
  >- (qpat_assum `pulls_back_plain F _ _ _ _ _` (mp_tac o REWRITE_RULE [pulls_back_plain_def]) >>
      disch_then (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn'`,`j`,`t`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      PURE_REWRITE_TAC [pullback_at_def] >>
      disch_then (qx_choosel_then [`sstk`,`sPG`,`sG`,`stn`,`fn`,`i`,`s`] strip_assume_tac) >>
      qexistsl_tac [`sstk`,`sPG`,`sG`,`stn`,`fn`,`i`,`s`,`stk`,`PG`,`G`,`tn`,`j`,`t`] >>
      simp[] >> metis_tac[decode_stop_def]) >>
  `in_decode_abort_prefix fn' t` by metis_tac[pure_decode_take_prefix,decode_pure_suffix_abort_prefix] >>
  qpat_assum `pulls_back_plain F _ _ _ _ _` (mp_tac o REWRITE_RULE [pulls_back_plain_def]) >>
  disch_then (qspecl_then [`stk`,`PG`,`G0`,`tn0`,`fn'`,`i0`,`s0`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  PURE_REWRITE_TAC [pullback_at_def] >>
  disch_then (qx_choosel_then [`sstk`,`sPG`,`sG`,`stn`,`fn`,`i`,`s`] strip_assume_tac) >>
  qexistsl_tac [`sstk`,`sPG`,`sG`,`stn`,`fn`,`i`,`s`,`stk`,`PG`,`G0`,`tn0`,`i0`,`s0`] >>
  simp[]
QED

Theorem ae_keep2_mem_inv:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs ==>
  mem_inv raw_mem_ok C' vs /\ mem_inv dload_offset_ok C' vs /\
  mem_inv dload_headroom_ok C' vs
Proof
  strip_tac >>
  `mem_inv raw_mem_ok C vs /\ mem_inv dload_offset_ok C vs /\ mem_inv dload_headroom_ok C vs /\
   EVERY wf_function C.ctx_functions` by
    fs[o2_src_pre_def,src_inv_of_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `?name fn lbl. C'.ctx_entry = SOME name /\
    lookup_function name C'.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl` by
    (qpat_assum `mem_inv raw_mem_ok C vs` (strip_assume_tac o REWRITE_RULE [mem_inv_raw_reachable]) >>
     drule ae_stage_functions >> strip_tac >>
     qexistsl_tac [`name`,`assign_elim_function fn`,`lbl`] >>
     conj_tac >- fs[ctx_pass_stage_def] >>
     conj_tac >- (simp[lookup_function_map,assign_elim_function_def,function_map_transform_def]) >>
     simp[pin_entry_label]) >>
  `pulls_back F vs vs C C' (ae_keep2_pair C')` by metis_tac[pulls_back_from_cases,ae_keep2_pullback_cases] >>
  `!fn' j t. raw_reachable vs C' fn' j t ==>
     ?fn i s. raw_reachable vs C fn i s /\ pullback_mem_pair vs C (ae_keep2_pair C') fn i s fn' j t` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`B` |-> `ae_keep2_pair C'`,`vs'` |-> `vs`] pullback_mem_coverage) >>
     impl_tac >- (asm_rewrite_tac[] >>
       simp[ae_keep2_pair_def,keep2_pair_def,keep2_frames_agree_def] >>
       rpt strip_tac >> metis_tac[keep2_alloc_bound_ok]) >> disch_then ACCEPT_TAC) >>
  `ctx_dload_count C' <= ctx_dload_count C /\ (ctx_has_dalloca C' ==> ctx_has_dalloca C)` by
    metis_tac[ae_dload_count,LESS_EQ_REFL,late_no_new_dalloca,MEM] >>
  `!fn i s fn' j t. pullback_mem_pair vs C (ae_keep2_pair C') fn i s fn' j t ==>
    (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' j t) /\
    (dload_offset_ok C fn i s ==> dload_offset_ok C' fn' j t) /\
    (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' j t)` by
    (rpt gen_tac >> simp[pullback_mem_pair_def] >> strip_tac
     >- metis_tac[ae_keep2_mem_carry] >>
     metis_tac[decode_prefix_mem_carry]) >>
  rpt conj_tac
  >- (irule (Q.INST [`M` |-> `raw_mem_ok`,`R` |-> `pullback_mem_pair vs C (ae_keep2_pair C')`,
        `ctx` |-> `C`,`vs` |-> `vs`] mem_inv_transport) >> simp[] >> metis_tac[])
  >- (irule (Q.INST [`M` |-> `dload_offset_ok`,`R` |-> `pullback_mem_pair vs C (ae_keep2_pair C')`,
        `ctx` |-> `C`,`vs` |-> `vs`] mem_inv_transport) >> simp[] >> metis_tac[]) >>
  irule (Q.INST [`M` |-> `dload_headroom_ok`,`R` |-> `pullback_mem_pair vs C (ae_keep2_pair C')`,
        `ctx` |-> `C`,`vs` |-> `vs`] mem_inv_transport) >> simp[] >> metis_tac[]

QED

Theorem ae_run_stage:
  o1_stage_contract_gas_at_shape ShapeO2 rpolicy D NONE
    (CFP_Simple VP_AssignElimination) view no_pre
    (\C vs. o2_src_pre D lo C vs)
    (\C' vs. ptr_run_ok F lo C' vs /\ taint_within F D C' vs /\
             mem_inv raw_mem_ok C' vs /\ mem_inv dload_offset_ok C' vs /\
             mem_inv dload_headroom_ok C' vs)
Proof
  simp[o1_stage_contract_gas_at_shape_def,fmp_variant_def] >>
  rpt gen_tac >> strip_tac >> qexists_tac `vs` >>
  simp[gas_variant_refl] >> strip_tac >>
  `ptr_run_ok F lo C' vs /\ taint_within F D C' vs /\
    mem_inv raw_mem_ok C' vs /\ mem_inv dload_offset_ok C' vs /\ mem_inv dload_headroom_ok C' vs` by
    metis_tac[ae_keep2_ptr_run_carry,ae_keep2_taint_within,ae_keep2_mem_inv] >>
  asm_rewrite_tac[] >>
  `LIST_REL (fn_bisim_fuel I) C.ctx_functions C'.ctx_functions` by
    (drule ae_stage_functions >> strip_tac >>
     simp[LIST_REL_MAP2,LIST_REL_EL_EQN] >> rpt strip_tac >> simp[EL_MAP] >>
     irule assign_elim_pin_fn_bisim_fuel >>
     fs[o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >> metis_tac[EL_MEM]) >>
  `C'.ctx_entry = C.ctx_entry` by fs[ctx_pass_stage_def] >>
  `!fuel v t. run_context fuel C vs <> IntRet v t` by
    (rpt gen_tac >> irule venomRetPropsTheory.run_context_not_int_ret >> rpt strip_tac >>
     `MEM fn C.ctx_functions /\ fn.fn_name = name` by
       metis_tac[lookup_function_MEM,lookup_function_selected_name] >>
     `o1_fn_shape_at ShapeO2 C fn` by fs[o1_ctx_shape_at_def,EVERY_MEM] >>
     fs[o1_fn_shape_at_def,entry_fn_no_return_def,EVERY_MEM]) >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by fs[o1_run_state_ok_def,o1_initial_state_ok_def] >>
  simp[pass_fuel_def] >> conj_tac
  >- (simp[ctx_sim_fuel_def] >> rpt strip_tac >>
      mp_tac (Q.INST [`fm` |-> `I`] o1PassLiftTheory.fn_bisim_fuel_run_context) >>
      simp[lift_fuel_I]) >>
  rpt strip_tac >>
  `frame_result_rel (run_context fuel C vs) (run_context fuel C' vs)` by
    (mp_tac (Q.INST [`fm` |-> `I`] o1PassLiftTheory.fn_bisim_fuel_run_context_frame) >>
     simp[lift_fuel_I,passSimulationDefsTheory.terminates_def]) >>
  metis_tac[o1PassLiftTheory.frame_result_rel_revert_payload]

QED
