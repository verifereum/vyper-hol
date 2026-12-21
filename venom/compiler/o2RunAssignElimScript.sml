Theory o2RunAssignElim
Ancestors
  o2AssignElimStop lowerDloadSafetyAmbient o2AssignElimGhost o2AssignElimCopyRun ptrSafeRun o2AssignElimWindow o2AssignElimAnchor o2RunKeepBoundary o2PtrRunDriver o2PtrRow taintAgreeReadWindow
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

Definition o2_src_pre_def:
  o2_src_pre D lo C vs <=>
    EVERY (\fn. ssa_form fn /\ fn_defs_reach_uses fn) C.ctx_functions /\
    dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
    src_inv_of F o2_ptr_ok D C vs /\
    fixed_region_reserved lo C /\ ptr_discipline_of F o2_ptr_ok lo C vs
End

Definition ae_keep2_pair_def:
  ae_keep2_pair C' stk PG G tn fn i s stk' PG' G' tn' fn' j t <=>
    keep2_pair C' keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
    s.vs_gas_readings = t.vs_gas_readings
End

Definition keep2_result_rel_def:
  keep2_result_rel fn fn' (OK s1) (OK t1) = keep2_state_agrees fn fn' s1 t1 /\
  keep2_result_rel fn fn' (Halt s1) (Halt t1) =
    (execution_frame (s1 with vs_gas_readings := []) =
     execution_frame (t1 with vs_gas_readings := [])) /\
  keep2_result_rel fn fn' (Abort a1 s1) (Abort a2 t1) =
    (a1 = a2 /\
     execution_frame (s1 with vs_gas_readings := []) =
     execution_frame (t1 with vs_gas_readings := [])) /\
  keep2_result_rel fn fn' (IntRet v1 s1) (IntRet v2 t1) =
    (v1 = v2 /\
     execution_frame (s1 with vs_gas_readings := []) =
     execution_frame (t1 with vs_gas_readings := [])) /\
  keep2_result_rel fn fn' (Error e1) (Error e2) = T /\
  keep2_result_rel fn fn' _ _ = F
End

Definition pullback_mem_pair_def:
  pullback_mem_pair vs C B fn i s fn' j t <=>
    (?stk PG G tn stk' PG' G' tn'.
       frame_reachable F vs C stk PG G tn fn i s /\
       B stk PG G tn fn i s stk' PG' G' tn' fn' j t) \/
    (active_inst fn' j t /\ in_decode_abort_prefix fn' t /\
     (!b. MEM b fn'.fn_blocks /\ b.bb_label = t.vs_current_bb ==>
          lookup_block t.vs_current_bb fn'.fn_blocks = SOME b) /\
     alloc_bound_ok s t)
End

Theorem pulls_back_from_cases:
  pullback_cases F (\G tn fn i s. ~decode_stop G tn fn s) vs' C'
    (pullback_or_stopped F (\G tn fn i s. ~decode_stop G tn fn s) vs C B) ==>
  pulls_back F vs vs' C C' B
Proof
  simp[pulls_back_def] >> metis_tac[frame_pullback_rel]
QED

Theorem ae_stage_functions:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' ==>
  C'.ctx_functions = MAP assign_elim_function C.ctx_functions
Proof
  simp[ctx_pass_stage_def] >> strip_tac >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >>
  rpt (pop_assum kall_tac) >>
  qspec_tac (`C'.ctx_functions`, `ys`) >>
  qspec_tac (`C.ctx_functions`, `xs`) >>
  Induct >> Cases >> simp[] >>
  rpt strip_tac >> gvs[fn_pass_step_def,
    execute_configured_fn_pass_def, fn_pass_output_def]
QED

Theorem ae_copy_agree:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  frame_reachable F vs C stk PG G tn fn inst s /\
  inst.inst_opcode <> PHI /\ MEM op inst.inst_operands ==>
  eval_operand (subst_op_map (assign_elim_copies fn) op) s = eval_operand op s /\
  op_prov G (subst_op_map (assign_elim_copies fn) op) = op_prov G op /\
  op_taint tn (subst_op_map (assign_elim_copies fn) op) = op_taint tn op
Proof
  strip_tac >>
  `EVERY (\fn. wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn) C.ctx_functions /\
   EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o2_src_pre_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM,
       o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all ae_copy_ghost_reachable >> strip_tac >>
  `wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn` by fs[EVERY_MEM] >>
  drule_all ae_frame_reach_value >> strip_tac >>
  `eval_operand (subst_op_map (assign_elim_copies fn) op) s = eval_operand op s` by
    metis_tac[assign_elim_frame_subst_operand] >> simp[] >>
  drule o1PassLiftTheory.frame_reach_active >> simp[active_inst_def] >> strip_tac >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `fn_reachable fn bb.bb_label` by metis_tac[ae_frame_block_reachable] >>
  `!v. op = Var v ==> def_available_at fn bb (SOME inst) v` by
    (rpt strip_tac >> irule def_on_all_paths_available >> simp[] >>
     qpat_x_assum `fn_defs_reach_uses fn` mp_tac >> simp[fn_defs_reach_uses_def] >>
     disch_then (qspecl_then [`bb`,`inst`] mp_tac) >> simp[] >> metis_tac[EL_MEM]) >>
  mp_tac (Q.INST [`i` |-> `inst`,`s` |-> `s`,`G` |-> `G`, `tv` |-> `tn.t_var`,
    `fn` |-> `fn`,`bb` |-> `bb`] ae_copy_ghost_resolve) >>
  disch_then (qspecl_then [`SUC (LENGTH (fn_insts fn))`,`op`] mp_tac) >> simp[] >>
  simp[GSYM pin_subst_resolve] >> Cases_on `op` >> simp[op_taint_def] >>
  BasicProvers.every_case_tac >> simp[op_taint_def]
QED

Theorem ae_copy_agree_later:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  frame_reachable F vs C stk PG G tn fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  FLOOKUP (assign_elim_copies fn) x = SOME r ==>
  (!k n. s.vs_inst_idx <= k /\ k < n /\ n < LENGTH bb.bb_instructions /\
     (?v. r = Var v /\ MEM v (EL k bb.bb_instructions).inst_outputs) /\
     MEM (Var x) (EL n bb.bb_instructions).inst_operands ==>
     ?m. k < m /\ m < n /\ MEM x (EL m bb.bb_instructions).inst_outputs) /\
  (!n w. s.vs_inst_idx <= n /\ n < LENGTH bb.bb_instructions /\
     MEM (Var x) (EL n bb.bb_instructions).inst_operands /\
     (!m. s.vs_inst_idx <= m /\ m < n ==>
          ~MEM x (EL m bb.bb_instructions).inst_outputs) /\
     lookup_var x s = SOME w ==>
     eval_operand r s = SOME w)
Proof
  strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
   EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by
    fs[o2_src_pre_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM,
       o1_run_state_ok_def, o1_initial_state_ok_def] >>
  drule_all ae_frame_reach_value >> strip_tac >>
  drule_all ae_frame_block_reachable >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM, venomExecProofsTheory.lookup_block_label] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst` by
    (drule o1PassLiftTheory.frame_reach_active >> simp[active_inst_def] >> strip_tac >>
     `bb' = bb` by metis_tac[venomExecProofsTheory.same_label_same_block] >> gvs[]) >>
  conj_tac >> rpt strip_tac >>
  `def_available_at fn bb (SOME (EL n bb.bb_instructions)) x` by
    (irule ae_copy_use_available >> simp[] >> metis_tac[])
  >- (irule ae_copy_root_order >> metis_tac[]) >>
  `def_available_at fn bb (SOME (EL s.vs_inst_idx bb.bb_instructions)) x` by
    (irule ae_available_earlier >> metis_tac[]) >>
  metis_tac[ae_available_copy_value]
QED

Theorem ae_window_anchored:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  MEM fn C.ctx_functions /\ lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  read_window_anchored bb.bb_instructions k m /\
  lookup_block bb.bb_label fn'.fn_blocks = SOME bb' ==>
  ?k' m'. read_window_anchored bb'.bb_instructions k' m' /\
    EL k' bb'.bb_instructions =
      subst_operands_map (assign_elim_copies fn) (EL k bb.bb_instructions) /\
    TAKE (m' - k') (DROP (SUC k') bb'.bb_instructions) =
      MAP (subst_operands_map (assign_elim_copies fn))
        (FILTER (\i. ~ae_deleted fn i)
           (TAKE (m - k) (DROP (SUC k) bb.bb_instructions))) /\
    LENGTH (FILTER (\i. ~ae_deleted fn i) (TAKE k bb.bb_instructions)) = k'
Proof
  strip_tac >> drule ae_stage_functions >> strip_tac >>
  `wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\ ctx_wf C` by
    fs[o2_src_pre_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
  `!f. (assign_elim_function f).fn_name = f.fn_name` by
    simp[assign_elim_function_def, function_map_transform_def] >>
  `fn' = assign_elim_function fn` by
    (qpat_x_assum `lookup_function fn.fn_name C'.ctx_functions = SOME fn'` mp_tac >>
     simp[lookup_function_map]) >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `bb'.bb_instructions = FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn))
                                  bb.bb_instructions)` by
    (qpat_x_assum `lookup_block bb.bb_label fn'.fn_blocks = SOME bb'` mp_tac >>
     simp[assign_elim_function_def, function_map_transform_def, lookup_block_map] >>
     disch_then (SUBST1_TAC o SYM) >> simp[]) >>
  qexistsl_tac [`LENGTH (FILTER (\i. ~ae_deleted fn i) (TAKE k bb.bb_instructions))`,
                `LENGTH (FILTER (\i. ~ae_deleted fn i) (TAKE m bb.bb_instructions))`] >>
  conj_tac
  >- (irule ae_block_anchored >> simp[] >> qexistsl_tac [`bb`,`fn`,`k`,`m`] >> simp[]) >>
  mp_tac (Q.INST [`xs` |-> `bb.bb_instructions`, `ys` |-> `bb'.bb_instructions`,
   `fn` |-> `fn`, `k` |-> `k`, `m` |-> `m`,
   `k'` |-> `LENGTH (FILTER (\i. ~ae_deleted fn i) (TAKE k bb.bb_instructions))`,
   `m'` |-> `LENGTH (FILTER (\i. ~ae_deleted fn i) (TAKE m bb.bb_instructions))`]
   ae_block_window_slice) >> simp[]
QED

Theorem ae_pure_head_no_read[local]:
  pure_decode_run (j::xs) t ==> ~MEM j.inst_opcode [MLOAD; ILOAD; SHA3]
Proof
  Cases_on `j.inst_opcode` >>
  simp[Once pure_decode_run_def,decode_fault_at_def,pure_decode_opcode_def,operand_only_opcode_def]
QED

Theorem ae_stop_transfer:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs ==>
  stop_transfer_prefix (\G tn fn i s. ~decode_stop G tn fn s) vs C
    keep_paired ae_deleted (keep2_frames_agree C' keep_paired)
Proof
  strip_tac >> simp[stop_transfer_prefix_def] >>
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `frame_reachable F vs C stk PG G tn fn i s` by
    metis_tac[frame_reachable_while_unrestricted] >>
  `EVERY (\fn. wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn) C.ctx_functions /\
   EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\ ctx_wf C` by
    fs[o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM,
       o1_run_state_ok_def,o1_initial_state_ok_def] >>
  drule_all ae_copy_ghost_reachable >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ fn_defs_reach_uses fn` by
    fs[o2_src_pre_def,o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  drule_all ae_frame_reach_value >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `fn_reachable fn bb.bb_label` by metis_tac[ae_frame_block_reachable] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = i` by
    (drule o1PassLiftTheory.frame_reach_active >> simp[active_inst_def] >> strip_tac >>
     `bb' = bb` by metis_tac[venomExecProofsTheory.same_label_same_block] >> gvs[]) >>
  `lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
   keep2_state_agrees fn fn' s t /\ keep2_ghosts fn fn' G tn G' tn'` by
    fs[keep2_frames_agree_def] >>
  drule ae_stage_functions >> strip_tac >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  `!f. (assign_elim_function f).fn_name = f.fn_name` by
    simp[assign_elim_function_def,function_map_transform_def] >>
  `fn' = assign_elim_function fn` by
    (qpat_x_assum `lookup_function fn.fn_name C'.ctx_functions = SOME fn'` mp_tac >>
     simp[lookup_function_map]) >>
  `ALL_DISTINCT (fn_labels fn') /\ ALL_DISTINCT (fn_labels fn)` by
    fs[assignElimPreserveTheory.pin_labels,wf_function_def] >>
  `?bb'. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    t.vs_inst_idx < LENGTH bb'.bb_instructions /\ EL t.vs_inst_idx bb'.bb_instructions = j` by
    (irule ld_active_lookup >> fs[fn_labels_def]) >>
  `t.vs_current_bb = bb.bb_label` by fs[keep2_state_agrees_def] >>
  `j.inst_id = (EL k bb.bb_instructions).inst_id` by fs[keep_paired_def] >>
  `~ae_deleted fn (EL k bb.bb_instructions) /\
    t.vs_inst_idx = LENGTH (FILTER (\i. ~ae_deleted fn i) (TAKE k bb.bb_instructions)) /\
    j = subst_operands_map (assign_elim_copies fn) (EL k bb.bb_instructions) /\
    DROP t.vs_inst_idx bb'.bb_instructions =
      MAP (subst_operands_map (assign_elim_copies fn)) (FILTER (\i. ~ae_deleted fn i) (DROP k bb.bb_instructions))` by
    (mp_tac (Q.INST [`n` |-> `t.vs_inst_idx`, `fn` |-> `fn`,
       `k` |-> `k`, `bb` |-> `bb`, `bb'` |-> `bb'`] ae_stop_position) >>
     impl_tac >- metis_tac[] >> metis_tac[]) >>
  `?matched.
    FINITE {v | IS_SOME (matched v)} /\
    (!v. MEM v (fn_ir_vars fn') ==> matched v = SOME (Var v)) /\
    (!v r. FLOOKUP (assign_elim_copies fn) v = SOME r /\ def_available_at fn bb (SOME i) v ==>
      matched v = SOME r) /\
    (!v op. matched v = SOME op ==>
      lookup_var v s = eval_operand op t /\
      op_prov G (Var v) = op_prov G' op /\ op_taint tn (Var v) = op_taint tn' op /\
      (!w. op = Var w /\ retpc_var fn' w ==> retpc_var fn v))` by
    (qpat_x_assum `fn' = assign_elim_function fn` SUBST_ALL_TAC >>
     irule ae_stop_match >> metis_tac[]) >>
  `s.vs_labels = t.vs_labels /\ s.vs_call_ctx = t.vs_call_ctx /\
   s.vs_returndata = t.vs_returndata /\ s.vs_code = t.vs_code /\
   s.vs_data_section = t.vs_data_section` by
    (qpat_assum `keep2_state_agrees fn fn' s t` (strip_assume_tac o REWRITE_RULE [keep2_state_agrees_def]) >>
     qpat_assum `execution_frame _ = execution_frame _`
       (ACCEPT_TAC o SIMP_RULE (srw_ss()) [execution_frame_def] o Q.AP_TERM
         `\x. (x.vs_labels,x.vs_call_ctx,x.vs_returndata,x.vs_code,x.vs_data_section)`)) >>
  `decode_prefix_reloc_ok G tn fn s` by fs[decode_stop_def] >>
  `decode_prefix_reloc_ok G' tn' fn' t` suffices_by
    (strip_tac >> PURE_REWRITE_TAC [decode_stop_def] >> rpt conj_tac
     >- (simp[in_decode_abort_prefix_def] >>
         mp_tac (Q.INST [`G` |-> `G'`, `tn` |-> `tn'`, `fn` |-> `fn'`,
           `s` |-> `t`, `bb` |-> `bb'`] decode_prefix_reloc_ok_abort_prefix) >>
         impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC)
     >- first_assum ACCEPT_TAC >>
     rpt strip_tac >> irule MEM_lookup_block >> simp[fn_labels_def] >>
     metis_tac[fn_labels_def]) >>
  PURE_REWRITE_TAC [decode_prefix_reloc_ok_def] >>
  qexists_tac `bb'` >> asm_rewrite_tac[] >>
  map_every qx_gen_tac [`move_site`,`target_hyp`] >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  suspend "reloc"
QED

Resume ae_stop_transfer[reloc]:
  mp_tac (Q.INST [`matched` |-> `matched`, `G` |-> `G`, `G'` |-> `G'`,
    `fn` |-> `fn`, `fn'` |-> `fn'`, `tn` |-> `tn`, `tn'` |-> `tn'`,
    `s` |-> `s`, `t` |-> `t`, `u` |-> `target_hyp`,
    `move_site` |-> `move_site`] ae_stop_relocate_source) >>
  impl_tac >- (asm_rewrite_tac[]) >>
  disch_then (qx_choose_then `reloc` (qx_choose_then `vars` (map_every ASSUME_TAC o CONJUNCTS))) >>
  qabbrev_tac `source_hyp = target_hyp with vs_vars := vars` >>
  `!v. MEM v (fn_ir_vars (assign_elim_function fn)) ==>
        lookup_var v target_hyp = lookup_var v source_hyp` by
    (rpt strip_tac >>
     `matched v = SOME (Var v)` by metis_tac[] >>
     `FLOOKUP vars v = lookup_var v target_hyp` by
       (qpat_assum `!v op. matched v = SOME op ==> FLOOKUP vars v = _`
          (qspecl_then [`v`,`Var v`] (fn th => qpat_assum `matched v = SOME (Var v)`
             (ACCEPT_TAC o SIMP_RULE (srw_ss()) [eval_operand_def] o MATCH_MP th)))) >>
     simp[Abbr`source_hyp`,lookup_var_def] >>
     qpat_assum `FLOOKUP vars v = lookup_var v target_hyp`
       (ACCEPT_TAC o SYM o REWRITE_RULE [lookup_var_def])) >>
  `!x r. FLOOKUP (assign_elim_copies fn) x = SOME r /\
       def_available_at fn bb (SOME (EL s.vs_inst_idx bb.bb_instructions)) x ==>
       lookup_var x source_hyp = eval_operand r target_hyp` by
    (rpt strip_tac >> `matched x = SOME r` by metis_tac[] >>
     qpat_assum `!v op. matched v = SOME op ==> FLOOKUP vars v = _`
       (qspecl_then [`x`,`r`] (fn th => qpat_assum `matched x = SOME r`
         (mp_tac o MATCH_MP th))) >> simp[Abbr`source_hyp`,lookup_var_def]) >>
  `source_hyp.vs_labels = target_hyp.vs_labels /\
    source_hyp.vs_inst_idx = target_hyp.vs_inst_idx` by simp[Abbr`source_hyp`] >>
  qpat_x_assum `decode_prefix_reloc_ok G tn fn s`
    (strip_assume_tac o PURE_REWRITE_RULE [decode_prefix_reloc_ok_def]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME source_bb` >>
  `source_bb = bb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `!reloc t'. _` (qspecl_then [`reloc`,`source_hyp`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC
      >- (rpt strip_tac >> simp[Abbr`source_hyp`,lookup_var_def] >> first_x_assum drule >> simp[])
      >- (rpt strip_tac >> simp[Abbr`source_hyp`,lookup_var_def] >> first_x_assum drule >> simp[]) >>
      simp[Abbr`source_hyp`] >> metis_tac[]) >>
  Cases_on `MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]` >>
  asm_rewrite_tac[]
  >- suspend "read" >>
  suspend "pure"
QED

Resume ae_stop_transfer[read]:
  `MEM i.inst_opcode [MLOAD; ILOAD; SHA3]` by metis_tac[] >>
  `~ae_deleted fn i` by
    (strip_tac >> fs[ae_deleted_def] >> drule assign_elim_forwardable_shape >> fs[]) >>
  `k = s.vs_inst_idx` by
    (spose_not_then assume_tac >>
     qpat_assum `!p. s.vs_inst_idx <= p /\ p < k ==> _`
       (qspec_then `s.vs_inst_idx` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then assume_tac >>
     `ae_deleted fn i` by metis_tac[] >> metis_tac[]) >>
  qpat_x_assum `k = s.vs_inst_idx` SUBST_ALL_TAC >>
  `MEM (subst_operands_map (assign_elim_copies fn) i).inst_opcode [MLOAD; ILOAD; SHA3]` by
    (SIMP_TAC (srw_ss()) [subst_operands_map_def] >>
     qpat_assum `MEM i.inst_opcode [MLOAD; ILOAD; SHA3]`
       (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
  asm_rewrite_tac[] >>
  disch_then (qx_choose_then `m` (qx_choose_then `source_post` (qx_choose_then `out`
    (map_every ASSUME_TAC o CONJUNCTS)))) >>
  `lookup_block bb.bb_label fn'.fn_blocks = SOME bb'` by metis_tac[] >>
  mp_tac (Q.INST [`rpolicy` |-> `rpolicy`, `view` |-> `view`, `D` |-> `D`, `lo` |-> `lo`,
    `vs` |-> `vs`, `C` |-> `C`, `C'` |-> `C'`, `fn` |-> `fn`, `fn'` |-> `fn'`,
    `bb` |-> `bb`, `bb'` |-> `bb'`, `k` |-> `s.vs_inst_idx`, `m` |-> `m`]
    ae_window_anchored) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `k'` (qx_choose_then `m'` (map_every ASSUME_TAC o CONJUNCTS))) >>
  `k' = t.vs_inst_idx` by metis_tac[] >>
  qabbrev_tac `xs = TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` >>
  `i::xs = TAKE (SUC (m - s.vs_inst_idx)) (DROP s.vs_inst_idx bb.bb_instructions)` by
    (`DROP s.vs_inst_idx bb.bb_instructions = i::DROP (SUC s.vs_inst_idx) bb.bb_instructions` by
       metis_tac[rich_listTheory.DROP_CONS_EL] >>
     simp[Abbr`xs`]) >>
  `?b pre post. MEM b fn.fn_blocks /\ fn_reachable fn b.bb_label /\
      b.bb_instructions = pre ++ (i::xs) ++ post` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `bb` |-> `bb`, `k` |-> `s.vs_inst_idx`,
       `n` |-> `SUC (m-s.vs_inst_idx)`] ae_window_slice) >>
     impl_tac >- simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `fn`, `bb` |-> `bb`, `p` |-> `s.vs_inst_idx`,
    `u` |-> `source_hyp`, `v` |-> `target_hyp`, `xs` |-> `i::xs`,
    `len` |-> `SUC (m-s.vs_inst_idx)`] ae_stop_window_inputs) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  mp_tac (Q.INST [`fn` |-> `fn`, `i` |-> `i`, `xs` |-> `xs`,
    `s` |-> `source_hyp`, `t` |-> `target_hyp`, `u` |-> `source_post`,
    `out` |-> `out`] ae_window_read_stutter) >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC
      >- (qexistsl_tac [`b`,`pre`,`post`] >> asm_rewrite_tac[])
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC
      >- (qpat_assum `source_hyp.vs_labels = target_hyp.vs_labels` (ACCEPT_TAC o SYM))
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC
      >- first_assum ACCEPT_TAC >>
      asm_rewrite_tac[] >> simp[Abbr`xs`]) >>
  disch_then (qx_choose_then `target_post` (map_every ASSUME_TAC o CONJUNCTS)) >>
  qexistsl_tac [`m'`,`target_post`,`out`] >>
  qpat_assum `LENGTH (FILTER _ (TAKE s.vs_inst_idx bb.bb_instructions)) = k'`
    (fn th => PURE_REWRITE_TAC [th]) >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- (SIMP_TAC (srw_ss()) [subst_operands_map_def] >> first_assum ACCEPT_TAC) >>
  qpat_assum `TAKE (m'-k') (DROP (SUC k') bb'.bb_instructions) = _`
    (fn th => PURE_REWRITE_TAC [th]) >>
  first_assum ACCEPT_TAC
QED

Resume ae_stop_transfer[pure]:
  `~MEM i.inst_opcode [MLOAD; ILOAD; SHA3]` by metis_tac[] >>
  asm_rewrite_tac[] >> strip_tac >>
  qabbrev_tac `xs = DROP s.vs_inst_idx bb.bb_instructions` >>
  `xs = TAKE (LENGTH xs) (DROP s.vs_inst_idx bb.bb_instructions)` by
    simp[Abbr`xs`] >>
  mp_tac (Q.INST [`fn` |-> `fn`, `bb` |-> `bb`, `p` |-> `s.vs_inst_idx`,
    `u` |-> `source_hyp`, `v` |-> `target_hyp`, `xs` |-> `xs`,
    `len` |-> `LENGTH xs`] ae_stop_window_inputs) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `pure_decode_run
      (MAP (subst_operands_map (assign_elim_copies fn)) (FILTER (\i. ~ae_deleted fn i) xs))
      target_hyp` by
    (mp_tac (Q.INST [`fn` |-> `fn`] ae_window_stutter) >>
     impl_tac >- simp[] >>
     disch_then (qspecl_then [`xs`,
       `MAP (subst_operands_map (assign_elim_copies fn)) (FILTER (\i. ~ae_deleted fn i) xs)`,
       `source_hyp`,`target_hyp`] mp_tac) >>
     impl_tac
     >- (rpt conj_tac
         >- (qexistsl_tac [`bb`,`TAKE s.vs_inst_idx bb.bb_instructions`,`[]`] >>
             simp[Abbr`xs`,TAKE_DROP])
         >- REFL_TAC
         >- first_assum ACCEPT_TAC
         >- first_assum ACCEPT_TAC
         >- first_assum ACCEPT_TAC
         >- (qpat_assum `source_hyp.vs_labels = target_hyp.vs_labels` (ACCEPT_TAC o SYM)) >>
         fs[Abbr`xs`]) >>
     disch_then ACCEPT_TAC) >>
  `FILTER (\i. ~ae_deleted fn i) xs =
    FILTER (\i. ~ae_deleted fn i) (DROP k bb.bb_instructions)` by
    (qunabbrev_tac `xs` >> irule ae_filter_drop_deleted >> simp[] >> decide_tac) >>
  `pure_decode_run (DROP t.vs_inst_idx bb'.bb_instructions) target_hyp` by metis_tac[] >>
  `~MEM j.inst_opcode [MLOAD; ILOAD; SHA3]` by
    (`DROP t.vs_inst_idx bb'.bb_instructions =
       j::DROP (SUC t.vs_inst_idx) bb'.bb_instructions` by
       metis_tac[rich_listTheory.DROP_CONS_EL] >>
     `pure_decode_run (j::DROP (SUC t.vs_inst_idx) bb'.bb_instructions) target_hyp` by metis_tac[] >>
     drule ae_pure_head_no_read >> disch_then ACCEPT_TAC) >>
  `~MEM (subst_operands_map (assign_elim_copies fn) (EL k bb.bb_instructions)).inst_opcode
      [MLOAD; ILOAD; SHA3]` by metis_tac[] >>
  `pure_decode_run (MAP (subst_operands_map (assign_elim_copies fn))
      (FILTER (\i. ~ae_deleted fn i) (DROP k bb.bb_instructions))) target_hyp` by metis_tac[] >>
  asm_rewrite_tac[]
QED

Finalise ae_stop_transfer

