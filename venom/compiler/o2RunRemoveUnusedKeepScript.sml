Theory o2RunRemoveUnusedKeep
Ancestors
  o2RunAssignElimCarry o2RunStackEvents o2RunKeepBoundary o2RemoveUnusedDropRelation
  o2PassContract o1PassContract o2PtrRunDriver o2PtrRow
  pointerConfinedDefs pointerConfinedProps lowerDloadPtrClosure o1LowerDloadClosure fmpRestoreCheck fmpRestoreEraseProps
  ptrDiscipline codegenRel contextCodegenRel venomInst venomState venomExecSemantics
  o2RemoveUnusedKeepShape o2RemoveUnusedKeepOrder o2RemoveUnusedKeepDecode o2GasEventsCausal gasEvents gasEventsFuel gasCount removeUnusedGasProofs gasOracleReplay While combin removeUnusedProofs removeUnusedCarries
  venomWf cfgWf list rich_list finite_map pred_set stateFrame arithmetic
  o1ContractSimplifyCfgSrcFrame o2RunAssignElim o2Keep2Step frameReachableGasReplay dretDesugarDefs venomInstProps removeUnusedCorrectnessProofs ptrSafeRun
  makeSsaCurrentPhiBatchRuntime o1ContractSue passSharedDefs singleUseExpansionSupplySim lowerDloadReachability o1PassLift
  venomExecProofs o2FmpFrameInvariant dftRunRel frameRawProjection[qualified,ignore_grammar]
  frameExecutionPrefix[qualified,ignore_grammar]
  o1FrameLockstep stateEquiv runInstsExecBlockProps irSupply venomFnInstsProofs venomWfProps
  unitMemInv lowerDloadDefs algebraicOptSupplyProofs lowerDloadSafetyAmbient
  unitShapeDefs lowerDloadConfiguredOrigins o2Keep2Access execEquivParamBase passSharedProps venomRetProps ctxLookupAgreeHelpers passSimulationDefs unitTransformDefs












Theorem kept_gas_replay:
  i.inst_opcode <> INVOKE ==>
  gas_replay_at (if i.inst_opcode = GAS then 1 else 0) (step_inst fuel C i) s
Proof
  strip_tac >>
  `step_inst fuel C i = step_inst_base i` by simp[FUN_EQ_THM,step_inst_non_invoke] >>
  simp[] >> Cases_on `i.inst_opcode = GAS` >> simp[gas_base_non_gas] >>
  `step_inst_base i = exec_gas i` by simp[FUN_EQ_THM,step_inst_base_def] >>
  simp[gas_exec_gas]
QED

Theorem kept_gas_step:
  i.inst_opcode <> INVOKE /\
  keep2_state_agrees fn fn' s t /\
  (!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
  (i.inst_opcode = GAS ==>
     (case s.vs_gas_readings of [] => 0w | r::_ => r) =
     (case t.vs_gas_readings of [] => 0w | r::_ => r)) ==>
  keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel Ck i t)
Proof
  strip_tac >>
  qabbrev_tac `n = if i.inst_opcode = GAS then 1 else 0` >>
  `gas_prefix n s.vs_gas_readings = gas_prefix n t.vs_gas_readings` by
    (Cases_on `i.inst_opcode = GAS` >> simp[Abbr `n`] >>
     Cases_on `s.vs_gas_readings` >> Cases_on `t.vs_gas_readings` >>
     PURE_REWRITE_TAC [arithmeticTheory.ONE,gas_prefix_suc,gas_prefix_zero] >> fs[]) >>
  `keep2_state_agrees fn fn'
      (s with vs_gas_readings := gas_prefix n s.vs_gas_readings)
      (t with vs_gas_readings := gas_prefix n t.vs_gas_readings)` by
    fs[keep2_state_agrees_def] >>
  qabbrev_tac `rs = step_inst fuel C i (s with vs_gas_readings := gas_prefix n s.vs_gas_readings)` >>
  qabbrev_tac `rt = step_inst fuel Ck i (t with vs_gas_readings := gas_prefix n t.vs_gas_readings)` >>
  `keep2_result_rel fn fn' rs rt` by
    (simp[Abbr `rs`,Abbr `rt`] >>
     irule keep2_idx_result >>
     `step_inst fuel Ck i (t with vs_gas_readings := gas_prefix n t.vs_gas_readings) =
      step_inst fuel C i (t with vs_gas_readings := gas_prefix n t.vs_gas_readings)` by
       simp[step_inst_non_invoke] >>
     simp[] >> irule keep2_step_result >> fs[keep2_state_agrees_def]) >>
  `gas_replay_at n (step_inst fuel C i) s /\
    gas_replay_at n (step_inst fuel Ck i) t` by simp[Abbr `n`,kept_gas_replay] >>
  qpat_x_assum `gas_replay_at n (step_inst fuel C i) s`
    (mp_tac o Q.SPEC `[]:(256 word) list` o REWRITE_RULE [gas_replay_at_def]) >>
  qpat_x_assum `gas_replay_at n (step_inst fuel Ck i) t`
    (mp_tac o Q.SPEC `[]:(256 word) list` o REWRITE_RULE [gas_replay_at_def]) >>
  PURE_REWRITE_TAC [APPEND_NIL] >>
  qpat_assum `Abbrev (rs = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_assum `Abbrev (rt = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  rpt strip_tac >>
  Cases_on `step_inst fuel C i s` >> Cases_on `rs` >> fs[lift_result_def] >>
  Cases_on `rt` >> fs[keep2_result_rel_def] >>
  Cases_on `step_inst fuel Ck i t` >> fs[lift_result_def,keep2_result_rel_def] >>
  gvs[keep2_state_agrees_def]
QED

Theorem ru_deleted_ok_state:
  (is_effect_free_op i.inst_opcode \/ i.inst_opcode = GAS) /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  (!v. MEM v i.inst_outputs ==> ~MEM v (fn_ir_vars fn')) /\
  keep2_state_agrees fn fn' s t /\ step_inst fuel C i s = OK u ==>
  keep2_state_agrees fn fn' u t
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  Cases_on `i.inst_opcode = GAS`
  >- (fs[step_inst_non_invoke,step_inst_base_def] >>
      namedCases_on `i.inst_outputs` ["","out outs"] >> gvs[exec_gas_def] >>
      Cases_on `outs` >> fs[] >>
      Cases_on `s.vs_gas_readings` >> gvs[exec_gas_def,keep2_state_lookup,
        execution_frame_def,lookup_var_def,update_var_def,FLOOKUP_UPDATE] >>
      metis_tac[]) >>
  `state_equiv (set i.inst_outputs) s u` by metis_tac[nop_removable_state_equiv] >>
  fs[state_equiv_def,execution_equiv_def,keep2_state_lookup,execution_frame_def] >>
  rpt strip_tac >> metis_tac[]
QED

Theorem ru_kept_inputs:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ frame_reachable F vs C stk PG G tn fn i s /\
  keep2_pair Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  j = i /\ i.inst_opcode <> DRET /\
  PG = PG' /\ keep2_state_agrees fn fn' s t /\ keep2_ghosts fn fn' G tn G' tn' /\
  (!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn)) /\
  (!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
  (!v. MEM v i.inst_outputs ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
  (!op. MEM op i.inst_operands ==>
       eval_operand op t = eval_operand op s /\ op_prov G' op = op_prov G op /\
       op_taint tn' op = op_taint tn op)
Proof
  strip_tac >> drule frame_reachable_functions_member >> strip_tac >>
  `active_inst fn i s` by metis_tac[scfg_frame_reachable_active] >>
  `MEM i (fn_insts fn)` by (fs[active_inst_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  `wf_function fn /\ no_dret fn /\ ctx_wf C` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `i.inst_opcode <> DRET` by fs[no_dret_def,EVERY_MEM] >>
  fs[keep2_pair_def,keep_paired_def,keep2_frames_agree_def] >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  `fn' = remove_unused_function_with remove_unused_keep_alloca_op fn` by
    (qpat_assum `lookup_function fn.fn_name Ck.ctx_functions = SOME fn'` mp_tac >>
     qpat_assum `Ck = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[lookup_function_ru_context]) >>
  `MEM j (fn_insts fn')` by (fs[active_inst_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  `MEM j (fn_insts fn)` by metis_tac[ru_function_inst_members] >>
  `j = i` by metis_tac[ao_fn_inst_id_injective,wf_function_def] >>
  qpat_x_assum `j = i` SUBST_ALL_TAC >>
  `!v. MEM v (fn_ir_vars fn') ==> MEM v (fn_ir_vars fn)` by
    (simp[fn_ir_vars_member] >> metis_tac[ru_function_inst_members,MEM_fn_insts,fn_insts_mem_block]) >>
  `(!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')) /\
    (!v. MEM v i.inst_outputs ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn'))` by
    metis_tac[ae_kept_vars] >>
  simp[] >> rpt strip_tac >>
  `s.vs_labels = t.vs_labels` by (fs[keep2_state_agrees_def] >> imp_res_tac execution_frame_fields >> fs[]) >>
  Cases_on `op` >> fs[eval_operand_def,op_prov_def,op_taint_def,var_taint_def,
    keep2_state_lookup,keep2_ghosts_def] >> metis_tac[]
QED

Theorem ru_step_state:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\
  frame_reachable F vs C stk PG G tn fn i s /\
  keep2_pair Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  (i.inst_opcode = GAS ==>
   (case s.vs_gas_readings of [] => 0w | r::_ => r) =
   (case t.vs_gas_readings of [] => 0w | r::_ => r)) ==>
  j = i /\
  (j.inst_opcode <> INVOKE ==>
   !fuel.
     keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel Ck j t) /\
     (!s1 t1. step_inst fuel C i s = OK s1 /\ step_inst fuel Ck j t = OK t1 ==>
        keep2_ghosts fn fn' (step_prov PG G i s1) (step_taint i s s1 tn)
          (step_prov PG' G' j t1) (step_taint j t t1 tn')) /\
     (!h h'. step_inst fuel C i s = Halt h /\ step_inst fuel Ck j t = Halt h' ==>
        step_taint j t h' tn' with t_var := FEMPTY =
          step_taint i s h tn with t_var := FEMPTY /\
        ret_taint tn' j t = ret_taint tn i s)) /\
  (!nm ops. decode_invoke i = SOME (nm,ops) ==>
     eval_operands ops t = eval_operands ops s /\
     MAP (op_prov G') ops = MAP (op_prov G) ops)
Proof
  strip_tac >>
  drule_all ru_kept_inputs >> strip_tac >>
  qpat_x_assum `j = i` SUBST_ALL_TAC >>
  simp_tac std_ss [] >> conj_tac
  >- (strip_tac >> gen_tac >>
      `keep2_result_rel fn fn' (step_inst fuel C i s)
                               (step_inst fuel Ck i t)` by
        (irule kept_gas_step >> simp[]) >>
      conj_tac >- FIRST_ASSUM ACCEPT_TAC >> conj_tac
      >- (rpt strip_tac >>
          `keep2_state_agrees fn fn' s1 t1` by fs[keep2_result_rel_def] >>
          mp_tac (Q.INST [`fn` |-> `fn`,`fn'` |-> `fn'`,`i` |-> `i`,`j` |-> `i`,
            `f` |-> `I:operand -> operand`,`PG` |-> `PG`,
            `s` |-> `s with vs_gas_readings := []`,`t` |-> `t with vs_gas_readings := []`,
            `s1` |-> `s1 with vs_gas_readings := []`,`t1` |-> `t1 with vs_gas_readings := []`,
            `G` |-> `G`,`G'` |-> `G'`,`tn` |-> `tn`,`tn'` |-> `tn'`]
            keep2_step_ghosts) >>
          impl_tac >- (fs[keep2_state_lookup,lookup_var_def] >> metis_tac[]) >>
          simp[]) >>
      rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
      `execution_frame (h with vs_gas_readings := []) =
        execution_frame (h' with vs_gas_readings := [])` by fs[keep2_result_rel_def] >>
      `tn' with t_var := FEMPTY = tn with t_var := FEMPTY` by fs[keep2_ghosts_def] >>
      mp_tac (Q.INST [`i` |-> `i`,`j` |-> `i`,`f` |-> `I:operand -> operand`,
        `s` |-> `s with vs_gas_readings := []`,`t` |-> `t with vs_gas_readings := []`,
        `s1` |-> `h with vs_gas_readings := []`,`t1` |-> `h' with vs_gas_readings := []`,
        `tn` |-> `tn`,`tn'` |-> `tn'`] keep2_taint_step) >>
      impl_tac >- fs[keep2_state_lookup,execution_frame_def] >>
      simp[ret_taint_def] >>
      BasicProvers.EVERY_CASE_TAC >> fs[]) >>
  rpt gen_tac >> strip_tac >>
  `i.inst_operands = Label nm::ops` by
    (qpat_x_assum `decode_invoke i = SOME (nm,ops)` mp_tac >>
     Cases_on `i.inst_operands` >> simp[decode_invoke_def] >>
     Cases_on `h` >> simp[]) >>
  conj_tac
  >- (mp_tac (Q.INST [`f` |-> `I:operand -> operand`,`s` |-> `s`,`t` |-> `t`] ae_eval_operands_map) >>
      simp[] >> metis_tac[]) >>
  irule MAP_CONG >> fs[] >> metis_tac[]
QED

Theorem ru_keep_step:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  frame_reachable F vs C stk PG G tn fn i s /\
  keep2_pair Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t /\
  (i.inst_opcode = GAS ==>
   (case s.vs_gas_readings of [] => 0w | r::_ => r) =
   (case t.vs_gas_readings of [] => 0w | r::_ => r)) ==>
  j = i /\
  (j.inst_opcode <> INVOKE ==>
   !fuel.
     keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel Ck j t) /\
     (!s1 t1. step_inst fuel C i s = OK s1 /\ step_inst fuel Ck j t = OK t1 ==>
        keep2_ghosts fn fn' (step_prov PG G i s1) (step_taint i s s1 tn)
          (step_prov PG' G' j t1) (step_taint j t t1 tn')) /\
     (!h h'. step_inst fuel C i s = Halt h /\ step_inst fuel Ck j t = Halt h' ==>
        step_taint j t h' tn' with t_var := FEMPTY =
          step_taint i s h tn with t_var := FEMPTY /\
        ret_taint tn' j t = ret_taint tn i s)) /\
  (!nm ops. decode_invoke i = SOME (nm,ops) ==>
     eval_operands ops t = eval_operands ops s /\
     MAP (op_prov G') ops = MAP (op_prov G) ops)
Proof
  metis_tac[ru_step_state,o2_src_pre_def]
QED


Theorem frame_defined_at_entry_label[local]:
  !ctx fn s0 inst s. frame_reach ctx fn s0 inst s ==>
    active_inst fn inst s /\
    (wf_function fn /\ fn_inst_wf fn /\ fn_entry_label fn = SOME s0.vs_current_bb ==>
     sue_frame_defined fn s)
Proof
  ho_match_mp_tac frame_reach_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (conj_tac >- simp[] >> strip_tac >>
      irule sue_frame_defined_enter >> simp[] >> qexists_tac `s0` >>
      simp[fn_reachable_def,strict_dom_vars_defined_entry]) 
  >- (conj_tac >- simp[] >> strip_tac >> irule sue_frame_defined_next >> metis_tac[]) >>
  conj_tac >- simp[] >> strip_tac >> irule sue_frame_defined_block >> metis_tac[]
QED

Theorem ru_frame_defined:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\f. wf_ssa f) C.ctx_functions /\
  frame_reachable F vs C stk PG G tn fn i s ==>
  sue_frame_defined fn s
Proof
  strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    EVERY (\f. ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks)) C.ctx_functions` by
    (fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,wf_function_def,fn_labels_def,EVERY_MEM] >> metis_tac[]) >>
  drule_all ld_frame_reachable_prefix_distinct >> strip_tac >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by
    (qpat_x_assum `ld_stack_origin vs C stk fn s0` mp_tac >>
     simp[Once ld_stack_origin_cases] >> rpt strip_tac >>
     gvs[setup_callee_def,AllCaseEqs(),fn_entry_label_def,entry_block_def]) >>
  drule frame_defined_at_entry_label >> strip_tac >>
  metis_tac[]
QED


Theorem ru_frame_var_defined:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\f. wf_ssa f) C.ctx_functions /\
  frame_reachable F vs C stk PG G tn fn i s /\ MEM (Var v) i.inst_operands ==>
  v IN FDOM s.vs_vars
Proof
  strip_tac >>
  `sue_frame_defined fn s` by metis_tac[ru_frame_defined] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `active_inst fn i s` by metis_tac[scfg_frame_reachable_active] >>
  `i.inst_opcode <> PHI` by metis_tac[frame_reachable_no_phi] >>
  fs[active_inst_def,sue_frame_defined_def] >>
  irule sue_boundary_operand_defined >> metis_tac[]
QED

Theorem ru_deleted_total:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\f. wf_ssa f) C.ctx_functions /\
  ctx_labels_bound C s.vs_labels /\
  frame_reachable F vs C stk PG G tn fn i s /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  keep_deleted Ck fn i ==>
  ?u. !fuel. step_inst fuel C i s = OK u
Proof
  strip_tac >> drule frame_reachable_functions_member >> strip_tac >>
  `active_inst fn i s` by metis_tac[scfg_frame_reachable_active] >>
  `MEM i (fn_insts fn)` by (fs[active_inst_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  `wf_function fn /\ fn_inst_wf fn /\ ctx_wf C` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `inst_wf i` by (fs[fn_inst_wf_def] >> metis_tac[fn_insts_mem_block]) >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  `~MEM i (fn_insts (remove_unused_function_with remove_unused_keep_alloca_op fn))` by
    fs[keep_deleted_def,lookup_function_ru_context] >>
  mp_tac (Q.INST [`fn'` |-> `remove_unused_function_with remove_unused_keep_alloca_op fn`,
    `fn` |-> `fn`,`i` |-> `i`,`preserve` |-> `remove_unused_keep_alloca_op`] ru_deleted_opcode) >>
  impl_tac >- simp[remove_unused_keep_alloca_op_def,removeUnusedDefsTheory.remove_unused_must_preserve_op_def] >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `i.inst_opcode <> PHI` by metis_tac[frame_reachable_no_phi] >>
  Cases_on `i.inst_opcode = GAS`
  >- (fs[inst_wf_def] >> simp[step_inst_non_invoke,step_inst_base_def,exec_gas_def] >>
      Cases_on `s.vs_gas_readings` >> Cases_on `i.inst_outputs` >> fs[LENGTH_EQ_NUM]) >>
  `is_effect_free_op i.inst_opcode` by metis_tac[] >>
  `~is_pseudo i.inst_opcode /\ i.inst_opcode <> CODECOPY` by
    (Cases_on `i.inst_opcode` >> fs[is_pseudo_def,is_effect_free_op_def] >>
     fs[keep_deleted_def,lookup_function_ru_context] >>
     metis_tac[ru_function_inst_members,is_removable_def,is_volatile_def]) >>
  `!op. MEM op i.inst_operands ==> eval_operand op s <> NONE` by
    (rpt strip_tac >> Cases_on `op` >> fs[eval_operand_def,lookup_var_def,FLOOKUP_DEF] >>
     metis_tac[ru_frame_var_defined,ctx_labels_bound_def]) >>
  simp[step_inst_non_invoke] >>
  irule effect_free_step_inst_base_ok >> simp[]
QED

Theorem ru_deleted_state_fields:
  (is_effect_free_op i.inst_opcode \/ i.inst_opcode = GAS) /\
  i.inst_opcode <> INVOKE /\ step_inst fuel C i s = OK u ==>
  u = s with <| vs_vars := u.vs_vars; vs_gas_readings := u.vs_gas_readings |>
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  Cases_on `i.inst_opcode = GAS`
  >- (fs[step_inst_non_invoke,step_inst_base_def,exec_gas_def] >>
      BasicProvers.every_case_tac >> gvs[update_var_def,venom_state_component_equality]) >>
  `state_equiv (set i.inst_outputs) s u` by metis_tac[nop_removable_state_equiv] >>
  fs[state_equiv_def,execution_equiv_def,execution_frame_def,venom_state_component_equality]
QED

Theorem ru_deleted_ghosts:
  (is_effect_free_op i.inst_opcode \/ i.inst_opcode = GAS) /\
  u = s with <|vs_vars := u.vs_vars; vs_gas_readings := u.vs_gas_readings|> /\
  keep2_ghosts fn fn' G tn G' tn' /\
  (!v. MEM v i.inst_outputs ==> ~MEM v (fn_ir_vars fn')) ==>
  keep2_ghosts fn fn' (step_prov PG G i u) (step_taint i s u tn) G' tn'
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `u.vs_allocas = s.vs_allocas /\ u.vs_fmp = s.vs_fmp` by
    (qpat_assum `u = _` (fn th => ONCE_REWRITE_TAC [th]) >> simp[]) >>
  `new_site_bytes s u = {}` by
    (simp[new_site_bytes_def,EXTENSION,FLOOKUP_DEF] >> metis_tac[]) >>
  `source_memory_write_ranges i s = [] /\
    ~MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2;MSTORE;MCOPY;ISTORE;SSTORE;TSTORE]` by
    (qpat_assum `is_effect_free_op i.inst_opcode \/ i.inst_opcode = GAS` mp_tac >>
     PURE_REWRITE_TAC [source_memory_write_ranges_def] >>
     Cases_on `i.inst_opcode` >> simp[NoAsms,is_effect_free_op_def]) >>
  `written_taint tn i s = {}` by
    (fs[] >> simp[written_taint_def] >> BasicProvers.EVERY_CASE_TAC >> fs[]) >>
  `(step_taint i s u tn) with t_var := FEMPTY = tn with t_var := FEMPTY` by
    (fs[] >> simp[step_taint_def,mem_taint_def,step_writes_def,
          store_taint_def,imm_taint_def,adopt_reset_def,range_bytes_def,taint_component_equality]) >>
  fs[keep2_ghosts_def,step_prov_def,step_taint_def,FLOOKUP_set_prov,FLOOKUP_set_var_taint] >>
  rpt strip_tac >> Cases_on `MEM v i.inst_outputs` >> gvs[] >> metis_tac[]
QED

Theorem ru_stutter_state:
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C s.vs_labels /\
  frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\
  keep_deleted Ck fn i /\
  keep2_frames_agree Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  ?s1. (!fuel. step_inst fuel C i s = OK s1) /\
       s1 = s with <| vs_vars := s1.vs_vars;
                      vs_gas_readings := s1.vs_gas_readings |> /\
       !i2. active_inst fn i2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) ==>
            keep2_frames_agree Ck keep_paired stk PG
              (step_prov PG G i s1) (step_taint i s s1 tn) fn i2
              (s1 with vs_inst_idx := SUC s.vs_inst_idx)
              stk' PG' G' tn' fn' j t
Proof
  strip_tac >> drule_all ru_deleted_total >> strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `MEM i (fn_insts fn)` by (fs[active_inst_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ ctx_wf C` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  fs[keep2_frames_agree_def] >>
  `fn' = remove_unused_function_with remove_unused_keep_alloca_op fn` by
    (qpat_assum `lookup_function fn.fn_name Ck.ctx_functions = SOME fn'` mp_tac >>
     qpat_assum `Ck = _` (fn th => PURE_REWRITE_TAC [th]) >> simp[lookup_function_ru_context]) >>
  `~MEM i (fn_insts fn')` by fs[keep_deleted_def] >>
  `!v. MEM v i.inst_outputs ==> ~MEM v (fn_ir_vars fn')` by metis_tac[ru_deleted_outputs] >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
    (is_effect_free_op i.inst_opcode \/ i.inst_opcode = GAS)` by
    (mp_tac (Q.INST [`fn` |-> `fn`,`fn'` |-> `fn'`,`i` |-> `i`,
        `preserve` |-> `remove_unused_keep_alloca_op`] ru_deleted_opcode) >>
     simp[remove_unused_keep_alloca_op_def,removeUnusedDefsTheory.remove_unused_must_preserve_op_def]) >>
  
  `u = s with <|vs_vars := u.vs_vars; vs_gas_readings := u.vs_gas_readings|>` by
     metis_tac[ru_deleted_state_fields] >>
  `keep2_state_agrees fn fn' u t` by metis_tac[ru_deleted_ok_state] >>
  `keep2_ghosts fn fn' (step_prov PG G i u) (step_taint i s u tn) G' tn'` by
     metis_tac[ru_deleted_ghosts] >>
  `keep2_state_agrees fn fn' (u with vs_inst_idx := SUC s.vs_inst_idx) t` by
    (qpat_x_assum `keep2_state_agrees fn fn' u t` mp_tac >>
     PURE_REWRITE_TAC [keep2_state_agrees_def,execution_frame_def] >> simp[]) >>
  rpt strip_tac >> metis_tac[]
QED

Theorem ru_keep_stutter:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions /\
  ctx_labels_bound C s.vs_labels /\
  frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\
  keep_deleted Ck fn i /\
  keep2_frames_agree Ck keep_paired stk PG G tn fn i s stk' PG' G' tn' fn' j t ==>
  ?s1. (!fuel. step_inst fuel C i s = OK s1) /\
       s1 = s with <| vs_vars := s1.vs_vars;
                      vs_gas_readings := s1.vs_gas_readings |> /\
       !i2. active_inst fn i2 (s1 with vs_inst_idx := SUC s.vs_inst_idx) ==>
            keep2_frames_agree Ck keep_paired stk PG
              (step_prov PG G i s1) (step_taint i s s1 tn) fn i2
              (s1 with vs_inst_idx := SUC s.vs_inst_idx)
              stk' PG' G' tn' fn' j t
Proof
  metis_tac[ru_stutter_state,o2_src_pre_def]
QED

Theorem ru_keep_stop_transfer:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  o2_src_pre D lo C vs /\ EVERY (\fn. wf_ssa fn) C.ctx_functions ==>
  stop_transfer_prefix (\G tn fn i s. ~decode_stop G tn fn s) vs C keep_paired
    (keep_deleted Ck) (keep2_frames_agree Ck keep_paired)
Proof
  metis_tac[ru_stop_transfer_shape,o2_src_pre_def]
QED

val kept = ``\i. MEM i (fn_insts fn')``;

Theorem ru_keep2_update[local]:
  keep2_state_agrees fn fn' s t ==>
  keep2_state_agrees fn fn' (update_var v w s) (update_var v w t)
Proof
  simp[keep2_state_lookup,update_var_def,execution_frame_def,lookup_var_def,FLOOKUP_UPDATE]
QED

Theorem ru_keep2_update_dead[local]:
  keep2_state_agrees fn fn' s t /\ ~MEM v (fn_ir_vars fn') ==>
  keep2_state_agrees fn fn' (update_var v w s) t
Proof
  simp[keep2_state_lookup,update_var_def,execution_frame_def,lookup_var_def,FLOOKUP_UPDATE] >>
  metis_tac[]
QED

Theorem ru_phi_eval_agree[local]:
  keep2_state_agrees fn fn' s t /\ MEM i (fn_insts fn) /\ MEM i (fn_insts fn') ==>
  eval_one_phi s i = eval_one_phi t i
Proof
  strip_tac >>
  `(!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn'))` by
    (simp[fn_ir_vars_member] >> metis_tac[fn_insts_mem_block,operand_var_in_inst_uses]) >>
  `s.vs_prev_bb = t.vs_prev_bb /\ s.vs_labels = t.vs_labels` by
    fs[keep2_state_lookup,execution_frame_def] >>
  `!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    (rpt strip_tac >> Cases_on `op` >> fs[eval_operand_def,keep2_state_lookup] >> metis_tac[]) >>
  simp[eval_one_phi_def] >>
  Cases_on `i.inst_outputs` >> simp[] >> Cases_on `t'` >> simp[] >>
  Cases_on `t.vs_prev_bb` >> simp[] >>
  Cases_on `resolve_phi x i.inst_operands` >> simp[] >>
  metis_tac[resolve_phi_MEM]
QED

Theorem ru_phi_filter:
  !xs s t u.
    (!i j. i < j /\ j < LENGTH xs /\ (EL j xs).inst_opcode = PHI ==>
          (EL i xs).inst_opcode = PHI) /\
    EVERY (\i. MEM i (fn_insts fn)) xs /\
    (!i v. MEM i xs /\ ~MEM i (fn_insts fn') /\ MEM v i.inst_outputs ==>
       ~MEM v (fn_ir_vars fn')) /\
    keep2_state_agrees fn fn' s t /\ eval_phis s xs = OK u ==>
    ?v. eval_phis t (FILTER ^kept xs) = OK v /\ keep2_state_agrees fn fn' u v
Proof
  Induct >- (simp[eval_phis_def] >> metis_tac[]) >>
  simp_tac std_ss [EVERY_DEF,FILTER] >> rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PHI`
  >- (fs[eval_phis_def] >>
      Cases_on `eval_one_phi s h` >> fs[] >> PairCases_on `x` >> fs[] >>
      Cases_on `eval_phis s xs` >> fs[] >>
      rename1 `eval_phis s xs = OK z` >>
      `?z'. eval_phis t (FILTER ^kept xs) = OK z' /\ keep2_state_agrees fn fn' z z'` by
        (qpat_assum `!ss tt uu. _` (qspecl_then [`s`,`t`,`z`] mp_tac) >>
         impl_tac >- (simp[] >> conj_tac >- (rpt strip_tac >>
           qpat_assum `!i j. i < j /\ _ ==> _` (qspecl_then [`SUC i`,`SUC j`] mp_tac) >>
           simp[EL_CONS]) >> metis_tac[]) >> simp[]) >>
      Cases_on `MEM h (fn_insts fn')`
      >- (`eval_one_phi t h = SOME (x0,x1)` by metis_tac[ru_phi_eval_agree] >>
          simp[eval_phis_def] >> metis_tac[ru_keep2_update]) >>
      simp[] >> `~MEM x0 (fn_ir_vars fn')` by
        metis_tac[eval_one_phi_output_mem,MEM] >>
      metis_tac[ru_keep2_update_dead]) >>
  fs[eval_phis_def] >>
  Cases_on `MEM h (fn_insts fn')` >> simp[eval_phis_def] >>
  `eval_phis t (FILTER ^kept xs) = OK t` by
    (irule eval_phis_filter_no_phi >> rpt strip_tac >>
     qpat_assum `!i j. i < j /\ _ ==> _` (qspecl_then [`0`,`SUC i`] mp_tac) >> simp[EL_CONS]) >>
  metis_tac[]
QED

Theorem ru_phi_suffix_filter:
  !xs P.
    (!i j. i < j /\ j < LENGTH xs /\ (EL j xs).inst_opcode = PHI ==>
           (EL i xs).inst_opcode = PHI) ==>
    DROP (phi_prefix_length (FILTER P xs)) (FILTER P xs) =
    FILTER P (DROP (phi_prefix_length xs) xs)
Proof
  Induct >> simp[phi_prefix_length_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PHI`
  >- (Cases_on `P h` >> simp[phi_prefix_length_def] >>
      first_x_assum irule >> rpt strip_tac >>
      qpat_assum `!i j. _` (qspecl_then [`SUC i`,`SUC j`] mp_tac) >> simp[EL_CONS]) >>
  Cases_on `P h` >> simp[phi_prefix_length_def] >>
  `phi_prefix_length (FILTER P xs) = 0` suffices_by simp[] >>
  irule no_phis_phi_prefix_length_zero >> simp[EVERY_FILTER,EVERY_EL] >>
  rpt strip_tac >> qpat_assum `!i j. _` (qspecl_then [`0`,`SUC n`] mp_tac) >> simp[EL_CONS]
QED

Theorem ru_keep2_idx:
  keep2_state_agrees fn fn' s t ==>
  keep2_state_agrees fn fn' (s with vs_inst_idx := a) (t with vs_inst_idx := b)
Proof
  simp[keep2_state_lookup,execution_frame_def,lookup_var_def]
QED

Theorem ru_get_drop:
  get_instruction bb k = SOME i <=>
  ?xs. DROP k bb.bb_instructions = i::xs
Proof
  simp[get_instruction_def] >> EQ_TAC >> strip_tac
  >- (qexists_tac `DROP (SUC k) bb.bb_instructions` >> simp[DROP_CONS_EL]) >>
  Cases_on `k < LENGTH bb.bb_instructions` >> fs[DROP_EQ_NIL,DROP_CONS_EL] >> metis_tac[DROP_EQ_NIL,NOT_CONS_NIL,NOT_LESS]
QED







Theorem ru_phi_available_at_exit[local]:
  wf_function fn /\ fn_inst_wf fn /\ MEM bb fn.fn_blocks /\
  bb.bb_label = s.vs_current_bb /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
  is_terminator (EL s.vs_inst_idx bb.bb_instructions).inst_opcode /\
  sue_boundary_defined fn bb s.vs_inst_idx s /\ def_available_at fn bb NONE v ==>
  v IN FDOM s.vs_vars
Proof
  strip_tac >> fs[def_available_at_def] >>
  Cases_on `def_bb = bb`
  >- (gvs[] >>
      `bb_well_formed bb /\ EVERY inst_wf bb.bb_instructions` by
        metis_tac[wf_function_bb_well_formed,fn_inst_wf_every_bb] >>
      `?k. k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = def_inst` by metis_tac[MEM_EL] >>
      `inst_wf def_inst` by metis_tac[EVERY_MEM] >>
      `~is_terminator def_inst.inst_opcode` by metis_tac[terminator_no_outputs,MEM] >>
      `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by metis_tac[bb_well_formed_def] >>
      `k < s.vs_inst_idx` by (Cases_on `k = s.vs_inst_idx` >> gvs[] >> decide_tac) >>
      fs[sue_boundary_defined_def] >> metis_tac[]) >>
  `def_bb.bb_label <> bb.bb_label` by metis_tac[same_label_same_block] >>
  fs[sue_boundary_defined_def,strict_dom_vars_defined_def] >> metis_tac[]
QED

Theorem ru_phi_source_success:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ sue_frame_defined fn s /\
  active_inst fn i s /\ is_terminator i.inst_opcode /\
  step_inst fuel C i s = OK u /\ ~u.vs_halted /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb ==>
  ?sp. eval_phis u bb.bb_instructions = OK sp
Proof
  strip_tac >> fs[active_inst_def] >>
  rename1 `MEM pb fn.fn_blocks` >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = u.vs_current_bb` by metis_tac[lookup_block_MEM,lookup_block_label] >>
  `bb_well_formed pb /\ EVERY inst_wf pb.bb_instructions` by metis_tac[wf_function_bb_well_formed,fn_inst_wf_every_bb] >>
  `fn_cfg_edge fn s.vs_current_bb u.vs_current_bb` by metis_tac[sue_terminator_cfg_edge] >>
  `FDOM s.vs_vars SUBSET FDOM u.vs_vars` by metis_tac[sue_terminator_domain_mono] >>
  `u.vs_prev_bb = SOME s.vs_current_bb` by metis_tac[is_terminator_not_invoke,step_inst_non_invoke,venomExecProofsTheory.step_inst_base_term_prev_bb] >>
  `sue_boundary_defined fn pb s.vs_inst_idx s` by fs[sue_frame_defined_def] >>
  irule makeSsaCurrentPhiBatchRuntimeTheory.current_phi_batch_success_all >>
  rpt strip_tac >>
  `phi_edge_uses_wf fn bb inst` by (fs[wf_ssa_def,def_dominates_uses_def] >> metis_tac[]) >>
  `?v. MEM (s.vs_current_bb,v) (phi_pairs inst.inst_operands)` by
    (fs[phi_edge_uses_wf_def] >>
     qpat_x_assum `!pred. fn_cfg_edge _ pred _ <=> _` (qspec_then `s.vs_current_bb` mp_tac) >>
     simp[] >> strip_tac >> PairCases_on `p` >> gvs[] >> metis_tac[]) >>
  `?op. resolve_phi s.vs_current_bb inst.inst_operands = SOME op` by metis_tac[phi_pairs_resolve_phi_some] >>
  `?v. op = Var v` by metis_tac[phi_edge_uses_wf_def,resolve_phi_well_formed] >>
  gvs[] >>
  `def_available_at fn pb NONE v'` by
    (drule_all resolved_phi_input_available >> strip_tac >>
     `pb' = pb` by metis_tac[same_label_same_block] >> gvs[]) >>
  `v' IN FDOM s.vs_vars` by (irule ru_phi_available_at_exit >> metis_tac[]) >>
  `v' IN FDOM u.vs_vars` by fs[SUBSET_DEF] >>
  `inst_wf inst` by metis_tac[fn_inst_wf_every_bb,EVERY_MEM] >>
  `?out. inst.inst_outputs = [out]` by
    (fs[inst_wf_def] >> Cases_on `inst.inst_outputs` >> gvs[] >> Cases_on `t` >> gvs[]) >>
  simp[eval_one_phi_def,eval_operand_def,lookup_var_def,FLOOKUP_DEF]
QED


Theorem ru_sublist_equal_length[local]:
  !ys xs. sublist xs ys /\ LENGTH xs = LENGTH ys ==> xs = ys
Proof
  Induct >> Cases_on `xs` >> simp[sublist_def] >> rpt strip_tac >>
  Cases_on `h = h'` >> fs[sublist_def] >>
  imp_res_tac sublist_length >> fs[]
QED

Theorem ru_block_list_length[local]:
  !xs ys. LIST_REL (\a b. b = a with bb_instructions := b.bb_instructions /\
       sublist b.bb_instructions a.bb_instructions) xs ys ==>
    LENGTH (fn_insts_blocks ys) <= LENGTH (fn_insts_blocks xs) /\
    (LENGTH (fn_insts_blocks ys) = LENGTH (fn_insts_blocks xs) ==> ys = xs)
Proof
  Induct >> Cases_on `ys` >> simp[fn_insts_blocks_def] >>
  rpt gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
  imp_res_tac sublist_length >>
  conj_tac >- decide_tac >> strip_tac >>
  `LENGTH h.bb_instructions = LENGTH h'.bb_instructions /\
   LENGTH (fn_insts_blocks t) = LENGTH (fn_insts_blocks xs)` by decide_tac >>
  `h.bb_instructions = h'.bb_instructions` by metis_tac[ru_sublist_equal_length] >>
  fs[] >> metis_tac[]
QED

Theorem ru_pass_decrease[local]:
  remove_unused_single_pass_with preserve fn <> fn ==>
  LENGTH (fn_insts (remove_unused_single_pass_with preserve fn)) < LENGTH (fn_insts fn)
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`] ru_single_pass_blocks) >> strip_tac >>
  `LIST_REL (\a b. b = a with bb_instructions := b.bb_instructions /\
       sublist b.bb_instructions a.bb_instructions) fn.fn_blocks
       (remove_unused_single_pass_with preserve fn).fn_blocks` by
     (irule LIST_REL_mono >> qexists_tac `\bb bb'. bb' = bb with bb_instructions := bb'.bb_instructions /\
       sublist bb'.bb_instructions bb.bb_instructions /\
       (!i. MEM i bb.bb_instructions /\ i.inst_opcode <> NOP /\
        (preserve i.inst_opcode \/ ~is_removable i) ==> MEM i bb'.bb_instructions)` >> simp[]) >>
  drule ru_block_list_length >> simp[GSYM fn_insts_def] >> strip_tac >>
  CCONTR_TAC >> `LENGTH (fn_insts (remove_unused_single_pass_with preserve fn)) = LENGTH (fn_insts fn)` by decide_tac >>
  res_tac >> fs[]
QED

Theorem ru_final_fixed[local]:
  remove_unused_single_pass_with preserve (remove_unused_function_with preserve fn) =
    remove_unused_function_with preserve fn
Proof
  `?g. remove_unused_iterate_with preserve fn = SOME g` by
    (Cases_on `remove_unused_iterate_with preserve fn` >> simp[] >>
     fs[remove_unused_iterate_with_def,OWHILE_EQ_NONE] >>
     `!n. LENGTH (fn_insts (FUNPOW (remove_unused_single_pass_with preserve) n fn)) + n <=
          LENGTH (fn_insts fn)` by
       (Induct >> simp[FUNPOW_SUC] >>
        `remove_unused_single_pass_with preserve (FUNPOW (remove_unused_single_pass_with preserve) n fn) <>
          FUNPOW (remove_unused_single_pass_with preserve) n fn` by metis_tac[] >>
        drule ru_pass_decrease >> decide_tac) >>
     first_x_assum (qspec_then `SUC (LENGTH (fn_insts fn))` mp_tac) >> simp[]) >>
  simp[remove_unused_function_with_def] >>
  fs[remove_unused_iterate_with_def] >> drule OWHILE_ENDCOND >> simp[]
QED

Theorem ru_phi_var_operand[local]:
  !ops v. MEM v (phi_value_vars ops) ==> MEM (Var v) ops
Proof
  ho_match_mp_tac phi_value_vars_ind >> simp[phi_value_vars_def] >> metis_tac[]
QED

Theorem ru_live_has_use[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
  MEM v (live_after_at (protect_liveness fn (remove_unused_phi_vars fn) (liveness_analyze fn))
      bb.bb_label k (LENGTH bb.bb_instructions)) ==>
  ?i. MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands
Proof
  strip_tac >>
  `MEM v (remove_unused_phi_vars fn) \/
   MEM v (live_after_at (liveness_analyze fn) bb.bb_label k (LENGTH bb.bb_instructions))` by
    (mp_tac (Q.SPECL [`fn`,`remove_unused_phi_vars fn`,`liveness_analyze fn`,`bb`,`k`] live_after_protect_liveness) >>
     impl_tac >- simp[] >> disch_then (fn th => metis_tac[th,MEM_APPEND]))
  >- (qpat_x_assum `MEM v (remove_unused_phi_vars fn)` mp_tac >>
      simp[removeUnusedDefsTheory.remove_unused_phi_vars_def,MEM_FLAT,MEM_MAP,PULL_EXISTS] >> rpt strip_tac >>
      BasicProvers.every_case_tac >> fs[] >> metis_tac[ru_phi_var_operand,MEM_fn_insts]) >>
  qpat_x_assum `MEM v (live_after_at (protect_liveness _ _ _) _ _ _)` kall_tac >>
  fs[removeUnusedDefsTheory.live_after_at_def] >> BasicProvers.every_case_tac >> fs[] >>
  drule_all (SIMP_RULE (srw_ss()) [LET_THM] livenessProofsTheory.liveness_sound_proof) >>
  strip_tac >>
  fs[livenessDefsTheory.used_before_defined_def,livenessDefsTheory.var_used_at_def,
     inst_uses_def,MEM_operand_vars_eq_Var] >>
  metis_tac[lookup_block_MEM,EL_MEM,MEM_fn_insts]
QED

Theorem ru_pass_supported[local]:
  wf_function fn /\ MEM i (fn_insts (remove_unused_single_pass_with preserve fn)) ==>
  i.inst_opcode <> NOP /\ (preserve i.inst_opcode \/ ~is_removable i \/
    ?v j. MEM v i.inst_outputs /\ MEM j (fn_insts fn) /\ MEM (Var v) j.inst_operands)
Proof
  simp[remove_unused_single_pass_with_def,LET_THM,clear_nops_function_def,passTransformTheory.function_map_transform_def,
    MAP_MAP_o,combinTheory.o_DEF,fn_insts_def,MEM_fn_insts_blocks_iff,MEM_MAP,
    clear_nops_block_def,remove_unused_block_with_def,MEM_FILTER,indexedListsTheory.MEM_MAPi] >>
  strip_tac >> qpat_x_assum `bb = _ with bb_instructions := _` SUBST_ALL_TAC >>
  fs[MEM_FILTER,indexedListsTheory.MEM_MAPi,remove_unused_inst_with_def,AllCaseEqs(),mk_nop_inst_def,EVERY_MEM] >>
  fs[]
  >- (qpat_x_assum `_ with <|inst_opcode := NOP; inst_operands := []; inst_outputs := []|> = i`
        (SUBST_ALL_TAC o SYM) >> fs[]) >>
  drule_all ru_live_has_use >> simp[fn_insts_def,MEM_fn_insts_blocks_iff] >> metis_tac[]
QED

Theorem ru_pass_preserves_used[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  MEM i (fn_insts fn) /\ i.inst_opcode <> NOP /\
  (preserve i.inst_opcode \/ ~is_removable i \/
   ?v j. MEM v i.inst_outputs /\ MEM j (fn_insts fn) /\ MEM (Var v) j.inst_operands) ==>
  MEM i (fn_insts (remove_unused_single_pass_with preserve fn))
Proof
  strip_tac >>
  fs[fn_insts_def,MEM_fn_insts_blocks_iff] >>
  `?k. k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i` by metis_tac[MEM_EL] >>
  qabbrev_tac `lr = protect_liveness fn (remove_unused_phi_vars fn) (liveness_analyze fn)` >>
  `MEM (clear_nops_block (remove_unused_block_with preserve lr bb))
      (remove_unused_single_pass_with preserve fn).fn_blocks` by
    (simp[remove_unused_single_pass_with_def,LET_THM,clear_nops_function_def,passTransformTheory.function_map_transform_def,
      MAP_MAP_o,combinTheory.o_DEF,MEM_MAP,Abbr`lr`] >>
     metis_tac[]) >>
  qexists_tac `clear_nops_block (remove_unused_block_with preserve lr bb)` >> simp[] >>
  simp[clear_nops_block_def,remove_unused_block_with_def,MEM_FILTER,indexedListsTheory.MEM_MAPi] >>
  qexists_tac `k` >>
  simp_tac bool_ss [] >>
  `remove_unused_inst_with preserve (live_after_at lr bb.bb_label k (LENGTH bb.bb_instructions)) i = i` suffices_by metis_tac[] >>
  PURE_REWRITE_TAC [remove_unused_inst_with_def] >>
  Cases_on `preserve i.inst_opcode` >> asm_rewrite_tac[] >>
  Cases_on `is_removable i` >> asm_rewrite_tac[] >>
  Cases_on `EVERY (\v. ~MEM v (live_after_at lr bb.bb_label k (LENGTH bb.bb_instructions))) i.inst_outputs` >>
  asm_rewrite_tac[] >>
  `v IN single_pass_nop_outputs preserve fn` by
    (simp[single_pass_nop_outputs_def,LET_THM,pred_setTheory.IN_BIGUNION,MEM_MAP,PULL_EXISTS,
      block_nop_outputs_def,MEM_FLAT,indexedListsTheory.MEM_MAPi] >>
     qexistsl_tac [`bb`,`k`] >> simp_tac bool_ss [] >>
     qpat_assum `Abbrev (lr = _)` (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  metis_tac[removeUnusedSsaProofsTheory.nop_output_not_used_as_operand,MEM_fn_insts,fn_insts_def,MEM_fn_insts_blocks_iff]
QED


val supported_set = ``\P preserve. !i. P i ==>
  i.inst_opcode <> NOP /\ (preserve i.inst_opcode \/ ~is_removable i \/
    ?v j. MEM v i.inst_outputs /\ P j /\ MEM (Var v) j.inst_operands)``;

Theorem ru_iterate_preserves_supported[local]:
  !fn r. OWHILE (\g. remove_unused_single_pass_with preserve g <> g)
     (remove_unused_single_pass_with preserve) fn = SOME r ==>
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  (!i. P i ==> MEM i (fn_insts fn)) /\ ^supported_set P preserve ==>
  !i. P i ==> MEM i (fn_insts r)
Proof
  ho_match_mp_tac OWHILE_IND >> simp_tac bool_ss [BETA_THM] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  `wf_function (remove_unused_single_pass_with preserve fn) /\
    fn_inst_wf (remove_unused_single_pass_with preserve fn) /\
    wf_ssa (remove_unused_single_pass_with preserve fn)` by
    metis_tac[removeUnusedStructProofsTheory.rusp_preserves_all,wf_ssa_def,fn_inst_wf_nop_outputs_empty] >>
  `!i. P i ==> MEM i (fn_insts (remove_unused_single_pass_with preserve fn))` by
    metis_tac[ru_pass_preserves_used] >>
  metis_tac[]
QED

Theorem ru_final_preserves_supported[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  (!i. P i ==> MEM i (fn_insts fn)) /\ ^supported_set P preserve ==>
  !i. P i ==> MEM i (fn_insts (remove_unused_function_with preserve fn))
Proof
  strip_tac >> simp[remove_unused_function_with_def] >>
  Cases_on `remove_unused_iterate_with preserve fn` >> fs[remove_unused_iterate_with_def] >>
  drule (BETA_RULE ru_iterate_preserves_supported) >>
  disch_then (mp_tac o Q.SPEC `P`) >> simp[]
QED

Theorem ru_final_supported[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ fn' = remove_unused_function_with preserve fn ==>
  ^supported_set (\i. MEM i (fn_insts fn')) preserve
Proof
  BETA_TAC >> strip_tac >>
  `wf_function fn'` by metis_tac[ru_function_wf] >>
  `remove_unused_single_pass_with preserve fn' = fn'` by metis_tac[ru_final_fixed] >>
  rpt strip_tac >>
  `MEM i (fn_insts (remove_unused_single_pass_with preserve fn'))` by metis_tac[] >>
  metis_tac[ru_pass_supported]
QED

Theorem ru_split_members[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  kept_fn = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  full = remove_unused_function_with remove_unused_must_preserve_op fn ==>
  (!i. MEM i (fn_insts full) ==> MEM i (fn_insts kept_fn)) /\
  (!i. MEM i (fn_insts kept_fn) /\ i.inst_opcode <> ALLOCA ==> MEM i (fn_insts full)) /\
  (!i. MEM i (fn_insts kept_fn) /\ ~MEM i (fn_insts full) ==>
     !v j. MEM v i.inst_outputs /\ MEM j (fn_insts kept_fn) ==> ~MEM (Var v) j.inst_operands)
Proof
  strip_tac >>
  `wf_function kept_fn /\ fn_inst_wf kept_fn /\ wf_ssa kept_fn` by metis_tac[ru_function_wf] >>
  `^supported_set (\i. MEM i (fn_insts full)) remove_unused_must_preserve_op` by metis_tac[BETA_RULE ru_final_supported] >>
  `^supported_set (\i. MEM i (fn_insts kept_fn)) remove_unused_keep_alloca_op` by metis_tac[BETA_RULE ru_final_supported] >>
  RULE_ASSUM_TAC BETA_RULE >>
  `!i. MEM i (fn_insts full) ==> MEM i (fn_insts kept_fn)` by
    (mp_tac (BETA_RULE (Q.INST [`P` |-> `\i. MEM i (fn_insts full)`,
       `preserve` |-> `remove_unused_keep_alloca_op`] ru_final_preserves_supported)) >>
     impl_tac >- (rpt conj_tac >> rpt strip_tac >> fs[remove_unused_keep_alloca_op_def] >>
       metis_tac[ru_function_inst_members]) >> metis_tac[]) >>
  `!i. MEM i (fn_insts kept_fn) /\ i.inst_opcode = ALLOCA ==> !v. ~MEM (Var v) i.inst_operands` by
    (fs[fn_inst_wf_def,fn_insts_def,MEM_fn_insts_blocks_iff] >>
     rpt strip_tac >> `inst_wf i` by metis_tac[] >>
     qpat_x_assum `inst_wf i` mp_tac >> PURE_REWRITE_TAC [inst_wf_def] >>
     qpat_assum `i.inst_opcode = ALLOCA` (fn th => simp_tac (srw_ss()) [th]) >> rpt strip_tac >> gvs[]) >>
  `!i. MEM i (fn_insts kept_fn) /\ i.inst_opcode <> ALLOCA ==> MEM i (fn_insts full)` by
    (mp_tac (BETA_RULE (Q.INST [`P` |-> `\i. MEM i (fn_insts kept_fn) /\ i.inst_opcode <> ALLOCA`,
        `preserve` |-> `remove_unused_must_preserve_op`] ru_final_preserves_supported)) >>
     impl_tac >- (rpt conj_tac >> rpt strip_tac >> fs[remove_unused_keep_alloca_op_def] >>
       metis_tac[ru_function_inst_members]) >> metis_tac[]) >>
  rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
  rpt strip_tac >>
  `j.inst_opcode <> ALLOCA` by metis_tac[] >>
  `MEM j (fn_insts full)` by metis_tac[] >>
  `MEM i (fn_insts fn) /\ full = remove_unused_function_with remove_unused_must_preserve_op fn` by
    metis_tac[ru_function_inst_members] >>
  metis_tac[ru_function_operand_defs]
QED


Theorem ru_function_filter_eq[local]:
  fn' = remove_unused_function_with preserve fn /\ wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  fn' = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
            FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions) fn.fn_blocks
Proof
  strip_tac >> drule ru_function_blocks >> strip_tac >>
  `wf_function fn'` by metis_tac[ru_function_wf] >>
  `fn'.fn_blocks = MAP (\bb. bb with bb_instructions :=
      FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions) fn.fn_blocks` suffices_by
    (strip_tac >> qpat_assum `fn' = fn with fn_blocks := _` (fn th => CONV_TAC (LHS_CONV (REWR_CONV th))) >>
     qpat_assum `fn'.fn_blocks = MAP _ _` (fn th => PURE_REWRITE_TAC [th]) >> REFL_TAC) >>
  qpat_x_assum `LIST_REL _ _ _` (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  irule LIST_EQ >> simp_tac (srw_ss()) [LENGTH_MAP,EL_MAP] >>
  conj_tac
  >- (rpt strip_tac >>
  `x < LENGTH fn.fn_blocks` by decide_tac >>
  qpat_assum `x < LENGTH fn.fn_blocks` (fn th => simp_tac (srw_ss()) [EL_MAP,th]) >>
  `MEM (EL x fn.fn_blocks) fn.fn_blocks /\ MEM (EL x fn'.fn_blocks) fn'.fn_blocks` by
    metis_tac[EL_MEM] >>
  `?bb'. MEM bb' fn'.fn_blocks /\ bb' = EL x fn.fn_blocks with bb_instructions :=
    FILTER (\i. MEM i (fn_insts fn')) (EL x fn.fn_blocks).bb_instructions` by
    metis_tac[ru_function_block_filter] >>
  first_x_assum (qspec_then `x` mp_tac) >> impl_tac >- decide_tac >>
  disch_then (strip_assume_tac o BETA_RULE) >>
  `bb'.bb_label = (EL x fn'.fn_blocks).bb_label` by
    (qsuff_tac `bb'.bb_label = (EL x fn.fn_blocks).bb_label /\
       (EL x fn'.fn_blocks).bb_label = (EL x fn.fn_blocks).bb_label` >- metis_tac[] >>
     conj_tac
     >- (qpat_assum `bb' = _` (mp_tac o Q.AP_TERM `\b. b.bb_label`) >> simp[]) >>
     qpat_assum `EL x fn'.fn_blocks = _` (mp_tac o Q.AP_TERM `\b. b.bb_label`) >> simp[]) >>
  `bb' = EL x fn'.fn_blocks` by metis_tac[makeSsaCurrentCfgTheory.distinct_labels_same_block,wf_function_def] >>
  metis_tac[]) >> metis_tac[]
QED

Theorem ru_stage_functions:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' ==>
  C'.ctx_functions = MAP remove_unused_function C.ctx_functions
Proof
  simp[ctx_pass_stage_def] >> strip_tac >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >>
  rpt (pop_assum kall_tac) >>
  qspec_tac (`C'.ctx_functions`, `ys`) >>
  qspec_tac (`C.ctx_functions`, `xs`) >>
  Induct >> Cases >> simp[] >>
  rpt strip_tac >> gvs[fn_pass_step_def,
    venomPassDispatcherTheory.execute_configured_fn_pass_def, venomPassDispatcherTheory.fn_pass_output_def]
QED

Theorem ru_keep_half_drops:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\ o1_ctx_shape_at ShapeO2 C /\
  MEM fn C.ctx_functions /\ lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  unused_alloca_drop (remove_unused_function_with remove_unused_keep_alloca_op fn) fn'
Proof
  strip_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ ctx_wf C` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule lookup_function_self >> fs[ctx_wf_def,ctx_distinct_fn_names_def,ctx_fn_names_def]) >>
  drule ru_stage_functions >> strip_tac >>
  `fn' = remove_unused_function_with remove_unused_must_preserve_op fn` by
    (qpat_x_assum `lookup_function fn.fn_name C'.ctx_functions = SOME fn'` mp_tac >>
     simp[remove_unused_function_instance,lookup_function_map,ru_function_fn_name]) >>
  qabbrev_tac `kept_fn = remove_unused_function_with remove_unused_keep_alloca_op fn` >>
  `(!i. MEM i (fn_insts fn') ==> MEM i (fn_insts kept_fn)) /\
    (!i. MEM i (fn_insts kept_fn) /\ i.inst_opcode <> ALLOCA ==> MEM i (fn_insts fn')) /\
    (!i. MEM i (fn_insts kept_fn) /\ ~MEM i (fn_insts fn') ==>
       !v j. MEM v i.inst_outputs /\ MEM j (fn_insts kept_fn) ==> ~MEM (Var v) j.inst_operands)` by
    (mp_tac (Q.INST [`full` |-> `fn'`] ru_split_members) >> simp[Abbr`kept_fn`] >> metis_tac[]) >>
  `kept_fn = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
            FILTER (\i. MEM i (fn_insts kept_fn)) bb.bb_instructions) fn.fn_blocks` by
    metis_tac[ru_function_filter_eq,markerTheory.Abbrev_def] >>
  `fn' = fn with fn_blocks := MAP (\bb. bb with bb_instructions :=
            FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions) fn.fn_blocks` by
    metis_tac[ru_function_filter_eq] >>
  qpat_x_assum `Abbrev (kept_fn = _)` (fn th =>
    PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp_tac bool_ss [unused_alloca_drop_def] >>
  qexists_tac `\i. ~MEM i (fn_insts fn')` >> BETA_TAC >>
  conj_tac
  >- (qpat_assum `kept_fn = fn with fn_blocks := _` (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >>
      qpat_assum `fn' = fn with fn_blocks := _` (fn th => CONV_TAC (LHS_CONV (REWR_CONV th))) >>
      simp_tac (srw_ss()) [MAP_MAP_o,combinTheory.o_DEF,FILTER_FILTER,ir_function_component_equality] >>
      irule MAP_CONG >> simp_tac (srw_ss()) [FILTER_EQ,basic_block_component_equality] >> metis_tac[]) >>
  metis_tac[MEM_fn_insts]
QED

Theorem ru_copy_phi_writer_closed[local]:
  !origin g x. copy_phi_var origin g x ==> !h.
    (!i. MEM i (fn_insts g) /\ MEM x i.inst_outputs ==> MEM i (fn_insts h)) /\
    (!i j v. MEM i (fn_insts h) /\ MEM (Var v) i.inst_operands /\
      MEM j (fn_insts g) /\ MEM v j.inst_outputs ==> MEM j (fn_insts h)) ==>
    copy_phi_var origin h x
Proof
  ho_match_mp_tac unitShapeDefsTheory.copy_phi_var_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  rpt strip_tac >> metis_tac[unitShapeDefsTheory.copy_phi_var_rules,MEM]
QED

Theorem ru_reachable_view[local]:
  fn' = remove_unused_function_with preserve fn /\ wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  (!bb i. MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\ MEM i bb.bb_instructions /\
    MEM i (fn_insts fn') ==> MEM (reachable_inst fn bb.bb_label i) (fn_insts (reachable_fn fn'))) /\
  (!j. MEM j (fn_insts (reachable_fn fn')) ==>
    ?bb i. MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\ MEM i bb.bb_instructions /\
       MEM i (fn_insts fn') /\ j = reachable_inst fn bb.bb_label i)
Proof
  strip_tac >>
  `fn_reachable fn' = fn_reachable fn /\ fn_labels fn' = fn_labels fn /\ fn_cfg_edge fn' = fn_cfg_edge fn` by
    metis_tac[ru_function_reachable,ru_function_labels,ru_function_cfg] >>
  `!l. reachable_inst fn' l = reachable_inst fn l` by
    simp[FUN_EQ_THM,reachable_inst_def,reachable_preds_def,GSYM fn_labels_def] >>
  conj_tac
  >- (rpt strip_tac >> drule_all ru_function_block_filter >> strip_tac >>
      PURE_REWRITE_TAC [MEM_reachable_fn_insts] >> qexistsl_tac [`bb'`,`i`] >>
      rpt conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `bb' = _` SUBST1_TAC >>
      simp_tac (srw_ss()) [MEM_FILTER] >> metis_tac[]) >>
  rpt strip_tac >> fs[MEM_reachable_fn_insts] >>
  drule ru_function_blocks >> strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> disch_then (strip_assume_tac o BETA_RULE) >>
  `bb.bb_label = x.bb_label` by
    (qpat_assum `bb = x with bb_instructions := _` (mp_tac o Q.AP_TERM `\b. b.bb_label`) >> simp[]) >>
  `MEM i (fn_insts fn')` by metis_tac[MEM_fn_insts] >>
  qexistsl_tac [`x`,`i`] >> metis_tac[sublist_mem]
QED

Theorem ru_view_writer_closed[local]:
  fn' = remove_unused_function_with preserve fn /\ wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  (!i. MEM i (fn_insts (reachable_fn fn')) ==> MEM i (fn_insts (reachable_fn fn))) /\
  (!i j v. MEM i (fn_insts (reachable_fn fn')) /\ MEM (Var v) i.inst_operands /\
    MEM j (fn_insts (reachable_fn fn)) /\ MEM v j.inst_outputs ==> MEM j (fn_insts (reachable_fn fn')))
Proof
  strip_tac >> drule_all ru_reachable_view >> strip_tac >>
  conj_tac >- (rpt strip_tac >> metis_tac[MEM_reachable_fn_insts]) >>
  rpt strip_tac >>
  qpat_assum `MEM i (fn_insts (reachable_fn fn'))` (fn th =>
    first_x_assum (mp_tac o Q.SPEC `i`) >> simp_tac bool_ss [th]) >>
  disch_then (qx_choose_then `bb` (qx_choose_then `a` strip_assume_tac)) >>
  qpat_x_assum `MEM j (fn_insts (reachable_fn fn))`
    (strip_assume_tac o REWRITE_RULE [MEM_reachable_fn_insts]) >>
  `MEM (Var v) a.inst_operands` by metis_tac[reachable_inst_fields] >>
  rename1 `j = reachable_inst fn b.bb_label d` >>
  `MEM d (fn_insts fn) /\ MEM v d.inst_outputs` by metis_tac[reachable_inst_fields,MEM_fn_insts] >>
  `MEM d (fn_insts fn')` by metis_tac[ru_function_operand_defs] >>
  metis_tac[]
QED


Theorem ru_retpc_shape[local]:
  fn' = remove_unused_function_with preserve fn /\ wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  retpc_shape_ok fn ==> retpc_shape_ok fn'
Proof
  strip_tac >> drule_all ru_view_writer_closed >> strip_tac >>
  `!x. retpc_var (reachable_fn fn) x /\
    (?i. MEM i (fn_insts (reachable_fn fn')) /\ MEM (Var x) i.inst_operands) ==>
    retpc_var (reachable_fn fn') x` by
    (simp[retpc_var_def,PULL_EXISTS] >> rpt strip_tac >> irule ru_copy_phi_writer_closed >>
     qexists_tac `reachable_fn fn` >> metis_tac[]) >>
  `!x. retpc_var fn x /\
    (?i. MEM i (fn_insts fn') /\ MEM (Var x) i.inst_operands) ==> retpc_var fn' x` by
    (simp[retpc_var_def,PULL_EXISTS] >> rpt strip_tac >> irule ru_copy_phi_writer_closed >>
     qexists_tac `fn` >> metis_tac[ru_function_operand_defs]) >>
  `!x. retpc_var (reachable_fn fn') x ==> retpc_var (reachable_fn fn) x` by
    (simp[retpc_var_def] >> metis_tac[copy_phi_var_mono]) >>
  qpat_x_assum `retpc_shape_ok fn` (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
  PURE_REWRITE_TAC [retpc_shape_ok_def] >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (qpat_assum `!inst. _ ==> ?front x. _` (qspec_then `inst` mp_tac) >>
      impl_tac >- metis_tac[] >> strip_tac >>
      qexistsl_tac [`front`,`x`] >> metis_tac[MEM_APPEND,MEM]) 
  >- metis_tac[]
  >- (qpat_assum `!inst x. _ ==> inst.inst_opcode = RETPC_PARAM \/ _`
       (qspecl_then [`inst`,`x`] mp_tac) >>
      impl_tac >- metis_tac[ru_function_inst_members,ru_retpc_var_back] >>
      strip_tac >> asm_rewrite_tac[] >> metis_tac[MEM]) >>
  metis_tac[ru_function_inst_members,ru_retpc_var_back]
QED


Theorem ru_first_block[local]:
  fn' = remove_unused_function_with preserve fn /\ wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  first_block_no_preds fn /\ first_block_no_phi fn ==>
  first_block_no_preds fn' /\ first_block_no_phi fn'
Proof
  strip_tac >> drule_all ru_function_wf >> strip_tac >>
  `fn_cfg_edge fn' = fn_cfg_edge fn /\ fn_entry_label fn' = fn_entry_label fn` by
    metis_tac[ru_function_cfg,ru_function_entry_label] >>
  `fn.fn_blocks <> [] /\ fn'.fn_blocks <> []` by fs[wf_function_def,fn_has_entry_def] >>
  `(HD fn'.fn_blocks).bb_label = (HD fn.fn_blocks).bb_label` by
    (qpat_assum `fn_entry_label fn' = fn_entry_label fn` mp_tac >>
     simp_tac (srw_ss()) [fn_entry_label_def,entry_block_def,NULL_EQ] >>
     qpat_assum `fn.fn_blocks <> []` (fn th => REWRITE_TAC [th]) >>
     qpat_assum `fn'.fn_blocks <> []` (fn th => REWRITE_TAC [th]) >> simp[]) >>
  conj_tac
  >- (fs[first_block_no_preds_def,EVERY_MEM] >> rpt strip_tac >>
      `fn_cfg_edge fn' bb.bb_label (HD fn'.fn_blocks).bb_label` by metis_tac[fn_cfg_edge_def] >>
      metis_tac[fn_cfg_edge_def]) >>
  drule ru_function_blocks >> strip_tac >>
  Cases_on `fn.fn_blocks` >> Cases_on `fn'.fn_blocks` >>
  fs[first_block_no_phi_def,EVERY_MEM] >> metis_tac[sublist_mem]
QED

Theorem ru_context_names[local]:
  ctx_fn_names (remove_unused_context_with preserve C) = ctx_fn_names C
Proof
  simp[ctx_fn_names_def,remove_unused_context_with_def,MAP_MAP_o,combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[] >> rpt strip_tac >>
  mp_tac (Q.INST [`fn'` |-> `remove_unused_function_with preserve x`,`fn` |-> `x`] (cj 1 ru_function_blocks)) >>
  simp_tac (srw_ss()) [] >>
  disch_then (mp_tac o Q.AP_TERM `\f. f.fn_name`) >> simp[]
QED

Theorem ru_context_ids[local]:
  ctx_inst_ids_distinct C ==> ctx_inst_ids_distinct (remove_unused_context_with preserve C)
Proof
  simp[ctx_inst_ids_distinct_def,GSYM fn_insts_blocks_map_id,GSYM fn_insts_def,
       remove_unused_context_with_def,MAP_MAP_o,combinTheory.o_DEF] >>
  `sublist (FLAT (MAP (\fn. MAP (\i. i.inst_id) (fn_insts (remove_unused_function_with preserve fn))) C.ctx_functions))
     (FLAT (MAP (\fn. MAP (\i. i.inst_id) (fn_insts fn)) C.ctx_functions))` suffices_by metis_tac[sublist_ALL_DISTINCT] >>
  qspec_tac (`C.ctx_functions`,`fs`) >>
  Induct >> simp[sublist_refl] >> rpt strip_tac >>
  irule sublist_append_pair >> simp[] >> metis_tac[MAP_SUBLIST,ru_function_insts_sublist]
QED

Theorem ru_fn_shape[local]:
  Ck = remove_unused_context_with preserve C /\
  fn' = remove_unused_function_with preserve fn /\
  o1_fn_shape_at ShapeO2 C fn /\ wf_ssa fn ==>
  o1_fn_shape_at ShapeO2 Ck fn' /\ wf_ssa fn'
Proof
  strip_tac >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_at_def] >>
  drule_all ru_function_wf >> strip_tac >>
  `!i. MEM i (fn_insts fn') ==> MEM i (fn_insts fn)` by metis_tac[ru_function_inst_members] >>
  `!bb'. MEM bb' fn'.fn_blocks ==> ?bb. MEM bb fn.fn_blocks /\ bb'.bb_label = bb.bb_label` by
    (drule ru_function_blocks >> strip_tac >> rpt strip_tac >>
     drule_all LIST_REL_MEM_IMP_R >> disch_then (strip_assume_tac o BETA_RULE) >>
     qexists_tac `x` >> simp[] >>
     qpat_assum `bb' = x with bb_instructions := _` (mp_tac o Q.AP_TERM `\b. b.bb_label`) >> simp[]) >>
  `fn'.fn_name = fn.fn_name` by
    (drule (cj 1 ru_function_blocks) >> disch_then (mp_tac o Q.AP_TERM `\f. f.fn_name`) >> simp[]) >>
  `Ck.ctx_entry = C.ctx_entry /\ ctx_fn_names Ck = ctx_fn_names C /\
    fn_labels fn' = fn_labels fn /\ fn_entry_label fn' = fn_entry_label fn` by
    (conj_tac >- fs[remove_unused_context_with_def] >>
     metis_tac[ru_context_names,ru_function_labels,ru_function_entry_label]) >>
  `first_block_no_preds fn' /\ first_block_no_phi fn'` by
    metis_tac[ru_first_block,o1_fn_shape_at_def] >>
  `!x. gas_var fn' x ==> gas_var fn x` by
    (simp[gas_var_def] >> metis_tac[copy_phi_var_mono]) >>
  `!x. retpc_var fn' x ==> retpc_var fn x` by metis_tac[ru_retpc_var_back] >>
  `retpc_shape_ok fn'` by metis_tac[ru_retpc_shape,o1_fn_shape_at_def,o2UnitShapeDefsTheory.fn_shape_ok_at_def] >>
  fs[o1_fn_shape_at_def,o2UnitShapeDefsTheory.fn_shape_ok_at_def,EVERY_MEM,opaque_use_ok_def,fn_invoke_ok_def,
    fn_label_refs_ok_at_def,no_dret_def,entry_fn_no_return_def,entry_fn_no_params_def] >>
  metis_tac[]
QED

Theorem ru_context_shape:
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\ o1_ctx_shape_at ShapeO2 C /\
  Ck = remove_unused_context_with preserve C ==>
  o1_ctx_shape_at ShapeO2 Ck /\ EVERY (\fn. wf_ssa fn) Ck.ctx_functions
Proof
  strip_tac >>
  `ctx_wf C /\ ctx_inst_ids_distinct C /\ EVERY (o1_fn_shape_at ShapeO2 C) C.ctx_functions` by
    fs[o1_ctx_shape_at_def] >>
  `ctx_fn_names Ck = ctx_fn_names C` by metis_tac[ru_context_names] >>
  `Ck.ctx_entry = C.ctx_entry` by fs[remove_unused_context_with_def] >>
  `ctx_wf Ck` by
    (qpat_assum `ctx_wf C` mp_tac >> PURE_REWRITE_TAC [ctx_wf_def,ctx_has_entry_def,ctx_distinct_fn_names_def] >>
     asm_rewrite_tac[]) >>
  `ctx_inst_ids_distinct Ck` by metis_tac[ru_context_ids] >>
  `!fn'. MEM fn' Ck.ctx_functions ==> o1_fn_shape_at ShapeO2 Ck fn' /\ wf_ssa fn'` by
    (rpt strip_tac >>
     `?fn. MEM fn C.ctx_functions /\ fn' = remove_unused_function_with preserve fn` by
       (qpat_x_assum `MEM fn' Ck.ctx_functions` mp_tac >> simp[remove_unused_context_with_def,MEM_MAP] >> metis_tac[]) >>
     metis_tac[ru_fn_shape,EVERY_MEM]) >>
  PURE_REWRITE_TAC [o1_ctx_shape_at_def,EVERY_MEM] >> metis_tac[]
QED

Theorem ru_keep_half_shape:
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\ o1_ctx_shape_at ShapeO2 C /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C ==>
  o1_ctx_shape_at ShapeO2 Ck /\ EVERY (\fn. wf_ssa fn) Ck.ctx_functions
Proof
  metis_tac[ru_context_shape]
QED

Theorem ru_keep_operand_defs_kept:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ all_reachable fn /\
  MEM i (fn_insts (remove_unused_function_with remove_unused_keep_alloca_op fn)) /\
  MEM (Var v) i.inst_operands /\ MEM d (fn_insts fn) /\ MEM v d.inst_outputs ==>
  MEM d (fn_insts (remove_unused_function_with remove_unused_keep_alloca_op fn))
Proof
  metis_tac[ru_function_operand_defs]
QED

Theorem ru_pointer_subset:
  FINITE roots /\ (!i. MEM i (fn_insts g) ==> MEM i (fn_insts f)) ==>
  pointer_derived_vars g roots SUBSET pointer_derived_vars f roots
Proof
  strip_tac >> irule pointer_derived_vars_least >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> irule pointer_derived_vars_edge >> metis_tac[]) >>
  simp[SUBSET_DEF] >> metis_tac[roots_in_pointer_derived_vars]
QED

Theorem ru_pointer_used[local]:
  FINITE roots /\
  (!i j v. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands /\
    MEM j (fn_insts f) /\ MEM v j.inst_outputs ==> MEM j (fn_insts g)) ==>
  !v. v IN pointer_derived_vars f roots /\
    (?i. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands) ==>
    v IN pointer_derived_vars g roots
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn` |-> `f`, `X` |->
    `\v. (?i. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands) ==>
       v IN pointer_derived_vars g roots`] pointer_derived_vars_induction) >>
  simp_tac bool_ss [BETA_THM] >>
  impl_tac >- (rpt conj_tac >- first_assum ACCEPT_TAC >>
    rpt strip_tac >- metis_tac[roots_in_pointer_derived_vars] >>
    metis_tac[pointer_derived_vars_edge]) >>
  metis_tac[]
QED

Theorem ru_obs_subset:
  (!i. MEM i (fn_insts g) ==> MEM i (fn_insts f)) ==>
  fn_obs g SUBSET fn_obs f
Proof
  `!g v. fn_obs g v ==> !f.
    (!i. MEM i (fn_insts g) ==> MEM i (fn_insts f)) ==> fn_obs f v` suffices_by
    (simp[SUBSET_DEF,IN_DEF] >> metis_tac[]) >>
  ho_match_mp_tac fn_obs_ind >> rpt conj_tac >> rpt strip_tac >>
  metis_tac[fn_obs_rules]
QED

Theorem ru_pre_fmp_filter:
  pre_fmp_syntax_ok f /\ sublist (fn_insts g) (fn_insts f) /\
  (!i j v. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands /\
    MEM j (fn_insts f) /\ MEM v j.inst_outputs ==> MEM j (fn_insts g)) ==>
  pre_fmp_syntax_ok g
Proof
  strip_tac >> irule pre_fmp_syntax_ok_intro >> rpt strip_tac >>
  `MEM i (fn_insts f)` by metis_tac[sublist_mem] >>
  `i.inst_opcode = SETFMP` by metis_tac[pre_fmp_syntax_ok_opcode] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >> simp[] >>
  qexists_tac `alloc` >> simp[] >>
  `MEM alloc (fn_insts f) /\ MEM v alloc.inst_outputs` by
    (qpat_x_assum `FILTER _ (fn_insts f) = [alloc]`
      (mp_tac o Q.AP_TERM `MEM alloc`) >> simp[MEM_FILTER]) >>
  `MEM alloc (fn_insts g)` by metis_tac[MEM] >>
  `LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts g)) <=
   LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts f))` by
    (irule ru_filter_count >> simp[]) >>
  `LENGTH (FILTER (\d. MEM v d.inst_outputs) (fn_insts g)) <= 1` by
    (qpat_assum `LENGTH _ <= LENGTH _` mp_tac >>
     qpat_assum `FILTER _ (fn_insts f) = [alloc]` (fn th => PURE_REWRITE_TAC [th]) >> simp[]) >>
  `MEM alloc (FILTER (\d. MEM v d.inst_outputs) (fn_insts g))` by simp[MEM_FILTER] >>
  Cases_on `FILTER (\d. MEM v d.inst_outputs) (fn_insts g)` >> gvs[] >>
  Cases_on `t` >> gvs[]
QED

Theorem ru_ptr_use_filter:
  ptr_use_o2_ok P A i /\ B SUBSET A /\
  (!v. MEM (Var v) i.inst_operands /\ v IN A ==> v IN B) ==>
  ptr_use_o2_ok P B i
Proof
  strip_tac >> fs[ptr_use_o2_ok_def,SUBSET_DEF] >> conj_tac
  >- metis_tac[] >>
  rpt strip_tac >- metis_tac[] >>
  `v IN A` by metis_tac[] >>
  `!u w. i.inst_operands = [Var u; Var w] ==> u NOTIN A \/ w NOTIN A` by
    (rpt gen_tac >> strip_tac >> CCONTR_TAC >> gvs[] >> metis_tac[MEM]) >>
  metis_tac[]
QED

Theorem ru_ptr_filter[local]:
  o2_ptr_ok P f /\ sublist (fn_insts g) (fn_insts f) /\
  ptr_roots P g = ptr_roots P f /\ alloca_roots g = alloca_roots f /\
  g.fn_forced_alloc_positions = f.fn_forced_alloc_positions /\
  (!i j v. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands /\
    MEM j (fn_insts f) /\ MEM v j.inst_outputs ==> MEM j (fn_insts g)) ==>
  o2_ptr_ok P g
Proof
  strip_tac >>
  `!i. MEM i (fn_insts g) ==> MEM i (fn_insts f)` by metis_tac[sublist_mem] >>
  `!roots. FINITE roots ==> pointer_derived_vars g roots SUBSET pointer_derived_vars f roots` by
    metis_tac[ru_pointer_subset] >>
  `fn_pv P g SUBSET fn_pv P f` by
    (simp[fn_pv_def] >> metis_tac[FINITE_ptr_roots]) >>
  `!i v. MEM i (fn_insts g) /\ MEM (Var v) i.inst_operands /\ v IN fn_pv P f ==>
    v IN fn_pv P g` by
    (simp[fn_pv_def] >>
     mp_tac (Q.INST [`roots` |-> `ptr_roots P f`,`f` |-> `f`,`g` |-> `g`] ru_pointer_used) >>
     simp[FINITE_ptr_roots] >> metis_tac[]) >>
  `fn_obs g SUBSET fn_obs f` by metis_tac[ru_obs_subset] >>
  `!bb i. MEM bb g.fn_blocks /\ MEM i bb.bb_instructions ==>
     MEM i (fn_insts g) /\ ?b. MEM b f.fn_blocks /\ MEM i b.bb_instructions` by
    metis_tac[MEM_fn_insts,fn_insts_def,MEM_fn_insts_blocks_iff] >>
  qpat_x_assum `o2_ptr_ok P f` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
  simp_tac bool_ss [o2_ptr_ok_def] >> rpt conj_tac
  >- metis_tac[]
  >- (gen_tac >> strip_tac >>
      qpat_assum `!inst. MEM inst (fn_insts f) ==> _` (qspec_then `inst` mp_tac) >>
      impl_tac >- metis_tac[] >>
      disch_then (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) >> simp[]
      >- metis_tac[ru_pre_fmp_filter] >>
      conj_tac >- (fs[SUBSET_DEF] >> metis_tac[]) >>
      irule ru_ptr_use_filter >> qexists_tac `fn_pv P f` >> simp[] >> metis_tac[])
  >- (qpat_x_assum `affine_pointer_ops f _` mp_tac >>
      simp[affine_pointer_ops_def,GSYM fn_pv_def] >>
      fs[SUBSET_DEF] >> metis_tac[])
  >- (qpat_x_assum `phi_ptr_ok P f` mp_tac >>
      simp[phi_ptr_ok_def] >> fs[SUBSET_DEF] >> metis_tac[]) >>
  rpt strip_tac >>
  `FINITE (alloca_roots f) /\ FINITE (ptr_roots P f DIFF alloca_roots f)` by
    simp[FINITE_alloca_roots,FINITE_ptr_roots] >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem ru_view_sublist[local]:
  fn' = remove_unused_function_with preserve fn /\ wf_function fn /\
  fn_inst_wf fn /\ wf_ssa fn ==>
  sublist (fn_insts (reachable_fn fn')) (fn_insts (reachable_fn fn))
Proof
  strip_tac >>
  `fn_reachable fn' = fn_reachable fn /\ fn_labels fn' = fn_labels fn /\ fn_cfg_edge fn' = fn_cfg_edge fn` by
    metis_tac[ru_function_reachable,ru_function_labels,ru_function_cfg] >>
  `!l. reachable_inst fn' l = reachable_inst fn l` by
    simp[FUN_EQ_THM,reachable_inst_def,reachable_preds_def,GSYM fn_labels_def] >>
  `fn'.fn_blocks = MAP (\bb. bb with bb_instructions :=
      FILTER (\i. MEM i (fn_insts fn')) bb.bb_instructions) fn.fn_blocks` by
    (drule_all ru_function_filter_eq >> disch_then (mp_tac o Q.AP_TERM `\f. f.fn_blocks`) >> simp_tac (srw_ss()) []) >>
  simp_tac (srw_ss()) [reachable_fn_def,fn_insts_def] >>
  qpat_assum `fn'.fn_blocks = MAP _ _` (fn th => ONCE_REWRITE_TAC [th]) >>
  qpat_assum `fn_reachable fn' = fn_reachable fn` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `!l. reachable_inst fn' l = reachable_inst fn l` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `fn' = remove_unused_function_with preserve fn` (fn th => PURE_REWRITE_TAC [th]) >>
  qspec_tac (`fn.fn_blocks`,`bbs`) >> Induct >> simp[sublist_refl,fn_insts_blocks_def] >>
  rpt strip_tac >> Cases_on `fn_reachable fn h.bb_label` >>
  pop_assum (fn th => simp_tac (srw_ss()) [th,fn_insts_blocks_def])
  >- (irule sublist_append_pair >> conj_tac >>
      FIRST [first_assum ACCEPT_TAC, irule MAP_SUBLIST >> simp[FILTER_sublist]]) >>
  first_assum ACCEPT_TAC
QED

Theorem ru_root_members[local]:
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn ==>
  (!i. i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/ i.inst_opcode = PARAM ==>
     (MEM i (fn_insts fn') <=> MEM i (fn_insts fn))) /\
  (!i. i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/ i.inst_opcode = PARAM ==>
     (MEM i (fn_insts (reachable_fn fn')) <=> MEM i (fn_insts (reachable_fn fn))))
Proof
  strip_tac >>
  `!i. MEM i (fn_insts fn) /\
    (i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/ i.inst_opcode = PARAM) ==>
    MEM i (fn_insts fn')` by
    (rpt strip_tac >> qpat_assum `fn' = _` (fn th => mp_tac (MATCH_MP ru_function_inst_members th)) >>
     simp[remove_unused_keep_alloca_op_def,removeUnusedDefsTheory.remove_unused_must_preserve_op_def,
       is_removable_def,is_volatile_def] >> metis_tac[]) >>
  conj_tac >- metis_tac[ru_function_inst_members] >>
  drule_all ru_reachable_view >> strip_tac >>
  gen_tac >> disch_then ASSUME_TAC >> eq_tac >> strip_tac
  >- metis_tac[ru_view_writer_closed] >>
  qpat_x_assum `MEM i (fn_insts (reachable_fn fn))`
    (strip_assume_tac o REWRITE_RULE [MEM_reachable_fn_insts]) >>
  rename1 `i = reachable_inst fn bb.bb_label j` >>
  `j.inst_opcode = i.inst_opcode` by metis_tac[reachable_inst_fields] >>
  `j.inst_opcode <> PHI` by gvs[] >>
  `j = i` by metis_tac[reachable_inst_fields] >>
  `MEM i (fn_insts fn)` by metis_tac[MEM_fn_insts] >>
  metis_tac[]
QED

Theorem ru_root_equal[local]:
  g.fn_name = f.fn_name /\
  (!i. i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/ i.inst_opcode = PARAM ==>
     (MEM i (fn_insts g) <=> MEM i (fn_insts f))) ==>
  alloca_roots g = alloca_roots f /\ ptr_roots P g = ptr_roots P f
Proof
  strip_tac >>
  `alloca_roots g = alloca_roots f` by (simp[alloca_roots_def,EXTENSION] >> metis_tac[]) >>
  simp[ptr_roots_def,EXTENSION] >> metis_tac[]
QED

Theorem ru_fn_code_row[local]:
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\ pre_fmp_syntax_ok fn ==>
  o2_ptr_ok P fn' /\ o2_ptr_ok P (reachable_fn fn') /\ pre_fmp_syntax_ok fn' /\
  fn'.fn_eom = fn.fn_eom /\ fn'.fn_fmp_signature = fn.fn_fmp_signature
Proof
  strip_tac >>
  `fn'.fn_name = fn.fn_name /\ fn'.fn_forced_alloc_positions = fn.fn_forced_alloc_positions /\
   fn'.fn_eom = fn.fn_eom /\ fn'.fn_fmp_signature = fn.fn_fmp_signature` by
    (drule ru_function_blocks >> strip_tac >>
     qpat_assum `fn' = fn with fn_blocks := _` (fn th => ONCE_REWRITE_TAC [th]) >> simp[]) >>
  drule_all ru_root_members >> strip_tac >>
  `alloca_roots fn' = alloca_roots fn /\ ptr_roots P fn' = ptr_roots P fn` by
    metis_tac[ru_root_equal] >>
  `(reachable_fn fn').fn_name = (reachable_fn fn).fn_name /\
   (reachable_fn fn').fn_forced_alloc_positions = (reachable_fn fn).fn_forced_alloc_positions` by
    (simp_tac (srw_ss()) [reachable_fn_def] >> metis_tac[]) >>
  `alloca_roots (reachable_fn fn') = alloca_roots (reachable_fn fn) /\
   ptr_roots P (reachable_fn fn') = ptr_roots P (reachable_fn fn)` by
    metis_tac[ru_root_equal] >>
  `sublist (fn_insts fn') (fn_insts fn)` by metis_tac[ru_function_insts_sublist] >>
  `sublist (fn_insts (reachable_fn fn')) (fn_insts (reachable_fn fn))` by
    metis_tac[ru_view_sublist] >>
  `!i j v. MEM i (fn_insts fn') /\ MEM (Var v) i.inst_operands /\
    MEM j (fn_insts fn) /\ MEM v j.inst_outputs ==> MEM j (fn_insts fn')` by
    metis_tac[ru_function_operand_defs] >>
  drule_all ru_view_writer_closed >> strip_tac >>
  qpat_x_assum `fn' = remove_unused_function_with _ fn` kall_tac >>
  simp[] >> rpt conj_tac
  >- (irule ru_ptr_filter >> qexists_tac `fn` >> simp[] >> first_assum ACCEPT_TAC)
  >- (irule ru_ptr_filter >> qexists_tac `reachable_fn fn` >> simp[] >> first_assum ACCEPT_TAC) >>
  irule ru_pre_fmp_filter >> qexists_tac `fn` >> simp[] >> first_assum ACCEPT_TAC
QED

Theorem ru_keep_half_code_row:
  EVERY (\fn. wf_ssa fn) C.ctx_functions /\ o1_ctx_shape_at ShapeO2 C /\
  Ck = remove_unused_context_with remove_unused_keep_alloca_op C /\
  (?P. EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn))
             C.ctx_functions) /\
  reserved_intervals_wf C.ctx_global_reserved /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  fmp_free_ctx C /\ fixed_region_reserved lo C ==>
  (?P. EVERY (\fn. o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn))
             Ck.ctx_functions) /\
  reserved_intervals_wf Ck.ctx_global_reserved /\
  EVERY (\fn. fn.fn_eom = NONE) Ck.ctx_functions /\
  fmp_free_ctx Ck /\ fixed_region_reserved lo Ck
Proof
  strip_tac >>
  `!fn. MEM fn C.ctx_functions ==> wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by
    (fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM] >> metis_tac[]) >>
  `!fn. MEM fn C.ctx_functions ==>
    o2_ptr_ok P fn /\ o2_ptr_ok P (reachable_fn fn) /\ pre_fmp_syntax_ok fn` by
    fs[fmp_free_ctx_def,EVERY_MEM] >>
  `!fn. MEM fn C.ctx_functions ==>
    o2_ptr_ok P (remove_unused_function_with remove_unused_keep_alloca_op fn) /\
    o2_ptr_ok P (reachable_fn (remove_unused_function_with remove_unused_keep_alloca_op fn)) /\
    pre_fmp_syntax_ok (remove_unused_function_with remove_unused_keep_alloca_op fn) /\
    (remove_unused_function_with remove_unused_keep_alloca_op fn).fn_eom = fn.fn_eom /\
    (remove_unused_function_with remove_unused_keep_alloca_op fn).fn_fmp_signature = fn.fn_fmp_signature` by
    metis_tac[ru_fn_code_row] >>
  simp[remove_unused_context_with_def,fmp_free_ctx_def,fixed_region_reserved_def,EVERY_MAP] >>
  conj_tac >- (qexists_tac `P` >> fs[EVERY_MEM]) >>
  fs[fmp_free_ctx_def,fixed_region_reserved_def,EVERY_MEM] >> metis_tac[]
QED
