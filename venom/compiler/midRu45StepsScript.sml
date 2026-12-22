Theory midRu45Steps
Ancestors
  midRu45Invoke midRu45Padding midRu45Scope o2RunRemoveUnusedKeep
  o2RunAssignElim o2RunKeepBoundary o2Keep2Step o2RunAssignElimCarry
  o2RemoveUnusedKeepShape o2RemoveUnusedKeepOrder o1ContractSue o1PassLift
  o2MiddleStretchDefs o1PassContract o2PassContract venomPassDispatcher venomFnScheduleRunner
  removeUnusedDefs removeUnusedProofs passSharedDefs venomInstProps removeUnusedFnProofs removeUnusedStructProofs
  gasEvents gasCount gasOracleReplay gasEventPadding ctxLookupAgree
  dftRunRel venomWf venomWfProps venomInst venomState venomExecSemantics venomExecProofs
  venomFnInstsProofs venomInstIdsProps algebraicOptSupplyProofs singleUseExpansionSupplySim contextCodegenRel irSupply stateFrame stateEquiv
  list rich_list arithmetic finite_map pred_set

Theorem ru45_actual_pass:
  fn_pass_step rpolicy (CFP_Simple VP_RemoveUnusedVariables) observed sp fn out /\
  EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts fn) ==>
  out.fpo_function = remove_unused_function_with remove_unused_keep_alloca_op fn
Proof
  strip_tac >>
  `out.fpo_function = remove_unused_function fn` by
    gvs[fn_pass_step_def,execute_configured_fn_pass_def,fn_pass_output_def] >>
  simp[remove_unused_function_instance] >>
  irule remove_unused_function_with_cong >>
  fs[EVERY_MEM,remove_unused_keep_alloca_op_def]
QED

Theorem ru45_deleted_event:
  wf_function fn /\ fn.fn_name = g /\ MEM i (fn_insts fn) /\
  (!j. MEM j (fn_insts fn') ==> MEM j (fn_insts fn)) ==>
  ((FST (g,i.inst_id) = g /\ ~?j. MEM j (fn_insts fn') /\ j.inst_id = SND (g,i.inst_id)) <=>
   ~MEM i (fn_insts fn'))
Proof
  simp[] >> strip_tac >> EQ_TAC >> rpt strip_tac >> fs[] >>
  metis_tac[ao_fn_inst_id_injective,wf_function_def]
QED

Theorem ru45_deleted_total:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn_entry_state fn root /\ frame_reach C fn root i s /\
  MEM fn C.ctx_functions /\ ctx_labels_bound C s.vs_labels /\
  fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\ ~MEM i (fn_insts fn') ==>
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  (is_effect_free_op i.inst_opcode \/ i.inst_opcode = GAS) /\
  ?u. !fuel. step_inst fuel C i s = OK u
Proof
  strip_tac >> drule frame_reach_active >> strip_tac >>
  `MEM i (fn_insts fn)` by (fs[active_inst_def] >> metis_tac[MEM_fn_insts,EL_MEM]) >>
  `inst_wf i` by (fs[fn_inst_wf_def] >> metis_tac[fn_insts_mem_block]) >>
  mp_tac (Q.INST [`fn'` |-> `fn'`,`fn` |-> `fn`,`i` |-> `i`,`preserve` |-> `remove_unused_keep_alloca_op`] ru_deleted_opcode) >>
  impl_tac >- simp[remove_unused_keep_alloca_op_def,remove_unused_must_preserve_op_def] >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  simp[] >>
  `i.inst_opcode <> PHI` by
    (drule sue_frame_reach_defined >> strip_tac >> fs[sue_frame_defined_def,active_inst_def] >>
     metis_tac[sue_phi_suffix_nonphi,wf_function_bb_well_formed]) >>
  Cases_on `i.inst_opcode = GAS`
  >- (fs[inst_wf_def] >> simp[step_inst_non_invoke,step_inst_base_def,exec_gas_def] >>
      Cases_on `s.vs_gas_readings` >> Cases_on `i.inst_outputs` >> fs[LENGTH_EQ_NUM]) >>
  `is_effect_free_op i.inst_opcode` by metis_tac[] >>
  `~is_pseudo i.inst_opcode /\ i.inst_opcode <> CODECOPY` by
    (qpat_assum `is_effect_free_op i.inst_opcode` mp_tac >>
     Cases_on `i.inst_opcode` >> simp[NoAsms,is_pseudo_def,is_effect_free_op_def] >>
     metis_tac[ru_function_inst_members,is_removable_def,is_volatile_def]) >>
  `!op. MEM op i.inst_operands ==> eval_operand op s <> NONE` by
    (rpt strip_tac >> Cases_on `op` >> fs[eval_operand_def,lookup_var_def,FLOOKUP_DEF] >>
     metis_tac[sue_frame_reach_operand_defined,ctx_labels_bound_def]) >>
  simp[step_inst_non_invoke] >>
  irule effect_free_step_inst_base_ok >> simp[]
QED

Theorem ru45_kept_step:
  ctx_agree R C D /\ inst_calls_within R i /\
  MEM i (fn_insts fn) /\ MEM i (fn_insts fn') /\
  keep2_state_agrees fn fn' s t /\
  EVERY (\e. ~del e) (gas_events_step fuel C fn.fn_name i s) /\
  gas_event_pad del (gas_events_step fuel C fn.fn_name i s ++ rest)
    s.vs_gas_readings t.vs_gas_readings ==>
  gas_events_step fuel D fn.fn_name i t = gas_events_step fuel C fn.fn_name i s /\
  keep2_result_rel fn fn' (step_inst fuel C i s) (step_inst fuel D i t) /\
  lift_result
    (\u v. gas_event_pad del rest u.vs_gas_readings v.vs_gas_readings)
    (\u v. gas_event_pad del rest u.vs_gas_readings v.vs_gas_readings)
    (\u v. gas_event_pad del rest u.vs_gas_readings v.vs_gas_readings)
    (step_inst fuel C i s) (step_inst fuel D i t)
Proof
  strip_tac >>
  qabbrev_tac `es = gas_events_step fuel C fn.fn_name i s` >>
  `gas_prefix (LENGTH es) s.vs_gas_readings = gas_prefix (LENGTH es) t.vs_gas_readings /\
   gas_event_pad del rest (DROP (LENGTH es) s.vs_gas_readings) (DROP (LENGTH es) t.vs_gas_readings)` by
    (fs[gas_event_pad_append,gas_event_pad_kept_prefix,FILTER_EQ_ID] >>
     metis_tac[FILTER_EQ_ID,gas_event_pad_kept_prefix]) >>
  qabbrev_tac `sa = s with vs_gas_readings := t.vs_gas_readings` >>
  `keep2_state_agrees fn fn' sa t /\ sa.vs_gas_readings = t.vs_gas_readings` by
    fs[Abbr`sa`,keep2_state_agrees_def] >>
  `gas_events_step fuel C fn.fn_name i sa = es /\
   lift_result
     (\u v. v = u with vs_gas_readings := DROP (LENGTH es) t.vs_gas_readings)
     (\u v. v = u with vs_gas_readings := DROP (LENGTH es) t.vs_gas_readings)
     (\u v. v = u with vs_gas_readings := DROP (LENGTH es) t.vs_gas_readings)
     (step_inst fuel C i s) (step_inst fuel C i sa)` by
    (simp[Abbr`sa`,Abbr`es`] >> irule gas_step_prefix_result >> metis_tac[]) >>
  `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn) /\ MEM v (fn_ir_vars fn')` by
    (simp[fn_ir_vars_member] >> metis_tac[fn_insts_mem_block,operand_var_in_inst_uses]) >>
  `gas_events_step fuel C fn.fn_name i sa = gas_events_step fuel C fn.fn_name i t` by
    (Cases_on `i.inst_opcode = INVOKE` >- (irule keep2_invoke_events >> simp[] >> qexistsl_tac [`fn`,`fn'`] >> simp[]) >>
     simp[Abbr`es`,gas_events_step_def]) >>
  `gas_events_step fuel D fn.fn_name i t = es` by metis_tac[cj 1 gas_events_defs_ctx_agree] >>
  `step_inst fuel D i t = step_inst fuel C i t` by metis_tac[cj 1 run_defs_ctx_agree] >>
  `keep2_result_rel fn fn' (step_inst fuel C i sa) (step_inst fuel C i t)` by
    (irule keep2_idx_result >> irule keep2_step_result >> metis_tac[]) >>
  `gas_count_suffix (LENGTH es) s (step_inst fuel C i s)` by
    metis_tac[cj 1 gas_count_suffix,cj 1 gas_events_length] >>
  `gas_count_suffix (LENGTH es) t (step_inst fuel C i t)` by
    metis_tac[cj 1 gas_count_suffix,cj 1 gas_events_length] >>
  simp[] >> Cases_on `step_inst fuel C i s` >> Cases_on `step_inst fuel C i sa` >>
  gvs[lift_result_def] >> Cases_on `step_inst fuel C i t` >>
  gvs[lift_result_def,keep2_result_rel_def,gas_count_suffix_def] >>
  gvs[keep2_state_agrees_def]
QED

Theorem ru45_kept_events:
  wf_function fn /\ fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  ctx_agree R C C /\ fn_calls_within R fn /\ ~R fn.fn_name /\
  MEM i (fn_insts fn) /\ MEM i (fn_insts fn') /\
  del = (\e. FST e = fn.fn_name /\ ~?j. MEM j (fn_insts fn') /\ j.inst_id = SND e) ==>
  EVERY (\e. ~del e) (gas_events_step fuel C fn.fn_name i s)
Proof
  strip_tac >> Cases_on `i.inst_opcode = GAS` >- (fs[gas_events_step_def] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = INVOKE` >-
    (`inst_calls_within R i` by fs[fn_calls_within_def,EVERY_MEM] >>
     `EVERY (\e. R (FST e)) (gas_events_step fuel C fn.fn_name i s)` by
       (irule (cj 1 gas_events_closed_scope) >> simp[] >> metis_tac[]) >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  simp[gas_events_step_def]
QED

Theorem ru45_deleted_events:
  wf_function fn /\ fn' = remove_unused_function_with remove_unused_keep_alloca_op fn /\
  MEM i (fn_insts fn) /\ ~MEM i (fn_insts fn') /\ i.inst_opcode <> INVOKE /\
  del = (\e. FST e = fn.fn_name /\ ~?j. MEM j (fn_insts fn') /\ j.inst_id = SND e) ==>
  FILTER (\e. ~del e) (gas_events_step fuel C fn.fn_name i s) = []
Proof
  strip_tac >>
  `!j. MEM j (fn_insts fn') ==> MEM j (fn_insts fn)` by metis_tac[ru_function_inst_members] >>
  `del (fn.fn_name,i.inst_id)` by
    (fs[] >> metis_tac[ao_fn_inst_id_injective,wf_function_def]) >>
  Cases_on `i.inst_opcode = GAS` >> gvs[gas_events_step_def] >> metis_tac[]
QED
