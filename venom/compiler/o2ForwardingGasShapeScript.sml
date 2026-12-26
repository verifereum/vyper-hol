Theory o2ForwardingGasShape
Ancestors
  unitShapeDefs venomInst venomWf venomWfProps venomInstIdsProps
  invokeCopyFwdRetpc invokeCopyFwdOperandEdits
  internalReturnCopyFwdDefs readonlyInvokeCopyFwdPlan passSharedDefs list rich_list

val gas_origin = ``\old new.
  MEM new.inst_opcode [GAS; ASSIGN; PHI] ==>
  new.inst_opcode = old.inst_opcode /\ new.inst_outputs = old.inst_outputs /\
  (new.inst_opcode <> GAS ==> new = old)``

Triviality gas_var_from_origins:
  !g v. gas_var g v ==> !f.
  (!new. MEM new (fn_insts g) ==>
    ?old. MEM old (fn_insts f) /\ ^gas_origin old new) ==>
  gas_var f v
Proof
  simp[gas_var_def] >> Induct_on `copy_phi_var` >> BETA_TAC >>
  rpt strip_tac >>
  qpat_assum `!new. MEM new (fn_insts _) ==> _` (qspec_then `inst` (fn th =>
    qpat_assum `MEM inst (fn_insts g)` (strip_assume_tac o MATCH_MP th))) >>
  gvs[]
  >- (irule copy_phi_var_seed >> qexists_tac `old` >> simp[]) >>
  `copy_phi_var GAS f v'` by
    (qpat_x_assum `!f'. _ ==> copy_phi_var GAS f' _` (qspec_then `f` mp_tac) >> simp[])
  >- (irule copy_phi_var_assign >> qexistsl_tac [`inst`, `v'`] >> simp[]) >>
  irule copy_phi_var_phi >> qexistsl_tac [`inst`, `v'`] >> simp[]
QED

Theorem forwarding_replace_block_gas:
  f.fn_blocks = pre ++ [bb] ++ post /\
  g = f with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post /\
  LIST_REL ^gas_origin bb.bb_instructions xs ==>
  !v. gas_var g v ==> gas_var f v
Proof
  BETA_TAC >> strip_tac >> gen_tac >> disch_tac >>
  mp_tac (BETA_RULE (Q.SPECL [`g`, `v`] gas_var_from_origins)) >>
  qpat_assum `gas_var g v` (fn th =>
    disch_then (qspec_then `f` mp_tac o (fn rule => MATCH_MP rule th))) >>
  disch_then irule >>
  gen_tac >> disch_tac >> rename1 `MEM new (fn_insts _)` >>
  `MEM new (fn_insts f) \/ MEM new xs` by
    (gvs[fn_insts_def, fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND, MEM_APPEND] >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >- (qexists_tac `new` >> simp[]) >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
  rename1 `MEM old bb.bb_instructions` >>
  qexists_tac `old` >> gvs[fn_insts_def, fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND, MEM_APPEND] >>
  first_assum ACCEPT_TAC
QED

Theorem ircf_gas_block_edit:
  wf_function f /\ fn_inst_wf f /\ MEM bb f.fn_blocks /\
  ctx.icf_dfg = dfg_build_function f /\
  ircf_try_forward ctx bb k = SOME xs ==>
  LIST_REL ^gas_origin bb.bb_instructions xs
Proof
  BETA_TAC >> strip_tac >>
  drule_then strip_assume_tac ircf_try_forward_prefix_and_copy >>
  `bb_well_formed bb /\ fn_inst_ids_distinct f` by metis_tac[wf_function_def] >>
  simp[LIST_REL_EL_EQN] >> gen_tac >> disch_tac >>
  rename1 `n < LENGTH bb.bb_instructions` >>
  Cases_on `n = k` >- gvs[mk_nop_inst_def] >>
  drule_then (qspec_then `n` strip_assume_tac) ircf_try_forward_inst_fields >>
  simp[] >> strip_tac >> simp[]
  >- (mp_tac (Q.INST [`j` |-> `n`] ircf_edit_assign_unchanged) >>
      simp[] >> metis_tac[]) >>
  drule_all_then strip_assume_tac ircf_forwarded_operands >> metis_tac[]
QED

Theorem ricf_gas_block_edit:
  wf_function f /\ MEM bb f.fn_blocks /\
  edit.rfe_ctx.icf_dfg = dfg_build_function f /\ ricf_event_ok edit bb ==>
  LIST_REL ^gas_origin bb.bb_instructions (ricf_event_apply edit bb).bb_instructions
Proof
  BETA_TAC >> strip_tac >>
  `ricf_block_edit bb (ricf_event_apply edit bb)` by
    (irule ricf_event_block_edit >> simp[] >>
     mp_tac (Q.INST [`old` |-> `bb`, `cur` |-> `bb`, `fn` |-> `f`, `e` |-> `edit`]
       ricf_event_current_sites) >>
     fs[wf_function_def, fn_inst_ids_distinct_all_distinct]) >>
  fs[ricf_block_edit_def] >> irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[ricf_inst_edit_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `x.inst_opcode = MCOPY` >> Cases_on `x.inst_opcode = INVOKE` >> gvs[]
QED
