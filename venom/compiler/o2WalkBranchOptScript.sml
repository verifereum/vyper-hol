Theory o2WalkBranchOpt
Ancestors
  o2WalkBranchOptBlocks branchOptCarries branchOptDefs o2WalkCertIntro o2WalkCert
  o2WalkSsaOutputs o1ContractMakeSsaPtrOk o2WalkRetpcFrame o2FnRowCheck
  o2WalkBlockCfg o1PassContract o2PassContract o2UnitShapeDefs unitShapeDefs
  venomPassDispatcher venomFnScheduleRunner venomFnScheduleRunnerProps
  irSupply irSupplyFreshProps venomInst venomWf venomFnInstsProofs cfgWf icfOutputsSingle
  livenessDefs unitLabelMapIdentity fmpStepBridge list rich_list pair pred_set

Overload bo_edited[local] =
  ``\fn j. MEM j.inst_opcode [ISZERO; JNZ] /\
    (!x. retpc_var fn x ==> ~MEM x j.inst_outputs /\ ~MEM (Var x) j.inst_operands) /\
    (!x. MEM x (inst_ir_vars j) ==> MEM x (fn_ir_vars fn) \/ isPREFIX "formal_var_" x)``

Overload bo_block_rel[local] =
  ``\fn b dst. dst.bb_label = b.bb_label /\ bb_well_formed dst /\
    set (bb_succs dst) = set (bb_succs b) /\
    (!i. MEM i b.bb_instructions /\ i.inst_opcode <> JNZ ==> MEM i dst.bb_instructions) /\
    (!j. MEM j dst.bb_instructions ==> MEM j b.bb_instructions \/ bo_edited fn j)``

Overload bo_block_ids[local] =
  ``\b. MAP (\i. i.inst_id) b.bb_instructions``

Theorem bo_walk_blocks[local]:
  !bs s bs' t.
    fn_inst_wf fn /\ retpc_shape_ok fn /\ opaque_use_ok fn /\
    EVERY (walk_cert_inst ShapeO2 ctx fn reserved) (fn_insts fn) /\
    EVERY (\b. MEM b fn.fn_blocks /\ bb_well_formed b) bs /\
    ALL_DISTINCT (FLAT (MAP bo_block_ids bs)) /\
    ir_supply_inst_ok s /\ ir_supply_extends reserved s /\ ir_supply_covers_fn s fn /\
    branch_opt_blocks_supply (dfg_build_function fn) live_at s bs = (bs',t) ==>
    ir_supply_inst_ok t /\ ir_supply_extends s t /\
    LIST_REL (bo_block_rel fn) bs bs' /\
    ALL_DISTINCT (FLAT (MAP bo_block_ids bs')) /\
    EVERY (\b. EVERY (walk_cert_inst ShapeO2 ctx fn reserved) b.bb_instructions) bs' /\
    (!id. MEM id (FLAT (MAP bo_block_ids bs')) ==>
       MEM id (FLAT (MAP bo_block_ids bs)) \/ s.irs_next_inst <= id /\ id < t.irs_next_inst)
Proof
  Induct >- simp[branch_opt_blocks_supply_def, ir_supply_extends_refl] >>
  simp_tac (srw_ss()) [Once branch_opt_blocks_supply_def, ALL_DISTINCT_APPEND, Excl "isPREFIX"] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `branch_opt_block_supply (dfg_build_function fn) live_at s h` >>
  rename1 `branch_opt_block_supply _ _ _ _ = (b,u)` >>
  Cases_on `branch_opt_blocks_supply (dfg_build_function fn) live_at u bs` >>
  rename1 `branch_opt_blocks_supply _ _ _ _ = (c,w)` >>
  gvs[Excl "isPREFIX"] >>
  drule_all_then strip_assume_tac (BETA_RULE bo_walk_block_cases) >>
  first_x_assum (qspecl_then [`u`, `c`, `t`] mp_tac) >> simp[Excl "isPREFIX"] >>
  strip_tac >>
  `s.irs_next_inst <= u.irs_next_inst /\ u.irs_next_inst <= t.irs_next_inst` by
    fs[ir_supply_extends_def] >>
  `!id. MEM id (FLAT (MAP bo_block_ids (h::bs))) ==> id < s.irs_next_inst` by
    (fs[ir_supply_covers_fn_def, fn_ir_inst_ids_def, block_ir_inst_ids_def,
        EVERY_MEM, MEM_MAP, MEM_FLAT] >> metis_tac[]) >>
  `!id. MEM id (bo_block_ids b) ==>
    MEM id (bo_block_ids h) \/ s.irs_next_inst <= id /\ id < u.irs_next_inst` by
    (simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
     qpat_assum `!j. MEM j b.bb_instructions ==> _` drule >>
     simp_tac (srw_ss()) [MEM_MAP, Excl "isPREFIX"] >> metis_tac[]) >>
  `ir_supply_extends s t` by metis_tac[ir_supply_extends_trans] >>
  fs[ALL_DISTINCT_APPEND, MEM_APPEND, Excl "isPREFIX"] >>
  rpt conj_tac >> rpt strip_tac
  >~ [`MEM j h.bb_instructions \/ _`]
  >- (qpat_assum `!j. MEM j b.bb_instructions ==> _` drule >> metis_tac[])
  >~ [`F`]
  >- (qpat_assum `!id. MEM id (bo_block_ids b) ==> _` drule >>
      qpat_assum `!id. MEM id (FLAT (MAP bo_block_ids c)) ==> _` drule >>
      strip_tac >> strip_tac >>
      metis_tac[arithmeticTheory.LESS_EQ_TRANS, arithmeticTheory.NOT_LESS_EQUAL]) >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS, arithmeticTheory.LESS_LESS_EQ_TRANS]
QED

Theorem bo_walk_retpc[local]:
  retpc_shape_ok fn /\ opaque_use_ok fn /\ reachable_fn fn = fn /\ reachable_fn dst = dst /\
  LIST_REL (bo_block_rel fn) fn.fn_blocks dst.fn_blocks ==>
  retpc_shape_ok dst /\ opaque_use_ok dst
Proof
  strip_tac >>
  `!j. MEM j (fn_insts dst) ==> MEM j (fn_insts fn) \/ bo_edited fn j` by
    (simp[fn_insts_def, fn_insts_blocks_MEM, PULL_EXISTS, Excl "isPREFIX"] >>
     rpt strip_tac >> drule_all LIST_REL_MEM_IMP_R >> simp[Excl "isPREFIX"] >>
     metis_tac[]) >>
  `!i. MEM i (fn_insts fn) /\ i.inst_opcode <> JNZ ==> MEM i (fn_insts dst)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM, PULL_EXISTS, Excl "isPREFIX"] >>
     rpt strip_tac >> drule_all LIST_REL_MEM_IMP >> simp[Excl "isPREFIX"] >>
     metis_tac[]) >>
  match_mp_tac (Q.INST [`fn` |-> `fn`, `ops` |-> `[ISZERO; JNZ]`]
    retpc_frame_transport_opcode_edits) >>
  simp[Excl "isPREFIX"] >> conj_tac
  >- (rpt strip_tac >> fs[]) >>
  rpt strip_tac >> fs[MEM, Excl "isPREFIX"] >> metis_tac[]
QED

Theorem bo_walk_cert[local]:
  all_reachable fn /\ wf_ssa fn /\ o1_fn_shape_at ShapeO2 ctx fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  branch_opt_function_supply live_at s fn = (out.fpo_function,out.fpo_supply) /\
  out.fpo_label_map = [] ==>
  walk_cert ShapeO2 "formal_var_" ctx s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >>
  qabbrev_tac `dst = out.fpo_function` >>
  qabbrev_tac `t = out.fpo_supply` >>
  `wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\
   retpc_shape_ok fn /\ opaque_use_ok fn /\ EVERY o2_label_positions_ok (fn_insts fn)` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_def, EVERY_MEM, inst_shape_ok_at_def] >>
  `wf_ssa dst /\ all_reachable dst` by
    metis_tac[branch_opt_preserves_all_reachable, branch_opt_preserves_wf_ssa] >>
  `EVERY (walk_cert_inst ShapeO2 ctx fn s) (fn_insts fn)` by metis_tac[walk_cert_insts_self] >>
  Cases_on `branch_opt_blocks_supply (dfg_build_function fn) live_at s fn.fn_blocks` >>
  rename1 `branch_opt_blocks_supply _ _ _ _ = (bs,u)` >>
  `dst = fn with fn_blocks := bs /\ t = u` by fs[branch_opt_function_supply_def] >>
  mp_tac (Q.SPECL [`fn.fn_blocks`, `s`, `bs`, `t`]
    (Q.INST [`reserved` |-> `s`] (BETA_RULE bo_walk_blocks))) >>
  impl_tac >-
    fs[wf_function_def, EVERY_MEM, fn_inst_ids_distinct_def, ir_supply_extends_refl] >>
  strip_tac >>
  `MAP (\b. b.bb_label) dst.fn_blocks = MAP (\b. b.bb_label) fn.fn_blocks` by
    (sym_tac >> simp[MAP_EQ_LIST_REL] >> conj_tac
     >- metis_tac[LIST_REL_LENGTH] >>
     irule LIST_REL_mono >>
     goal_assum (drule_at Any) >> simp[Excl "isPREFIX"]) >>
  `fn_cfg_edge dst = fn_cfg_edge fn` by
    (irule walk_block_relation_cfg >>
     qexists_tac `bo_block_rel fn` >> fs[Excl "isPREFIX"]) >>
  `first_block_no_phi dst` by
    (qpat_assum `dst = fn with fn_blocks := bs` SUBST1_TAC >>
     qpat_assum `LIST_REL (bo_block_rel fn) fn.fn_blocks bs` mp_tac >>
     qpat_assum `first_block_no_phi fn` mp_tac >>
     Cases_on `fn.fn_blocks` >> Cases_on `bs` >>
     qpat_assum `fn.fn_blocks = _` (fn blocks =>
       simp[NoAsms, blocks, first_block_no_phi_def, EVERY_MEM, Excl "isPREFIX"]) >>
     rpt strip_tac >>
     qpat_assum `!j. MEM j h'.bb_instructions ==> MEM j h.bb_instructions \/ _` drule >>
     simp[Excl "isPREFIX"] >>
     metis_tac[]) >>
  `dst.fn_blocks = bs` by simp[] >>
  `retpc_shape_ok dst /\ opaque_use_ok dst` by
    (`reachable_fn fn = fn /\ reachable_fn dst = dst` by
       metis_tac[mssa_reachable_fn_identity] >>
     match_mp_tac (Q.INST [`fn` |-> `fn`] bo_walk_retpc) >>
     asm_simp_tac bool_ss [BETA_THM]) >>
  `!v. MEM v (fn_ir_vars dst) ==> MEM v (fn_ir_vars fn) \/ isPREFIX "formal_var_" v` by
    (rpt gen_tac >> disch_tac >>
     qpat_x_assum `MEM v (fn_ir_vars dst)`
       (strip_assume_tac o ONCE_REWRITE_RULE [fn_ir_vars_member]) >>
     `MEM bb bs` by (qpat_x_assum `MEM bb dst.fn_blocks` mp_tac >> asm_rewrite_tac[]) >>
     drule_all LIST_REL_MEM_IMP_R >> simp[Excl "isPREFIX"] >> strip_tac >>
     `MEM v (inst_ir_vars inst)` by fs[inst_ir_vars_def] >>
     qpat_assum `!j. MEM j bb.bb_instructions ==> _`
       (drule_then strip_assume_tac) >>
     metis_tac[fn_ir_vars_member, inst_ir_vars_def, MEM_APPEND]) >>
  `EVERY bb_well_formed bs` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     drule_all LIST_REL_MEM_IMP_R >> simp[Excl "isPREFIX"] >> metis_tac[]) >>
  `EVERY (walk_cert_inst ShapeO2 ctx fn s) (fn_insts dst)` by
    (simp[EVERY_MEM, fn_insts_def, fn_insts_blocks_MEM, Excl "isPREFIX"] >>
     fs[EVERY_MEM, Excl "isPREFIX"] >> metis_tac[]) >>
  `icf_outputs_single_def {DALLOCA} dst` by
    metis_tac[ssa_form_icf_outputs_single_def, wf_ssa_def] >>
  qunabbrev_tac `dst` >> qunabbrev_tac `t` >>
  simp_tac bool_ss [walk_cert_def, LET_THM] >>
  gvs[fn_inst_ids_distinct_def, ir_supply_inst_ok_def, EVERY_MEM, Excl "isPREFIX"] >>
  metis_tac[]
QED

Theorem o2_walk_cert_branch_opt:
  o2_fn_row 45 fn /\
  fn_pass_step rp (CFP_Simple VP_BranchOptimization) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
  walk_cert ShapeO2 "formal_var_" observed.cu_context s fn out /\
  icf_outputs_single_def {DALLOCA} out.fpo_function
Proof
  strip_tac >> drule_all_then assume_tac walk_step_input_shape >>
  `ir_supply_covers_fn s fn` by
    metis_tac[fn_pass_step_def, ir_supply_covers_unit_member, lookup_unique_function_member] >>
  qabbrev_tac `live_at = \l. LENGTH (live_vars_at (liveness_analyze fn) l 0)` >>
  `branch_opt_function_supply live_at s fn = (out.fpo_function,out.fpo_supply) /\
    out.fpo_label_map = []` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     Cases_on `branch_opt_function_supply live_at s fn` >>
     simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
     strip_tac >> gvs[Abbr `live_at`]) >>
  irule bo_walk_cert >> simp[] >> fs[o2_fn_row_def] >>
  qexists_tac `live_at` >> simp[]
QED
