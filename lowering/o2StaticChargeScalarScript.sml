Theory o2StaticChargeScalar
Ancestors
  o2StaticChargeTransform passTransform passSharedDefs affineFoldingDefs
  assignElimDefs sccpDefs deadStoreElimDefs vyperCompiler venomInst
  removeUnusedDefs cseDefs phiTransform phiOrigins
  list arithmetic indexedLists While affineFoldingProofs

Triviality affine_inst_static_carry:
  o2_static_list_carry [i] [af_transform_inst dfg info i]
Proof
  simp[af_transform_inst_def, AllCaseEqs()] >>
  Cases_on `af_rewrite_inst dfg info i` >> gvs[] >>
  gvs[af_rewrite_inst_def, AllCaseEqs(), o2_static_list_carry_def] >>
  rpt strip_tac >> gvs[] >> decide_tac
QED

Theorem affine_static_carry:
  o2_static_list_carry (fn_insts fn) (fn_insts (af_transform_function fn))
Proof
  match_mp_tac (BETA_RULE (Q.SPECL
    [`\g. o2_static_list_carry (fn_insts fn) (fn_insts g)`, `fn`]
    af_transform_function_preserves)) >>
  simp[] >> rpt strip_tac >>
  `b < LENGTH cur.fn_blocks /\ i < LENGTH (EL b cur.fn_blocks).bb_instructions` by
    (qpat_x_assum `MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) cur.fn_blocks = _`
       (mp_tac o Q.AP_TERM `\xs. (LENGTH xs, SND (EL b xs))`) >>
     simp[] >> strip_tac >>
     `b < LENGTH cur.fn_blocks` by metis_tac[] >>
     qpat_x_assum `SND _ = SND _` mp_tac >> simp[EL_MAP]) >>
  qpat_x_assum `EL i (EL b cur.fn_blocks).bb_instructions = _` (SUBST1_TAC o SYM) >>
  irule o2_static_list_carry_trans >> qexists_tac `fn_insts cur` >> simp[] >>
  simp[fn_insts_def, passSharedListTheory.lupdate_take_drop,
       venomWfPropsTheory.fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND] >>
  qspecl_then [`b`, `cur.fn_blocks`] mp_tac rich_listTheory.TAKE_DROP_SUC >>
  simp[] >> disch_then (CONV_TAC o LAND_CONV o ONCE_DEPTH_CONV o REWR_CONV o SYM) >>
  simp[MAP_APPEND, FLAT_APPEND] >>
  qabbrev_tac `is = (EL b cur.fn_blocks).bb_instructions` >>
  qspecl_then [`i`, `is`] mp_tac rich_listTheory.TAKE_DROP_SUC >>
  simp[] >> disch_then (CONV_TAC o LAND_CONV o ONCE_DEPTH_CONV o REWR_CONV o SYM) >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
  irule o2_static_list_carry_append >> ASM_REWRITE_TAC [o2_static_list_carry_refl] >>
  irule o2_static_list_carry_append >> ASM_REWRITE_TAC [o2_static_list_carry_refl] >>
  qmatch_goalsub_abbrev_tac `o2_static_list_carry (_ :: suffix) _` >>
  mp_tac (Q.GENL [`i`, `head`, `rest`, `tail`] o2_static_list_carry_cons) >>
  disch_then (qspecl_then
    [`EL i is`, `[af_transform_inst (dfg_build_function cur) (af_compute_fn_var_info fn) (EL i is)]`,
     `suffix`, `suffix`] mp_tac) >>
  simp[affine_inst_static_carry]
QED

Triviality assign_inst_static_carry:
  o2_static_list_carry [i] (assign_elim_inst pv m i)
Proof
  simp[assign_elim_inst_def] >> IF_CASES_TAC >>
  simp[o2_static_list_carry_def, subst_operands_map_def] >>
  Cases_on `i.inst_opcode = PHI` >> Cases_on `i.inst_opcode = ALLOCA` >>
  Cases_on `i.inst_opcode = DLOAD` >> simp[] >>
  rpt strip_tac >> gvs[alloca_size_def, subst_op_map_def]
QED

Theorem assign_elim_static_carry:
  o2_static_list_carry (fn_insts fn) (fn_insts (assign_elim_function fn))
Proof
  simp[assign_elim_function_def, function_map_transform_def, fn_insts_def] >>
  irule o2_static_list_carry_map_blocks >> simp[] >> rpt strip_tac >>
  irule o2_static_list_carry_flat_map >> simp[assign_inst_static_carry]
QED

Triviality sccp_inst_static_carry:
  o2_static_list_carry [i] [sccp_inst st i]
Proof
  simp[sccp_inst_def] >>
  Cases_on `i.inst_opcode = ALLOCA` >> Cases_on `i.inst_opcode = DLOAD` >>
  gvs[o2_static_list_carry_def, passSharedDefsTheory.mk_nop_inst_def]
  >- (rpt strip_tac >> gvs[const_subst_op_def, alloca_size_def]) >>
  BasicProvers.EVERY_CASE_TAC >> gvs[]
QED

Theorem sccp_static_carry:
  sccp_function fn = SOME out ==>
  o2_static_list_carry (fn_insts fn) (fn_insts out)
Proof
  simp[sccp_function_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  simp[analysis_function_transform_def, function_map_transform_def, fn_insts_def] >>
  irule o2_static_list_carry_map_blocks >>
  simp[analysis_block_transform_def] >> rpt strip_tac >>
  irule o2_static_list_carry_flat_mapi >> rw[sccp_inst_static_carry]
QED

Triviality dse_inst_static_carry:
  o2_static_list_carry [i] [dse_inst ids sp i]
Proof
  simp[dse_inst_def] >> IF_CASES_TAC >>
  simp[o2_static_list_carry_def, passSharedDefsTheory.mk_nop_inst_def]
QED

Triviality dse_single_pass_static_carry:
  o2_static_list_carry (fn_insts fn) (fn_insts (dse_single_pass ids sp fn))
Proof
  simp[dse_single_pass_def, function_map_transform_def, fn_insts_def] >>
  irule o2_static_list_carry_map_blocks >> simp[block_map_transform_def] >>
  rpt strip_tac >>
  irule o2_static_list_carry_map >> simp[dse_inst_static_carry]
QED

Triviality iterated_static_carry:
  (!fn. o2_static_list_carry (fn_insts fn) (fn_insts (rewrite_fn fn))) ==>
  !fn out. OWHILE guard rewrite_fn fn = SOME out ==>
  o2_static_list_carry (fn_insts fn) (fn_insts out)
Proof
  strip_tac >> ho_match_mp_tac OWHILE_IND >>
  rpt strip_tac >> metis_tac[o2_static_list_carry_refl, o2_static_list_carry_trans]
QED

Triviality clear_nops_static_carry:
  o2_static_list_carry (fn_insts fn) (fn_insts (clear_nops_function fn))
Proof
  simp[clear_nops_function_def, fn_insts_def] >>
  irule o2_static_list_carry_map_blocks >>
  simp[clear_nops_block_def, o2_static_list_carry_filter]
QED

Theorem dse_static_carry:
  o2_static_list_carry (fn_insts fn) (fn_insts (dse_function_space analyze sp fn))
Proof
  Cases_on `dse_iterate (analyze sp) sp fn` >>
  simp[dse_function_space_def, clear_nops_static_carry] >>
  rename1 `dse_iterate _ _ _ = SOME out` >>
  irule o2_static_list_carry_trans >> qexists_tac `fn_insts out` >>
  simp[clear_nops_static_carry] >>
  mp_tac (Q.INST [`guard` |-> `\fn. analyze (sp:addr_space) fn <> ({}:num set)`,
                 `rewrite_fn` |-> `\fn. dse_single_pass (analyze sp fn) sp fn`]
    iterated_static_carry) >>
  fs[dse_iterate_def, dse_single_pass_static_carry] >> metis_tac[]
QED

Triviality remove_unused_inst_static_carry:
  o2_static_list_carry [i] [remove_unused_inst live i]
Proof
  simp[remove_unused_inst_def] >> IF_CASES_TAC >> simp[] >>
  IF_CASES_TAC >> simp[] >> IF_CASES_TAC >>
  simp[o2_static_list_carry_def, mk_nop_inst_def]
QED

Triviality remove_unused_round_static_carry:
  o2_static_list_carry (fn_insts fn) (fn_insts (remove_unused_single_pass fn))
Proof
  simp[remove_unused_single_pass_def] >>
  qmatch_goalsub_abbrev_tac `clear_nops_function mid` >>
  irule o2_static_list_carry_trans >> simp[clear_nops_static_carry] >>
  qexists_tac `fn_insts mid` >> simp[clear_nops_static_carry] >>
  simp[Abbr `mid`, function_map_transform_def, fn_insts_def] >>
  irule o2_static_list_carry_map_blocks >>
  simp[remove_unused_block_def] >> rpt strip_tac >>
  irule o2_static_list_carry_mapi >> simp[remove_unused_inst_static_carry]
QED

Theorem remove_unused_static_carry:
  o2_static_list_carry (fn_insts fn) (fn_insts (remove_unused_function fn))
Proof
  Cases_on `remove_unused_iterate fn` >>
  simp[remove_unused_function_def] >>
  mp_tac (Q.INST [`guard` |-> `\fn. remove_unused_single_pass fn <> fn`,
                 `rewrite_fn` |-> `remove_unused_single_pass`] iterated_static_carry) >>
  fs[remove_unused_iterate_def, remove_unused_round_static_carry] >> metis_tac[]
QED

Triviality cse_inst_static_carry:
  o2_static_list_carry [i] [cse_inst cut ids dfg snap i]
Proof
  Cases_on `i.inst_opcode = ALLOCA` >> simp[cse_inst_def, cse_skip_opcode_def] >>
  BasicProvers.EVERY_CASE_TAC >>
  gvs[o2_static_list_carry_def, mk_nop_inst_def, mk_assign_inst_def] >>
  decide_tac
QED

Triviality cse_round_static_carry:
  o2_static_list_carry (fn_insts fn) (fn_insts (cse_single_pass cut fn))
Proof
  Cases_on `availExprDefs$avail_analyze fn` >>
  simp[cse_single_pass_def, function_map_transform_def, fn_insts_def] >>
  irule o2_static_list_carry_map_blocks >>
  simp[cse_block_transform_def] >> rpt strip_tac >>
  irule o2_static_list_carry_map >> simp[cse_inst_static_carry]
QED

Theorem cse_static_carry:
  o2_static_list_carry (fn_insts fn) (fn_insts (cse_function cut fn))
Proof
  Cases_on `cse_iterate cut fn` >>
  simp[cse_function_def, clear_nops_static_carry] >>
  rename1 `cse_iterate _ _ = SOME out` >>
  irule o2_static_list_carry_trans >> qexists_tac `fn_insts out` >>
  simp[clear_nops_static_carry] >>
  mp_tac (Q.INST [`guard` |-> `\fn. (cse_single_pass cut fn).fn_blocks <> fn.fn_blocks`,
                 `rewrite_fn` |-> `cse_single_pass cut`] iterated_static_carry) >>
  fs[cse_iterate_def, cse_round_static_carry] >> metis_tac[]
QED

Triviality phi_inst_static_carry:
  o2_static_list_carry [i] [phiTransform$transform_inst dfg i]
Proof
  Cases_on `phi_single_origin dfg i` >>
  simp[phiTransformTheory.transform_inst_def, o2_static_list_carry_def]
QED

Theorem phi_elim_static_carry:
  o2_static_list_carry (fn_insts fn) (fn_insts (phiTransform$transform_function fn))
Proof
  simp[phiTransformTheory.transform_function_def, fn_insts_def] >>
  irule o2_static_list_carry_map_blocks >>
  simp[phiTransformTheory.transform_block_def, phiTransformTheory.transform_insts_def] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[]
  >- (irule o2_static_list_carry_trans >>
      qexists_tac `MAP (phiTransform$transform_inst (dfg_build_function fn)) bb.bb_instructions` >>
      simp[o2_static_list_carry_perm, phi_partition_insts_perm] >>
      irule o2_static_list_carry_map >> simp[phi_inst_static_carry]) >>
  irule o2_static_list_carry_perm >> simp[phi_partition_insts_perm]
QED
