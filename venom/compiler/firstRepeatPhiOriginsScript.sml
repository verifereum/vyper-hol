Theory firstRepeatPhiOrigins
Ancestors
  firstRepeatPhi firstRepeatAlgebraicOpt affineFoldingDefs affineFoldingProofs phiTransform
  assignElimDefs assignElimStructure passTransform passSimulationProps
  makeSsaCurrentSingleNonphiDef makeSsaCurrentPlacementCut
  algebraicOptDefs sccpDefs passSharedDefs indexedLists unitShapeDefs venomWf venomInst list alist

Triviality iszero_target_has_def:
  !insts targets v chain.
    ALOOKUP (FOLDL ao_compute_iszero_step targets insts) v = SOME chain ==>
    IS_SOME (ALOOKUP targets v) \/
    ?i. MEM i insts /\ i.inst_opcode = ISZERO /\ i.inst_outputs = [v]
Proof
  Induct >> simp[] >> rpt gen_tac >> disch_tac >>
  reverse (first_x_assum drule >> strip_tac >> simp[]) >- metis_tac[] >>
  qpat_x_assum `IS_SOME _` mp_tac >>
  simp[ao_compute_iszero_step_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  gvs[ALOOKUP_def] >> metis_tac[]
QED

Theorem algebraic_opt_phi_iszero_identity:
  (fn_phi_operand_defs_assign_or_phi func /\
   MEM phi (fn_insts func) /\ phi.inst_opcode = PHI /\
   set (MAP FST tbl) SUBSET
    set (MAP FST (ao_compute_fn_iszero_targets func)) ==>
   ao_resolve_iszero_inst tbl phi = phi) : bool
Proof
  strip_tac >>
  `!v. MEM (Var v) phi.inst_operands ==>
       ALOOKUP (ao_compute_fn_iszero_targets func) v = NONE` by
    (rpt strip_tac >> Cases_on `ALOOKUP (ao_compute_fn_iszero_targets func) v` >> simp[] >>
     fs[ao_compute_fn_iszero_targets_def, ao_compute_iszero_targets_def] >>
     qpat_assum `ALOOKUP _ _ = SOME _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [] o MATCH_MP iszero_target_has_def) >>
     qpat_x_assum `fn_phi_operand_defs_assign_or_phi func`
       (mp_tac o Q.SPECL [`phi`,`v`,`i`] o REWRITE_RULE [fn_phi_operand_defs_assign_or_phi_def]) >>
     simp[]) >>
  `!v. MEM (Var v) phi.inst_operands ==> ALOOKUP tbl v = NONE` by
    (rpt strip_tac >> fs[ALOOKUP_NONE, pred_setTheory.SUBSET_DEF] >> metis_tac[]) >>
  simp[ao_resolve_iszero_inst_def] >>
  `MAP (ao_resolve_iszero_op tbl PHI) phi.inst_operands = MAP I phi.inst_operands` by
    (irule MAP_CONG >> simp[] >> rpt strip_tac >>
     Cases_on `x` >> simp[ao_resolve_iszero_op_def]) >>
  fs[]
QED

Theorem current_inserted_phi_single_definition:
  (wf_function func /\ fn_inst_wf func /\ all_reachable func /\
   fn_defs_reach_uses func /\ first_block_no_preds func /\
   MEM inst (fn_insts func) /\ MEM v inst.inst_outputs /\
   FILTER (\i. MEM v i.inst_outputs) (fn_insts func) = [inst] /\
   current_actual_inserted func v lbl ==>
   inst.inst_opcode = PHI) : bool
Proof
  strip_tac >> CCONTR_TAC >>
  `?entry. entry_block func = SOME entry` by
    (Cases_on `func.fn_blocks` >> fs[wf_function_def, fn_has_entry_def, entry_block_def]) >>
  `?bb. MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions` by
    (fs[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts func)) <= 1` by simp[] >>
  drule_all current_single_nonphi_def_not_inserted >> simp[] >> metis_tac[]
QED

Triviality phi_operand_definition_transport:
  fn_phi_operand_defs_assign_or_phi func /\
  (!phi. MEM phi (fn_insts func') /\ phi.inst_opcode = PHI ==> MEM phi (fn_insts func)) /\
  (!inst v. MEM inst (fn_insts func') /\ MEM v inst.inst_outputs /\
    inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> PHI ==>
    ?src. MEM src (fn_insts func) /\ MEM v src.inst_outputs /\
      src.inst_opcode <> ASSIGN /\ src.inst_opcode <> PHI) ==>
  fn_phi_operand_defs_assign_or_phi func'
Proof
  rw[fn_phi_operand_defs_assign_or_phi_def] >> metis_tac[]
QED

Theorem phi_transform_instruction_origin:
  MEM inst (fn_insts (phiTransform$transform_function func)) ==>
  ?src. MEM src (fn_insts func) /\
    (inst = src \/ inst = transform_inst (dfg_build_function func) src)
Proof
  simp[phiTransformTheory.transform_function_def, fn_insts_def, MEM_fn_insts_blocks_iff,
       MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `MEM old func.fn_blocks` >>
  Cases_on `cfg_reachable_of (cfg_analyze func) old.bb_label` >> gvs[] >>
  fs[transform_block_def, transform_insts_def, phi_partition_insts_def,
     MEM_APPEND, MEM_FILTER, MEM_MAP] >> metis_tac[]
QED

Theorem phi_elim_phi_operand_defs_assign_or_phi:
  (fn_phi_operand_defs_assign_or_phi func ==>
   fn_phi_operand_defs_assign_or_phi (phiTransform$transform_function func)) : bool
Proof
  strip_tac >> irule phi_operand_definition_transport >> qexists_tac `func` >> simp[] >>
  rpt strip_tac >> drule phi_transform_instruction_origin >> strip_tac >> gvs[] >>
  fs[transform_inst_def] >> TRY (BasicProvers.EVERY_CASE_TAC >> gvs[]) >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem affine_folding_phi_operand_defs_assign_or_phi:
  (fn_phi_operand_defs_assign_or_phi func ==>
   fn_phi_operand_defs_assign_or_phi (af_transform_function func)) : bool
Proof
  strip_tac >>
  irule (Q.SPEC `fn_phi_operand_defs_assign_or_phi` af_transform_function_preserves) >>
  simp[] >> rpt strip_tac >>
  `b < LENGTH cur.fn_blocks /\ i < LENGTH (EL b cur.fn_blocks).bb_instructions` by
    (qpat_x_assum `MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) cur.fn_blocks = _`
       (mp_tac o Q.AP_TERM `\xs. (LENGTH xs, SND (EL b xs))`) >>
     simp[] >> strip_tac >>
     `b < LENGTH cur.fn_blocks` by metis_tac[] >>
     qpat_x_assum `SND _ = SND _` mp_tac >> simp[EL_MAP]) >>
  qpat_x_assum `EL i (EL b cur.fn_blocks).bb_instructions = _` (SUBST1_TAC o SYM) >>
  `!g src.
     (af_transform_inst g (af_compute_fn_var_info func) src).inst_outputs = src.inst_outputs /\
     ((af_transform_inst g (af_compute_fn_var_info func) src).inst_opcode = PHI ==>
       af_transform_inst g (af_compute_fn_var_info func) src = src) /\
     ((af_transform_inst g (af_compute_fn_var_info func) src).inst_opcode <> ASSIGN /\
      (af_transform_inst g (af_compute_fn_var_info func) src).inst_opcode <> PHI ==>
       src.inst_opcode <> ASSIGN /\ src.inst_opcode <> PHI)` by
    (rpt gen_tac >> Cases_on `src.inst_opcode = PHI` >>
     Cases_on `src.inst_opcode = ASSIGN` >>
     gvs[af_transform_inst_def] >>
     Cases_on `af_rewrite_inst g (af_compute_fn_var_info func) src` >>
     gvs[] >> drule_then strip_assume_tac af_rewrite_inst_cases >>
     rw[] >> gvs[]) >>
  irule phi_operand_definition_transport >> qexists_tac `cur` >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS, MEM_LUPDATE] >>
  rpt strip_tac >> gvs[MEM_LUPDATE] >>
  metis_tac[EL_MEM]
QED

Theorem assign_elim_phi_operand_defs_assign_or_phi:
  (fn_phi_operand_defs_assign_or_phi func ==>
   fn_phi_operand_defs_assign_or_phi (assign_elim_function func)) : bool
Proof
  strip_tac >> irule phi_operand_definition_transport >> qexists_tac `func` >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, pin_block_mem, pin_list_mem, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality sccp_inst_phi_origin:
  (sccp_inst vals inst).inst_opcode = PHI ==> sccp_inst vals inst = inst
Proof
  Cases_on `inst.inst_opcode = PHI` >> simp[sccp_inst_def] >>
  Cases_on `inst.inst_opcode = JNZ` >> simp[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[mk_nop_inst_def])
QED

Triviality sccp_inst_definition_origin:
  MEM v (sccp_inst vals inst).inst_outputs /\
  (sccp_inst vals inst).inst_opcode <> ASSIGN /\
  (sccp_inst vals inst).inst_opcode <> PHI ==>
  MEM v inst.inst_outputs /\ inst.inst_opcode <> ASSIGN /\ inst.inst_opcode <> PHI
Proof
  Cases_on `inst.inst_opcode = PHI` >> simp[sccp_inst_def] >>
  Cases_on `inst.inst_opcode = JNZ` >> simp[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[mk_nop_inst_def])
QED

Triviality sccp_instruction_origin:
  sccp_function func = SOME func' /\ MEM inst (fn_insts func') ==>
  ?src. MEM src (fn_insts func) /\
    (inst = src \/ ?vals. inst = sccp_inst vals src)
Proof
  strip_tac >>
  `func'.fn_blocks = MAP (analysis_block_transform sccp_bottom (sccp_df_analyze func)
        (\lat i. [if lat.sl_executable then sccp_inst lat.sl_vals i else i])) func.fn_blocks` by
    gvs[sccp_function_def, AllCaseEqs(), analysis_function_transform_def,
       function_map_transform_def] >>
  fs[fn_insts_def, MEM_fn_insts_blocks_iff, MEM_MAP, PULL_EXISTS,
     analysis_block_transform_def, flat_mapi_singleton, MEM_MAPi] >>
  COND_CASES_TAC >> gvs[] >> metis_tac[EL_MEM]
QED

Theorem sccp_phi_operand_defs_assign_or_phi:
  (fn_phi_operand_defs_assign_or_phi func /\ sccp_function func = SOME func' ==>
   fn_phi_operand_defs_assign_or_phi func') : bool
Proof
  strip_tac >> irule phi_operand_definition_transport >> qexists_tac `func` >> simp[] >>
  rpt strip_tac >> drule_all sccp_instruction_origin >> strip_tac >> gvs[] >>
  metis_tac[sccp_inst_phi_origin, sccp_inst_definition_origin]
QED
