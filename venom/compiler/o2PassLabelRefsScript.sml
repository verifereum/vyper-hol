(* Preservation of block labels, jump targets and data-label references
   by O2 function passes. *)
Theory o2PassLabelRefs
Ancestors mmWfProofs[qualified,ignore_grammar] prim_rec[qualified,ignore_grammar]
  o2PassContract o1PassContract o2DataLabelRefs o2PassDataRefs venomPassSchedule
  mem2varDefs cfgTransform irSupply phiOrigins venomInst list
  loadElimRoundWf loadElimRoundStructure loadElimAllBlockPopulation
  loadElimConvergence loadElimKeyShapeInvariant loadElimTransferProvenance
  loadElimDefs loadElimSupportHelpers loadElimOverwriteProofs
  dfAnalyzeProofs dfAnalyzeDefs o2UnitShapeDefs
  dfOverwriteProofs unitShapeDefs loadElimOriginHelpers
  internalReturnCopyFwdDefs internalReturnCopyFwdSim
  readonlyInvokeCopyFwdDefs readonlyInvokeCopyFwdPlan
  o2RemoveUnusedKeepOrder assignElimStructure assignElimPreserve assignElimMap
  affineFoldingDefs affineFoldingProofs rtaSupplyProofs rtaDefs
  makeSsaCurrentOrigin makeSsaOriginCleanup makeSsaOriginInvariant
  makeSsaOriginInsert makeSsaCurrentProps makeSsaOrder o1MakeSsaFormats
  fmpStepBridge venomWf fmpPruneShape o2CfgNormShape venomPassDispatcherProps
  o1DftStep o2WalkCertIntro cseSsaProps concretizeStageShape concretizeStepRetpc
  acSupplyProofs branchOptSupplyProofs singleUseExpansionSupplySim
  singleUseExpansionJoinOrigin singleUseExpansionJoinEdges
  singleUseExpansionOperandSyntax singleUseExpansionJoinFold
  fmpStepPredicateTransport fmpStepRestrictionClosure fmpRestoreEraseShape
  o2WalkMmLocalSyntax mmSupplyWalkWfProofs dfgCorrectnessProof dfgDefs
  mmScan mmTransform
  cfgNormSupplySim cfgNormDefs o1ContractCfgNormStep cfgNormSupplyProofs
  simplifyCfgStruct mem2varProofs
  simplifyCfgDefs simplifyCfgInvariant simplifyCfgShape
  o2WalkSimplifyCfg o2ScfgDjumpLayout simplifyCfgLabelProps
  o1LabelFlowSimplifyChain simplifyCfgBypassDataflow
  fmpEntryRootPhase[qualified,ignore_grammar] algebraicOptMainShapeProofs

Theorem pass_data_refs_ok_class:
  (!observed s fn out.
     fn_pass_step rpolicy pass observed s fn out /\
     o1_ctx_shape_at ShapeO2 observed.cu_context ==>
     out.fpo_label_map = [] /\ out.fpo_data_relabels = [] /\
     (!l. MEM l (fn_labels out.fpo_function) ==> MEM l (fn_labels fn)) /\
     (!inst sel ops l.
        MEM inst (fn_insts out.fpo_function) /\ inst.inst_opcode = DJMP /\
        inst.inst_operands = sel :: ops /\ MEM (Label l) ops ==>
        ?inst0 sel0 ops0.
          MEM inst0 (fn_insts fn) /\ inst0.inst_opcode = DJMP /\
          inst0.inst_operands = sel0 :: ops0 /\ MEM (Label l) ops0) /\
     (!inst l.
        MEM inst (fn_insts out.fpo_function) /\
        MEM (Label l) (inst_value_operands inst) ==>
        ?inst0. MEM inst0 (fn_insts fn) /\
                MEM (Label l) (inst_value_operands inst0))) ==>
  pass_data_refs_ok rpolicy pass
Proof
  strip_tac >>
  simp[pass_data_refs_ok_def] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`observed`, `s`, `fn`, `out`] mp_tac) >>
  impl_tac >- simp[] >>
  strip_tac >>
  gvs[unitLabelMapTheory.resolve_label_map_def,
      unitLabelMapTheory.resolve_label_entries_def, relabel_label_nil] >>
  rpt strip_tac >> metis_tac[]
QED

Overload inst_label_refs_from[local] = ``\extra i j.
  (!l. MEM (Label l) (inst_value_operands j) ==>
       extra l \/ MEM (Label l) (inst_value_operands i)) /\
  (!sel ops l. j.inst_opcode = DJMP /\ j.inst_operands = sel :: ops /\
       MEM (Label l) ops ==>
       i.inst_opcode = DJMP /\
       ?sel0 ops0. i.inst_operands = sel0 :: ops0 /\ MEM (Label l) ops0)``

Overload label_refs_from[local] = ``\extra xs ys.
  !j. MEM j ys ==> ?i. MEM i xs /\ inst_label_refs_from extra i j``

Triviality label_refs_refl:
  label_refs_from extra xs xs
Proof
  metis_tac[]
QED

Triviality label_refs_trans:
  label_refs_from extra xs ys /\ label_refs_from extra ys zs ==>
  label_refs_from extra xs zs
Proof
  rpt strip_tac >>
  first_x_assum (drule_then (qx_choose_then `mid` strip_assume_tac)) >>
  qpat_assum `label_refs_from extra xs ys`
    (drule_then (qx_choose_then `src` strip_assume_tac)) >>
  qexists_tac `src` >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!l. MEM (Label l) (inst_value_operands j) ==> _` drule >>
      strip_tac >> simp[] >> first_x_assum drule >> simp[]) >>
  rpt strip_tac >>
  qpat_assum `!sel ops l. j.inst_opcode = DJMP /\ _ ==> _` drule_all >>
  strip_tac >> first_x_assum drule_all >> simp[]
QED

Triviality label_refs_from_append:
  label_refs_from extra xs ys /\ label_refs_from extra us vs ==>
  label_refs_from extra (xs ++ us) (ys ++ vs)
Proof
  simp[MEM_APPEND] >> rpt strip_tac >>
  first_x_assum (drule_then (qx_choose_then `src` strip_assume_tac)) >>
  qexists_tac `src` >> simp[] >> rpt strip_tac >>
  first_x_assum drule_all >> simp[]
QED

Triviality label_refs_map:
  (!i. MEM i xs ==> inst_label_refs_from extra i (f i)) ==>
  label_refs_from extra xs (MAP f xs)
Proof
  simp[MEM_MAP] >> rpt strip_tac >> gvs[] >>
  rename1 `MEM src xs` >>
  first_x_assum drule >> strip_tac >>
  qexists_tac `src` >> simp[] >> rpt strip_tac >>
  first_x_assum drule_all >> simp[]
QED

val label_refs_trans_no_new =
  REWRITE_RULE [combinTheory.K_THM, OR_CLAUSES]
    (Q.INST [`extra` |-> `K F`] label_refs_trans)

Triviality pass_data_refs_from_insts:
  (!observed s fn out.
    fn_pass_step rpolicy pass observed s fn out /\
    o1_ctx_shape_at ShapeO2 observed.cu_context ==>
    out.fpo_label_map = [] /\ out.fpo_data_relabels = [] /\
    fn_labels out.fpo_function = fn_labels fn /\
    label_refs_from (K F) (fn_insts fn) (fn_insts out.fpo_function)) ==>
  pass_data_refs_ok rpolicy pass
Proof
  strip_tac >> irule pass_data_refs_ok_class >>
  rpt gen_tac >> strip_tac >> first_x_assum drule_all >>
  simp[] >> strip_tac >> rpt strip_tac >>
  first_x_assum (drule_then (qx_choose_then `src` strip_assume_tac)) >>
  qexists_tac `src` >> simp[] >> metis_tac[]
QED

Triviality fn_map_label_refs:
  (!bb. MEM bb fn.fn_blocks ==> (f bb).bb_label = bb.bb_label /\
    label_refs_from extra bb.bb_instructions (f bb).bb_instructions) ==>
  fn_labels (fn with fn_blocks := MAP f fn.fn_blocks) = fn_labels fn /\
  label_refs_from extra (fn_insts fn)
    (fn_insts (fn with fn_blocks := MAP f fn.fn_blocks))
Proof
  strip_tac >> conj_tac
  >- (simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF] >>
      irule MAP_CONG >> simp[] >> metis_tac[]) >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  first_x_assum drule >> strip_tac >> qexists_tac `i` >>
  simp[] >> metis_tac[]
QED

val fn_map_label_refs_no_new =
  REWRITE_RULE [combinTheory.K_THM, OR_CLAUSES]
    (Q.INST [`extra` |-> `K F`] fn_map_label_refs)

Triviality label_ref_input_shape:
  fn_pass_step rpolicy pass observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context ==>
  MEM fn observed.cu_context.ctx_functions /\
  wf_function fn /\ fn_inst_wf fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn)
Proof
  simp[fn_pass_step_def, o1_ctx_shape_at_def] >> strip_tac >>
  drule venomFnScheduleRunnerPropsTheory.lookup_unique_function_member >>
  strip_tac >>
  qpat_x_assum `EVERY _ observed.cu_context.ctx_functions` mp_tac >>
  simp[EVERY_MEM] >> disch_then drule >>
  simp[o1_fn_shape_at_def, o2UnitShapeDefsTheory.fn_shape_ok_at_def,
       o2UnitShapeDefsTheory.inst_shape_ok_at_def, EVERY_MEM] >> strip_tac >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  qpat_x_assum `ir_supply_covers_unit s observed` mp_tac >>
  simp[venomFnScheduleRunnerTheory.ir_supply_covers_unit_def, EVERY_MEM,
       irSupplyTheory.MEM_unit_ir_inst_ids] >>
  metis_tac[venomFnInstsProofsTheory.fn_insts_mem_block]
QED

Triviality label_mem_map:
  (!op. get_label (f op) = get_label op) ==>
  (MEM (Label l) (MAP f ops) <=> MEM (Label l) ops)
Proof
  strip_tac >> simp[MEM_MAP] >>
  `!op. get_label op = SOME l <=> op = Label l` by
    (Cases >> simp[venomStateTheory.get_label_def]) >>
  metis_tac[]
QED

Triviality phi_value_operands_map:
  (!op. get_label (f op) = get_label op) ==>
  !ops. phi_value_operands (MAP f ops) = MAP f (phi_value_operands ops)
Proof
  strip_tac >> ho_match_mp_tac phi_value_operands_ind >>
  simp[phi_value_operands_def] >> rpt conj_tac >> rpt gen_tac >>
  rpt disch_tac >>
  qmatch_goalsub_abbrev_tac `phi_value_operands (f orig :: _)` >>
  first_x_assum (qspec_then `orig` mp_tac) >>
  Cases_on `f orig` >>
  gvs[phi_value_operands_def, venomStateTheory.get_label_def, Abbr `orig`]
QED

Triviality label_refs_map_operands:
  (!op. get_label (f op) = get_label op) ==>
  inst_label_refs_from extra i (i with inst_operands := MAP f i.inst_operands)
Proof
  strip_tac >> conj_tac
  >- (Cases_on `i.inst_opcode` >>
      simp[inst_value_operands_def, phi_value_operands_map, label_mem_map] >>
      Cases_on `i.inst_operands` >>
      gvs[label_mem_map] >>
      first_x_assum (qspec_then `h` mp_tac) >>
      Cases_on `f h` >> Cases_on `h` >>
      simp[venomStateTheory.get_label_def]) >>
  Cases_on `i.inst_operands` >> simp[label_mem_map]
QED

(* The class members: each from pass_data_refs_ok_class and its four
   parts for that pass.  AssignElimination's value part uses that the O2
   shape has no label-valued ASSIGN. *)
Triviality phi_partition_mem:
  MEM j (phiTransform$phi_partition_insts xs) <=> MEM j xs
Proof
  metis_tac[phiTransformTheory.phi_partition_insts_perm, sortingTheory.PERM_MEM_EQ]
QED

Theorem phi_elim_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_PhiElimination)
Proof
  irule pass_data_refs_from_insts >> rpt gen_tac >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     venomPassDispatcherTheory.fn_pass_output_def] >>
  gvs[phiTransformTheory.transform_function_def] >> irule fn_map_label_refs_no_new >>
  rpt gen_tac >> strip_tac >>
  Cases_on `cfg_reachable_of (cfg_analyze fn) bb.bb_label` >>
  simp[phiTransformTheory.transform_block_def, phiTransformTheory.transform_insts_def,
       phi_partition_mem, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs[]
  >- (qexists_tac `y` >> simp[] >>
      Cases_on `phi_single_origin (dfg_build_function fn) y` >>
      simp[phiTransformTheory.transform_inst_def, inst_value_operands_def]) >>
  qexists_tac `j` >> simp[]
QED

Triviality af_inst_label_refs:
  inst_label_refs_from (K F) i (af_transform_inst dfg vi i)
Proof
  simp[af_transform_inst_def] >> IF_CASES_TAC >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `af_rewrite_inst dfg vi i` >> simp[] >>
  pop_assum mp_tac >>
  simp[af_rewrite_inst_def, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[inst_value_operands_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[])
QED

Theorem af_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_AffineFolding)
Proof
  irule pass_data_refs_from_insts >> rpt gen_tac >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     venomPassDispatcherTheory.fn_pass_output_def] >>
  gvs[fn_labels_def, af_transform_function_labels] >>
  match_mp_tac (SIMP_RULE (srw_ss()) [] (BETA_RULE (Q.SPECL
    [`\g. label_refs_from (K F) (fn_insts fn) (fn_insts g)`, `fn`]
    af_transform_function_preserves))) >>
  conj_tac >- metis_tac[] >> rpt gen_tac >> strip_tac >>
  `b < LENGTH cur.fn_blocks /\ i < LENGTH (EL b cur.fn_blocks).bb_instructions` by
    (qpat_x_assum `MAP (\bb. (bb.bb_label, LENGTH bb.bb_instructions)) cur.fn_blocks = _`
       (mp_tac o Q.AP_TERM `\xs. (LENGTH xs, SND (EL b xs))`) >>
     simp[] >> strip_tac >>
     `b < LENGTH cur.fn_blocks` by metis_tac[] >>
     qpat_x_assum `SND _ = SND _` mp_tac >> simp[EL_MAP]) >>
  qpat_x_assum `EL i (EL b cur.fn_blocks).bb_instructions = _` (SUBST1_TAC o SYM) >>
  qmatch_goalsub_abbrev_tac `fn_insts next` >>
  `label_refs_from (K F) (fn_insts cur) (fn_insts next)` by
    (simp[Abbr `next`, fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS, MEM_LUPDATE] >>
     rpt strip_tac >> gvs[MEM_LUPDATE]
     >- (qexistsl_tac [`EL i (EL b cur.fn_blocks).bb_instructions`, `EL b cur.fn_blocks`] >>
         simp[EL_MEM] >>
         mp_tac (Q.GENL [`dfg`, `vi`, `i`] af_inst_label_refs) >>
         disch_then (qspecl_then [`dfg_build_function cur`, `af_compute_fn_var_info fn`,
           `EL i (EL b cur.fn_blocks).bb_instructions`] mp_tac) >> simp[] >>
         rpt strip_tac >> first_x_assum drule_all >> metis_tac[])
     >- (rename1 `k < LENGTH (EL b cur.fn_blocks).bb_instructions` >>
         qexistsl_tac [`EL k (EL b cur.fn_blocks).bb_instructions`, `EL b cur.fn_blocks`] >>
         simp[EL_MEM]) >>
     rename1 `MEM j (EL k cur.fn_blocks).bb_instructions` >>
     qexistsl_tac [`j`, `EL k cur.fn_blocks`] >> simp[EL_MEM]) >>
  mp_tac (Q.INST [`xs` |-> `fn_insts fn`, `ys` |-> `fn_insts cur`,
                 `zs` |-> `fn_insts next`] label_refs_trans_no_new) >>
  fs[]
QED

Triviality sccp_inst_label_refs:
  inst_label_refs_from (K F) i (sccpDefs$sccp_inst vals i)
Proof
  `inst_label_refs_from (K F) i
      (i with inst_operands := MAP (sccpDefs$const_subst_op vals) i.inst_operands)` by
    (irule label_refs_map_operands >> Cases >>
     simp[sccpDefsTheory.const_subst_op_def, venomStateTheory.get_label_def] >>
     rename1 `const_lookup vals v` >> Cases_on `const_lookup vals v` >>
     simp[venomStateTheory.get_label_def]) >>
  Cases_on `i.inst_opcode = PHI` >> simp[sccpDefsTheory.sccp_inst_def] >>
  Cases_on `i.inst_opcode = JNZ` >> simp[]
  >- (rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> gvs[inst_value_operands_def]) >>
  Cases_on `i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE` >> simp[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  gvs[passSharedDefsTheory.mk_nop_inst_def, inst_value_operands_def]
QED

Theorem sccp_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_SCCP)
Proof
  irule pass_data_refs_from_insts >> rpt gen_tac >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     venomPassDispatcherTheory.fn_pass_output_def, sccpDefsTheory.sccp_function_def,
     AllCaseEqs()] >>
  gvs[passTransformTheory.analysis_function_transform_def,
      passTransformTheory.function_map_transform_def] >>
  irule fn_map_label_refs_no_new >>
  simp[passTransformTheory.analysis_block_transform_def, MEM_FLAT,
       indexedListsTheory.MEM_MAPi, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  qexists_tac `EL idx bb.bb_instructions` >> simp[EL_MEM] >>
  IF_CASES_TAC >> simp[] >>
  mp_tac (Q.INST [`i` |-> `EL idx bb.bb_instructions`,
    `vals` |-> `(df_at sccp_bottom (sccp_df_analyze fn) bb.bb_label idx).sl_vals`]
    sccp_inst_label_refs) >>
  simp[] >> rpt strip_tac >> first_x_assum drule_all >> simp[]
QED

Theorem ae_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_AssignElimination)
Proof
  irule pass_data_refs_from_insts >> rpt gen_tac >> strip_tac >>
  drule_all label_ref_input_shape >> strip_tac >>
  `!v l. FLOOKUP (assignElimDefs$assign_elim_copy fn) v <> SOME (Label l)` by
    (rpt strip_tac >> drule assign_elim_copy_lookup >> strip_tac >>
     drule assign_elim_forwardable_shape >> strip_tac >>
     `MEM i (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
     gvs[EVERY_MEM] >>
     qpat_assum `!e. MEM e (fn_insts fn) ==> o2_label_positions_ok e`
       (qspec_then `i` (mp_tac o C MATCH_MP (ASSUME ``MEM i (fn_insts fn)``))) >>
     simp[NoAsms, Once o2_label_positions_ok_def, ASSUME ``i.inst_opcode = ASSIGN``] >>
     simp[NoAsms, Once label_positions_ok_def, ASSUME ``i.inst_opcode = ASSIGN``,
          ASSUME ``i.inst_operands = [Label l]``, stackPlanTypesTheory.is_label_operand_def]) >>
  `!v l. FLOOKUP (assignElimDefs$assign_elim_copies fn) v <> SOME (Label l)` by
    (simp[assignElimDefsTheory.assign_elim_copies_def, finite_mapTheory.FLOOKUP_o_f] >>
     gen_tac >> Cases_on `FLOOKUP (assignElimDefs$assign_elim_copy fn) v` >> simp[] >>
     metis_tac[assignElimResolvePropsTheory.assign_elim_resolve_label_origin]) >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     venomPassDispatcherTheory.fn_pass_output_def] >> gvs[pin_labels] >>
  rpt strip_tac >> drule assign_elim_output_inst >> strip_tac >>
  qexists_tac `i` >> simp[] >> Cases_on `i.inst_opcode = PHI` >>
  gvs[passSharedDefsTheory.subst_operands_map_def] >>
  mp_tac (Q.INST [`extra` |-> `K F`, `i` |-> `i`,
    `f` |-> `passSharedDefs$subst_op_map (assignElimDefs$assign_elim_copies fn)`]
    label_refs_map_operands) >>
  impl_tac
  >- (Cases >> simp[passSharedDefsTheory.subst_op_map_def, venomStateTheory.get_label_def] >>
      rename1 `FLOOKUP (assignElimDefs$assign_elim_copies fn) v` >>
      Cases_on `FLOOKUP (assignElimDefs$assign_elim_copies fn) v` >>
      simp[venomStateTheory.get_label_def] >> Cases_on `x` >> gvs[venomStateTheory.get_label_def]) >>
  simp[] >> rpt strip_tac >> first_x_assum drule_all >> simp[]
QED

Triviality m2v_inst_label_refs:
  MEM j (FST (m2v_rewrite_inst_supply promos s i)) ==>
  inst_label_refs_from (K F) i j
Proof
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[] >>
  rename1 `FIND _ promos = SOME promotion` >> PairCases_on `promotion` >>
  simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[]) >>
  rw[] >> gvs[inst_value_operands_def]
QED

Triviality m2v_insts_label_refs:
  !xs s ys t. m2v_rewrite_insts_supply promos s xs = (ys,t) ==>
  label_refs_from (K F) xs ys
Proof
  Induct >> simp[m2v_rewrite_insts_supply_def, CaseEq "prod"] >>
  rpt strip_tac >> gvs[]
  >- (qexists_tac `h` >> simp[] >>
      mp_tac (Q.INST [`i` |-> `h`, `j` |-> `j`, `promos` |-> `promos`,
         `s` |-> `s`] m2v_inst_label_refs) >>
      simp[] >> rpt strip_tac >> first_x_assum drule_all >> simp[]) >>
  first_x_assum drule >> disch_then (qspec_then `j` mp_tac) >> simp[] >>
  strip_tac >> qexists_tac `i` >> simp[] >> metis_tac[]
QED

Triviality m2v_blocks_label_refs:
  !bbs s bbs' t. m2v_rewrite_blocks_supply promos s bbs = (bbs',t) ==>
  MAP (\bb. bb.bb_label) bbs' = MAP (\bb. bb.bb_label) bbs /\
  label_refs_from (K F) (fn_insts_blocks bbs) (fn_insts_blocks bbs')
Proof
  Induct >> simp[m2v_rewrite_blocks_supply_def, fn_insts_blocks_def, CaseEq "prod"] >>
  rpt gen_tac >> strip_tac >> gvs[] >> first_x_assum drule >> simp[] >>
  strip_tac >>
  mp_tac (Q.INST [`extra` |-> `K F`, `xs` |-> `h.bb_instructions`,
    `ys` |-> `insts`, `us` |-> `fn_insts_blocks bbs`,
    `vs` |-> `fn_insts_blocks bbs''`] label_refs_from_append) >>
  simp[fn_insts_blocks_def] >> impl_tac
  >- (drule m2v_insts_label_refs >> simp[]) >> simp[]
QED

Theorem m2v_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_Mem2Var)
Proof
  irule pass_data_refs_from_insts >> rpt gen_tac >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     venomPassDispatcherTheory.fn_pass_output_def, AllCaseEqs(),
     m2v_transform_function_supply_def, m2v_transform_function_supply_checked_def,
     m2v_transform_function_supply_raw_def] >>
  gvs[fn_labels_def, fn_insts_def] >>
  drule m2v_blocks_label_refs >> simp[]
QED

Overload le_label_free_lattice[local] = ``\ll.
  le_lattice_supported UNIV {op | ~is_label_operand op} ll``

Triviality le_label_free_transfer:
  le_configured_context ctx /\ o2_label_positions_ok i /\
  le_label_free_lattice ll ==> le_label_free_lattice (load_transfer ctx i ll)
Proof
  rw[le_lattice_supported_def] >>
  drule le_transfer_lookup_origin >> strip_tac >>
  TRY (qpat_assum `FLOOKUP (unwrap_load_lattice ll) k = SOME vs`
    (fn th => first_x_assum (strip_assume_tac o C MATCH_MP th)) >> simp[]) >>
  gvs[le_transfer_generates_def, stackPlanTypesTheory.is_label_operand_def] >>
  qpat_x_assum `le_configured_context ctx` mp_tac >>
  simp[le_configured_context_def, memory_config_def, storage_config_def,
       transient_config_def, dload_config_def, calldataload_config_def] >>
  strip_tac >> gvs[] >>
  qpat_x_assum `o2_label_positions_ok i` mp_tac >>
  simp[Once o2_label_positions_ok_def] >>
  simp[Once label_positions_ok_def]
QED

Triviality le_label_free_fold:
  !insts ll. le_configured_context ctx /\ EVERY o2_label_positions_ok insts /\
    le_label_free_lattice ll ==>
    le_label_free_lattice (FOLDL (\a i. load_transfer ctx i a) ll insts)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >>
  irule le_label_free_transfer >> simp[]
QED

Triviality le_label_free_join:
  (!k. le_label_free_lattice (df_boundary NONE st k)) ==>
  le_label_free_lattice (SOME (le_input_map fn st lbl))
Proof
  strip_tac >> PURE_REWRITE_TAC [GSYM le_joined_with_entry] >>
  irule df_joined_val_with_P >>
  simp[load_edge_transfer_def, le_join_supported] >>
  reverse conj_tac >- (Cases_on `fn_entry_label fn` >> simp[]) >>
  rpt strip_tac >> first_x_assum (qspec_then `k` mp_tac) >>
  simp[df_boundary_def]
QED

Triviality le_label_free_boundary:
  wf_function fn /\ EVERY o2_label_positions_ok (fn_insts fn) /\
  le_configured_context ctx ==>
  le_label_free_lattice (df_boundary NONE (load_analyze ctx fn) lbl)
Proof
  strip_tac >> simp[le_analyze_boundary_result] >>
  (qmatch_goalsub_abbrev_tac `df_boundary NONE result lbl`) >>
  `!l. le_label_free_lattice (df_boundary NONE result l)` suffices_by simp[] >>
  qunabbrev_tac `result` >>
  match_mp_tac (BETA_RULE (Q.INST
    [`P` |-> `\st. !l. le_label_free_lattice (df_boundary NONE st l)`]
    le_overwrite_result_invariant)) >>
  simp[df_init_boundary] >>
  rpt strip_tac >> simp[le_overwrite_boundary] >>
  Cases_on `l = lbl` >> gvs[] >>
  irule le_label_free_fold >> simp[] >> conj_tac
  >- (rename1 `lookup_block active fn.fn_blocks` >>
      Cases_on `lookup_block active fn.fn_blocks` >> simp[EVERY_MEM] >>
      rpt strip_tac >>
      fs[EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >>
      metis_tac[venomExecPropsTheory.lookup_block_MEM]) >>
  irule le_label_free_join >> simp[]
QED

Triviality le_label_free_point:
  wf_function fn /\ EVERY o2_label_positions_ok (fn_insts fn) /\
  le_configured_context ctx /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  n <= LENGTH bb.bb_instructions ==>
  le_label_free_lattice (df_at NONE (load_analyze ctx fn) lbl n)
Proof
  strip_tac >> drule_all le_analyze_all_block_prefix >>
  disch_then (qspec_then `ctx` SUBST1_TAC) >>
  irule le_label_free_fold >> simp[] >> conj_tac
  >- (simp[EVERY_MEM] >> rpt strip_tac >>
      fs[EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >>
      metis_tac[rich_listTheory.MEM_TAKE, venomExecPropsTheory.lookup_block_MEM]) >>
  irule le_label_free_join >> metis_tac[le_label_free_boundary]
QED

Overload label_free_inst[local] = ``\i.
  i.inst_opcode <> DJMP /\ !l. ~MEM (Label l) (inst_value_operands i)``

Triviality le_rewrite_label_origin:
  le_label_free_lattice ll ==>
  load_elim_inst ctx actions ll i = i \/
  label_free_inst (load_elim_inst ctx actions ll i)
Proof
  strip_tac >> Cases_on `load_elim_inst ctx actions ll i = i` >> simp[] >>
  drule_at (Pat `transformed <> inst`) load_elim_inst_changed >>
  disch_then (qspecl_then [`ll`, `ctx`, `actions`] mp_tac) >>
  simp[] >> strip_tac >>
  gvs[passSharedDefsTheory.mk_assign_inst_def, passSharedDefsTheory.mk_nop_inst_def,
      inst_value_operands_def] >>
  fs[le_lattice_supported_def] >> first_x_assum drule >>
  Cases_on `v` >> simp[stackPlanTypesTheory.is_label_operand_def]
QED

Triviality phi_well_formed_value_no_label:
  !ops. phi_well_formed ops ==> !l. ~MEM (Label l) (phi_value_operands ops)
Proof
  ho_match_mp_tac phi_value_operands_ind >>
  simp[phi_value_operands_def, venomWfTheory.phi_well_formed_def] >>
  conj_tac
  >- (rpt gen_tac >> Cases_on `ops` >> simp[venomWfTheory.phi_well_formed_def]) >>
  rpt conj_tac >> rpt gen_tac >> Cases_on `v3` >>
  simp[venomWfTheory.phi_well_formed_def]
QED

Triviality le_round_label_origin:
  wf_function original /\ EVERY o2_label_positions_ok (fn_insts original) /\
  le_configured_context snapshot /\ fn_labels cur = fn_labels original /\
  MEM i (fn_insts (FST (load_elim_one su ctx (cfg_analyze original)
    (load_analyze snapshot original) original cur))) ==>
  MEM i (fn_insts cur) \/ label_free_inst i
Proof
  strip_tac >>
  qabbrev_tac `result = load_analyze snapshot original` >>
  qabbrev_tac `round_id = MAX (fn_max_inst_id cur) (PRE su.irs_next_inst)` >>
  qabbrev_tac `collected =
    collect_phi_actions su round_id ctx (cfg_analyze original) result original cur` >>
  PairCases_on `collected` >> gvs[markerTheory.Abbrev_def] >>
  qpat_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (assume_tac o MATCH_MP le_collected_block_bodies o SYM) >>
  qpat_x_assum `MEM i (fn_insts (FST (load_elim_one _ _ _ _ _ _)))` mp_tac >>
  qho_match_abbrev_tac `MEM i (fn_insts (FST round)) ==> _` >>
  `round = (function_map_transform (load_elim_block collected0)
     (cur with fn_blocks := collected2),collected1)` by
    (unabbrev_all_tac >>
     qpat_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
       (fn th => simp[NoAsms, load_elim_one_def, SYM th])) >>
  gvs[fn_insts_def, MEM_fn_insts_blocks_iff, passTransformTheory.function_map_transform_def,
      MEM_MAP, PULL_EXISTS, load_elim_block_def, load_phi_prepend_def] >>
  rpt strip_tac >> drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  gvs[MEM_APPEND]
  >- (disj2_tac >>
      drule phis_for_block_member >> strip_tac >>
      `phi_well_formed pa.pa_phi_ops` suffices_by
        gvs[inst_value_operands_def, phi_well_formed_value_no_label] >>
      mp_tac (Q.INST [`m` |-> `MAX (fn_max_inst_id cur) (PRE su.irs_next_inst)`,
         `fn` |-> `cur`, `g` |-> `cfg_analyze original`,
         `r` |-> `load_analyze snapshot original`] le_collected_phi_inst_wf) >>
      qpat_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
        (fn th => simp[NoAsms, SYM th]) >>
      simp[venomWfTheory.inst_wf_def])
  >- (disj1_tac >> drule rich_listTheory.MEM_TAKE >> metis_tac[]) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  rename1 `MEM item (MAPi _ _)` >> PairCases_on `item` >>
  gvs[indexedListsTheory.MEM_MAPi] >>
  rename1 `MEM cur_bb cur.fn_blocks` >>
  drule_all le_round_current_label_lookup >> strip_tac >> fs[] >>
  rename1 `df_at NONE (load_analyze snapshot original) cur_bb.bb_label n` >>
  `n <= LENGTH orig.bb_instructions` by (fs[LENGTH_DROP] >> decide_tac) >>
  drule_all (REWRITE_RULE [fn_insts_def] le_label_free_point) >> strip_tac >>
  qabbrev_tac `suffix = DROP (LENGTH cur_bb.bb_instructions - LENGTH orig.bb_instructions)
                            cur_bb.bb_instructions` >>
  drule_then (qspecl_then [`EL n suffix`, `ctx with lctx_dfg := graph`, `selected`]
    strip_assume_tac) le_rewrite_label_origin >>
  gvs[] >> disj1_tac >> qexists_tac `cur_bb` >> simp[] >>
  qunabbrev_tac `suffix` >> irule rich_listTheory.MEM_DROP_IMP >>
  qexists_tac `LENGTH cur_bb.bb_instructions - LENGTH orig.bb_instructions` >>
  irule EL_MEM >> simp[]
QED

Triviality le_round_label_origin_nonempty:
  MEM i (fn_insts (FST (load_elim_one su ctx (cfg_analyze original)
    (load_analyze snapshot original) original cur))) ==>
  wf_function original /\ EVERY o2_label_positions_ok (fn_insts original) /\
  le_configured_context snapshot /\ fn_labels cur = fn_labels original /\
  ~label_free_inst i ==>
  MEM i (fn_insts cur)
Proof
  disch_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all le_round_label_origin >> metis_tac[]
QED

Triviality le_supplied_label_origin:
  wf_function fn /\ EVERY o2_label_positions_ok (fn_insts fn) /\
  MEM i (fn_insts (FST (load_elim_function_supplied su fn))) /\ ~label_free_inst i ==>
  MEM i (fn_insts fn)
Proof
  simp[load_elim_function_supplied_def] >>
  pairarg_tac >> simp[] >>
  pairarg_tac >> simp[] >>
  pairarg_tac >> simp[] >>
  pairarg_tac >> simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  map_every (fn name =>
    qpat_assum [QUOTE ("load_elim_one _ _ _ _ _ _ = (" ^ name ^ ",_)")]
      (assume_tac o SIMP_RULE bool_ss [combinTheory.o_DEF, pairTheory.FST, le_round_labels] o
        AP_TERM ``fn_labels o (FST : ir_function # ir_supply -> ir_function)``)) ["fn1","fn2","fn3","fn4"] >>
  qpat_x_assum `MEM i (fn_insts (FST _))`
    (mp_tac o MATCH_MP le_round_label_origin_nonempty) >>
  simp[le_mk_load_context_configured] >> disch_then assume_tac >>
  map_every (fn name =>
    qpat_x_assum [QUOTE ("MEM i (fn_insts " ^ name ^ ")")] (fn mem =>
      qpat_assum [QUOTE ("load_elim_one _ _ _ _ _ _ = (" ^ name ^ ",_)")] (fn eq =>
        let
          val unfold = GSYM (REWRITE_RULE [pairTheory.FST] (AP_TERM ``FST : ir_function # ir_supply -> ir_function`` eq))
        in
          mp_tac (MATCH_MP le_round_label_origin_nonempty
            (PURE_REWRITE_RULE [Once unfold] mem))
        end)) >>
    simp[le_mk_load_context_configured] >> disch_then assume_tac)
    ["fn4","fn3","fn2","fn1"] >>
  first_assum ACCEPT_TAC
QED

Theorem le_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_LoadElimination)
Proof
  irule pass_data_refs_ok_class >> rpt gen_tac >> strip_tac >>
  drule_all label_ref_input_shape >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     pairTheory.pair_case_eq] >>
  gvs[venomPassDispatcherTheory.fn_pass_output_def] >>
  `FST (load_elim_function_supplied s fn) = fn'` by metis_tac[pairTheory.FST] >>
  `fn_labels (FST (load_elim_function_supplied s fn)) = fn_labels fn` by
    (PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, pairTheory.UNCURRY] >>
     BETA_TAC >> simp[]) >>
  `fn_labels fn' = fn_labels fn` by metis_tac[] >>
  simp[] >> rpt strip_tac >>
  `~label_free_inst inst` by metis_tac[] >>
  `MEM inst (fn_insts fn)` by
    (match_mp_tac (Q.INST [`su` |-> `s`] le_supplied_label_origin) >>
     metis_tac[]) >>
  metis_tac[]
QED

Triviality rta_blocks_keep_labels:
  MAP (\bb. bb.bb_label) (FST (rta_transform_blocks_supply fn s bbs)) =
  MAP (\bb. bb.bb_label) bbs
Proof
  Cases_on `FILTER is_simple_revert_block fn.fn_blocks` >>
  simp[rta_transform_blocks_supply_def, Excl "FOLDL"] >>
  qmatch_goalsub_abbrev_tac `FOLDL outer (bbs,s) (h::t)` >>
  qspecl_then [`\acc. MAP (\b. b.bb_label) (FST acc) = MAP (\b. b.bb_label) bbs`,
    `outer`, `outer`, `h::t`, `(bbs,s)`] mp_tac rich_listTheory.FOLDL_CONG_invariant >>
  simp[] >> disch_then irule >> simp[Abbr `outer`] >>
  rpt strip_tac >> PairCases_on `a` >> gvs[] >>
  qmatch_goalsub_abbrev_tac `FOLDL inner (a0,a1) pred_list` >>
  qspecl_then [`\acc. MAP (\b. b.bb_label) (FST acc) = MAP (\b. b.bb_label) bbs`,
    `inner`, `inner`, `pred_list`, `(a0,a1)`] mp_tac rich_listTheory.FOLDL_CONG_invariant >>
  simp[] >> disch_then irule >> simp[Abbr `inner`] >>
  rpt strip_tac >> PairCases_on `a` >> gvs[] >>
  BasicProvers.TOP_CASE_TAC >> gvs[] >> pairarg_tac >> gvs[] >>
  IF_CASES_TAC >> gvs[] >>
  drule venomExecPropsTheory.lookup_block_label >> strip_tac >>
  simp[replace_block_def, MAP_MAP_o, combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[]
QED

Triviality rta_inst_label_refs:
  rta_transform_inst_supply label s i = (out,t) /\ MEM j out ==>
  inst_label_refs_from (K F) i j
Proof
  simp[rta_transform_inst_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[mk_iszero_inst_def, mk_assert_inst_def,
                      mk_jmp_inst_def, inst_value_operands_def]
QED

Theorem rta_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_RevertToAssert)
Proof
  irule pass_data_refs_ok_class >> rpt gen_tac >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     venomPassDispatcherTheory.fn_pass_output_def, rta_transform_function_supply_def,
     AllCaseEqs()] >>
  gvs[fn_labels_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  `MAP (\bb. bb.bb_label) bbs = MAP (\bb. bb.bb_label) fn.fn_blocks` by
    (mp_tac (Q.INST [`bbs` |-> `fn.fn_blocks`] rta_blocks_keep_labels) >> simp[]) >>
  simp[] >> rpt strip_tac
  >- (mp_tac (Q.INST [`Q` |-> `\i. i.inst_opcode = DJMP /\
            ?sel ops. i.inst_operands = sel :: ops /\ MEM (Label l) ops`,
          `bbs` |-> `fn.fn_blocks`, `bbs'` |-> `bbs`, `s'` |-> `s''`,
          `bb` |-> `bb`, `j` |-> `inst`] rta_transform_blocks_supply_property_origin) >>
      simp[PULL_EXISTS] >> impl_tac
      >- (rpt strip_tac >> drule_all rta_inst_label_refs >> simp[] >> metis_tac[]) >>
      strip_tac >> qexistsl_tac [`inst'`, `sel'`, `ops'`] >> simp[] >>
      qexists_tac `source` >> simp[]) >>
  mp_tac (Q.INST [`Q` |-> `\i. MEM (Label l) (inst_value_operands i)`,
    `bbs` |-> `fn.fn_blocks`, `bbs'` |-> `bbs`, `s'` |-> `s''`,
    `bb` |-> `bb`, `j` |-> `inst`] rta_transform_blocks_supply_property_origin) >>
  simp[] >> impl_tac
  >- (rpt strip_tac >> drule_all rta_inst_label_refs >> simp[] >> metis_tac[]) >>
  strip_tac >> qexists_tac `inst'` >> simp[] >> qexists_tac `source` >> simp[]
QED

Triviality ircf_forward_label_refs:
  ircf_try_forward ctx bb k = SOME insts ==>
  label_refs_from (K F) bb.bb_instructions insts
Proof
  strip_tac >> drule ircf_try_forward_update >> strip_tac >> gvs[] >>
  simp[indexedListsTheory.MEM_MAPi] >> rpt strip_tac >>
  qexists_tac `EL i bb.bb_instructions` >>
  qpat_x_assum `j = _` SUBST1_TAC >> simp[EL_MEM] >>
  IF_CASES_TAC >- simp[passSharedDefsTheory.mk_nop_inst_def, inst_value_operands_def] >>
  IF_CASES_TAC >- (match_mp_tac (REWRITE_RULE [combinTheory.K_THM, OR_CLAUSES]
    (Q.INST [`extra` |-> `K F`] label_refs_map_operands)) >>
    Cases >> simp[venomStateTheory.get_label_def] >> rw[] >>
    simp[venomStateTheory.get_label_def]) >>
  simp[]
QED

val label_refs_refl_no_new =
  REWRITE_RULE [combinTheory.K_THM, OR_CLAUSES]
    (Q.INST [`extra` |-> `K F`] label_refs_refl)

Overload block_label_refs_from[local] = ``\P (old : basic_block) (new : basic_block).
  new.bb_label = old.bb_label /\
  (EVERY P old.bb_instructions ==>
   label_refs_from (K F) old.bb_instructions new.bb_instructions /\
   EVERY P new.bb_instructions)``

Triviality block_label_refs_trans:
  block_label_refs_from P a b /\ block_label_refs_from P b c ==>
  block_label_refs_from P a c
Proof
  rpt strip_tac >> fs[] >>
  mp_tac (Q.INST [`xs` |-> `a.bb_instructions`, `ys` |-> `b.bb_instructions`,
    `zs` |-> `c.bb_instructions`] label_refs_trans_no_new) >> fs[]
QED

Triviality block_fold_label_refs:
  (!state i. block_label_refs_from P (SND (SND state))
                                    (SND (SND (advance state i)))) ==>
  block_label_refs_from P (SND (SND start))
                          (SND (SND (FOLDL advance start indices)))
Proof
  strip_tac >> qid_spec_tac `start` >> qid_spec_tac `indices` >>
  Induct >- simp[label_refs_refl_no_new] >>
  rpt gen_tac >> PURE_REWRITE_TAC[FOLDL] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance next indices` >>
  mp_tac (Q.INST [`a` |-> `SND (SND (start : 'a # 'b # basic_block))`,
    `b` |-> `SND (SND (next : 'a # 'b # basic_block))`,
    `c` |-> `SND (SND (FOLDL advance (next : 'a # 'b # basic_block) indices))`] block_label_refs_trans) >>
  impl_tac
  >- (conj_tac
      >- (qpat_assum `!state i. _` (qspecl_then [`start`, `h`] mp_tac) >>
          simp[Abbr `next`]) >>
      first_x_assum (qspec_then `next` mp_tac) >> simp[]) >>
  simp[]
QED

Triviality function_fold_label_refs:
  !rewrite orig_block indices changed ctx old acc.
    (!ctx acc i. block_label_refs_from P (orig_block i)
                   (SND (SND (rewrite ctx acc i)))) ==>
    LIST_REL (block_label_refs_from P) old acc ==>
    LIST_REL (block_label_refs_from P) (old ++ MAP orig_block indices)
      (SND (SND (FOLDL (\(changed,ctx,acc) i.
        (\(changed',ctx',bb'). (changed \/ changed',ctx',acc ++ [bb']))
          (rewrite ctx acc i)) (changed,ctx,acc) indices)))
Proof
  rpt gen_tac >> disch_tac >>
  qid_spec_tac `acc` >> qid_spec_tac `old` >> qid_spec_tac `ctx` >>
  qid_spec_tac `changed` >> qid_spec_tac `indices` >>
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `result = rewrite ctx acc h` >> PairCases_on `result` >> simp[] >>
  `block_label_refs_from P (orig_block h) result2` by
    (qpat_assum `!ctx acc i. _` (qspecl_then [`ctx`, `acc`, `h`] mp_tac) >>
     qpat_assum `Abbrev _` (SUBST1_TAC o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     simp[]) >>
  first_x_assum
    (qspecl_then [`changed \/ result0`, `result1`, `old ++ [orig_block h]`, `acc ++ [result2]`] mp_tac) >>
  fs[rich_listTheory.APPEND_ASSOC_CONS]
QED

val genlist_indexed =
  SIMP_RULE (srw_ss()) []
    (Q.SPECL [`ls`, `\k. EL k ls`, `LENGTH ls`] GENLIST_EL)

Triviality related_block_label_refs:
  !old new. LIST_REL (block_label_refs_from P) old new ==>
  MAP (\bb. bb.bb_label) new = MAP (\bb. bb.bb_label) old /\
  (EVERY P (fn_insts_blocks old) ==>
   label_refs_from (K F) (fn_insts_blocks old) (fn_insts_blocks new) /\
   EVERY P (fn_insts_blocks new))
Proof
  Induct >> Cases_on `new` >> simp[fn_insts_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `new_bb.bb_label = old_bb.bb_label` >>
  rename1 `LIST_REL _ old tail` >>
  first_x_assum (qspec_then `tail` mp_tac) >> simp[] >> strip_tac >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`extra` |-> `K F`,
    `xs` |-> `old_bb.bb_instructions`, `ys` |-> `new_bb.bb_instructions`,
    `us` |-> `fn_insts_blocks old`, `vs` |-> `fn_insts_blocks tail`]
    label_refs_from_append) >> fs[]
QED

Triviality ircf_block_label_refs:
  block_label_refs_from (K T) bb (SND (SND (ircf_transform_block ctx fn pre post bb)))
Proof
  PURE_REWRITE_TAC[ircf_transform_block_def, LET_THM] >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `FOLDL advance (F,ctx,bb) indices` >>
  mp_tac (block_fold_label_refs
    |> INST_TYPE [alpha |-> ``:bool``, beta |-> ``:icf_ctx``, gamma |-> ``:num``]
    |> Q.INST [`start` |-> `(F, ctx : icf_ctx, bb : basic_block)`,
      `advance` |-> `advance : bool # icf_ctx # basic_block -> num -> bool # icf_ctx # basic_block`,
      `indices` |-> `indices : num list`, `P` |-> `K T`]) >>
  impl_tac
  >- (rpt gen_tac >> PairCases_on `state` >> simp[Abbr `advance`] >>
      IF_CASES_TAC >- simp[label_refs_refl_no_new] >>
      IF_CASES_TAC >- simp[label_refs_refl_no_new] >>
      Cases_on `ircf_try_forward state1 state2 i` >>
      simp[label_refs_refl_no_new] >>
      drule ircf_forward_label_refs >> simp[EVERY_MEM]) >>
  simp[]
QED

Triviality ircf_function_label_refs:
  fn_labels (ircf_transform_function meta fns rma fn) = fn_labels fn /\
  label_refs_from (K F) (fn_insts fn) (fn_insts (ircf_transform_function meta fns rma fn))
Proof
  simp[ircf_transform_function_def] >> pairarg_tac >> simp[] >>
  mp_tac (Q.SPECL [
    `\ctx pre k. ircf_transform_block ctx fn pre
      (DROP (k + 1) fn.fn_blocks) (EL k fn.fn_blocks)`,
    `\k. EL k fn.fn_blocks`, `COUNT_LIST (LENGTH fn.fn_blocks)`,
    `F`, `icf_build_ctx meta fns rma fn`, `[] : basic_block list`, `[] : basic_block list`]
    (INST_TYPE [alpha |-> ``:icf_ctx``, beta |-> ``:num``]
      (Q.INST [`P` |-> `K T`] function_fold_label_refs))) >>
  simp[rich_listTheory.MAP_COUNT_LIST, genlist_indexed] >> impl_tac
  >- (rpt gen_tac >>
      mp_tac (Q.INST [`bb` |-> `EL i fn.fn_blocks`, `pre` |-> `acc : basic_block list`,
        `post` |-> `DROP (i + 1) fn.fn_blocks`] ircf_block_label_refs) >>
      simp[EVERY_MEM]) >>
  disch_tac >> mp_tac (Q.SPECL [`fn.fn_blocks`, `new_blocks`]
    (Q.INST [`P` |-> `K T`] related_block_label_refs)) >>
  fs[fn_labels_def, fn_insts_def, EVERY_MEM]
QED

Theorem ircf_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_InternalReturnCopyForwarding)
Proof
  irule pass_data_refs_from_insts >>
  simp[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
       venomPassDispatcherTheory.fn_pass_output_def] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  mp_tac (Q.INST [`meta` |-> `icf_fn_meta_of observed.cu_context`,
    `fns` |-> `observed.cu_context.ctx_functions`,
    `rma` |-> `readonly_mem_analyze observed.cu_context`] ircf_function_label_refs) >>
  simp[]
QED

Overload label_ops_from[local] = ``LIST_REL
  (\old new. !l. new = Label l ==> old = Label l)``

Triviality label_ops_from_mem:
  !xs ys. label_ops_from xs ys ==> !l. MEM (Label l) ys ==> MEM (Label l) xs
Proof
  Induct >> Cases_on `ys` >> simp[] >> metis_tac[]
QED

Triviality label_ops_from_phi:
  !xs ys. label_ops_from xs ys ==>
    !l. MEM (Label l) (phi_value_operands ys) ==> MEM (Label l) (phi_value_operands xs)
Proof
  `!ys xs. label_ops_from xs ys ==>
     !l. MEM (Label l) (phi_value_operands ys) ==> MEM (Label l) (phi_value_operands xs)`
    suffices_by metis_tac[] >>
  ho_match_mp_tac phi_value_operands_ind >> simp[phi_value_operands_def] >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >> gvs[phi_value_operands_def] >>
  rename1 `MEM (Label l) (phi_value_operands (first::_::_))` >>
  Cases_on `first` >> gvs[phi_value_operands_def] >> metis_tac[]
QED

Triviality label_refs_same_opcode:
  j.inst_opcode = i.inst_opcode /\ label_ops_from i.inst_operands j.inst_operands ==>
  inst_label_refs_from (K F) i j
Proof
  strip_tac >> Cases_on `i.inst_opcode` >> gvs[inst_value_operands_def]
  >~ [`phi_value_operands`] >- metis_tac[label_ops_from_phi] >>
  TRY (MATCH_MP_TAC label_ops_from_mem >> first_assum ACCEPT_TAC) >>
  Cases_on `i.inst_operands` >> Cases_on `j.inst_operands` >>
  gvs[] >> metis_tac[label_ops_from_mem]
QED

Overload mcopy_label_free[local] = ``\xs. EVERY (\i. i.inst_opcode = MCOPY ==>
  !l. ~MEM (Label l) i.inst_operands) xs``

Triviality label_ops_from_conditional_replacement:
  (!l. src <> Label l) ==>
  label_ops_from ops (MAPi (\j op. if P j op then src else op) ops)
Proof
  simp[LIST_REL_EL_EQN, indexedListsTheory.EL_MAPi] >>
  rpt strip_tac >> gvs[AllCaseEqs()]
QED

Triviality ricf_apply_label_refs:
  (!l. src <> Label l) /\ mcopy_label_free xs ==>
  label_refs_from (K F) xs (ricf_apply_forward xs k src sites) /\
  mcopy_label_free (ricf_apply_forward xs k src sites)
Proof
  strip_tac >>
  simp[ricf_apply_forward_def, indexedListsTheory.MEM_MAPi, EVERY_MEM, PULL_EXISTS] >>
  conj_tac
  >- (rpt strip_tac >> qexists_tac `EL i xs` >> simp[EL_MEM] >>
      IF_CASES_TAC >- simp[passSharedDefsTheory.mk_nop_inst_def, inst_value_operands_def] >>
      IF_CASES_TAC >- simp[] >>
      rename1 `idx < LENGTH xs` >>
      qmatch_goalsub_abbrev_tac `inst_value_operands edited_inst` >>
      mp_tac (Q.INST [`i` |-> `EL idx (xs:instruction list)`, `j` |-> `edited_inst:instruction`] label_refs_same_opcode) >>
      simp[Abbr `edited_inst`, label_ops_from_conditional_replacement]) >>
  rpt strip_tac >> rename1 `idx < LENGTH xs` >>
  qpat_assum `mcopy_label_free xs`
    (mp_tac o Q.SPEC `EL idx xs` o REWRITE_RULE [EVERY_MEM]) >>
  simp[EL_MEM] >> Cases_on `idx = k` >- gvs[passSharedDefsTheory.mk_nop_inst_def] >>
  Cases_on `NULL (FILTER (\(ri,pos). ri.inst_id = (EL idx xs).inst_id) sites)`
  >- (gvs[] >> qexists_tac `l` >> simp[]) >> gvs[] >>
  qpat_x_assum `MEM (Label l) (MAPi _ _)` mp_tac >>
  simp[indexedListsTheory.MEM_MAPi, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  qexists_tac `l` >> simp[MEM_EL] >> qexists_tac `j` >> simp[]
QED

Triviality ricf_trace_label_refs:
  !bb es last. ricf_block_trace bb es last ==>
    mcopy_label_free bb.bb_instructions ==>
    label_refs_from (K F) bb.bb_instructions last.bb_instructions /\
    mcopy_label_free last.bb_instructions
Proof
  ho_match_mp_tac ricf_block_trace_ind >>
  conj_tac >- simp[REWRITE_RULE [combinTheory.K_THM, OR_CLAUSES]
      (Q.INST [`extra` |-> `K F`] label_refs_refl)] >>
  rpt gen_tac >> strip_tac >> disch_tac >>
  drule ricf_event_copy_shape >> simp[ricf_event_copy_def] >> strip_tac >>
  `!l. ricf_event_source e bb <> Label l` by
    (simp[ricf_event_source_def] >> Cases_on `e.rfe_source` >> simp[] >>
     fs[EVERY_MEM] >> first_x_assum (qspec_then `EL e.rfe_index bb.bb_instructions` mp_tac) >>
     simp[EL_MEM]) >>
  drule_all ricf_apply_label_refs >>
  disch_then (qspecl_then [`e.rfe_sites`, `e.rfe_index`] strip_assume_tac) >>
  gvs[ricf_event_apply_def] >> match_mp_tac
    (Q.INST [`ys` |-> `ricf_apply_forward bb.bb_instructions e.rfe_index
      (ricf_event_source e bb) e.rfe_sites`] label_refs_trans_no_new) >>
  fs[]
QED

Triviality ricf_event_label_refs:
  ricf_event_ok e bb ==>
  block_label_refs_from (\i. i.inst_opcode = MCOPY ==> !l. ~MEM (Label l) i.inst_operands)
    bb (ricf_event_apply e bb)
Proof
  strip_tac >>
  `ricf_block_trace bb [e] (ricf_event_apply e bb)` by
    metis_tac[ricf_block_trace_rules] >>
  drule ricf_trace_label_refs >>
  simp[ricf_event_apply_def]
QED

val mcopy_label_pred = ``\i. i.inst_opcode = MCOPY ==> !l. ~MEM (Label l) i.inst_operands``;

Triviality ricf_block_label_refs:
  ricf_pass_block rule ctx fn pre post bb = SOME (changed,ctx',bb') ==>
  block_label_refs_from ^mcopy_label_pred bb bb'
Proof
  strip_tac >> BETA_TAC >>
  irule (BETA_RULE (Q.INST [`P` |-> `block_label_refs_from ^mcopy_label_pred bb`]
    ricf_pass_block_preserves)) >>
  first_assum (irule_at Any) >> simp[label_refs_refl_no_new] >>
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac ricf_event_label_refs >>
  mp_tac (Q.INST [`P` |-> `^mcopy_label_pred`, `a` |-> `bb`, `b` |-> `cur`,
    `c` |-> `ricf_event_apply e cur`] block_label_refs_trans) >>
  fs[]
QED

Triviality ricf_round_label_refs:
  mcopy_label_free (fn_insts fn) /\
  ricf_function_step rule ctx fn = SOME (changed,ctx',fn') ==>
  fn_labels fn' = fn_labels fn /\
  label_refs_from (K F) (fn_insts fn) (fn_insts fn') /\
  mcopy_label_free (fn_insts fn')
Proof
  strip_tac >>
  `LIST_REL (block_label_refs_from ^mcopy_label_pred) fn.fn_blocks fn'.fn_blocks` by
    (irule (Q.INST [`R` |-> `block_label_refs_from ^mcopy_label_pred`]
       ricf_function_step_blocks_rel) >>
     first_assum (irule_at Any) >> BETA_TAC >>
     rpt gen_tac >> strip_tac >> drule_then ACCEPT_TAC ricf_block_label_refs) >>
  mp_tac (Q.SPECL [`fn.fn_blocks`, `fn'.fn_blocks`]
    (Q.INST [`P` |-> `^mcopy_label_pred`] related_block_label_refs)) >>
  fs[fn_labels_def, fn_insts_def]
QED

Triviality ricf_transform_label_refs:
  mcopy_label_free (fn_insts fn) /\
  ricf_transform_function rule meta fns rma fn = SOME fn' ==>
  fn_labels fn' = fn_labels fn /\
  label_refs_from (K F) (fn_insts fn) (fn_insts fn')
Proof
  strip_tac >>
  `mcopy_label_free (fn_insts fn') /\ fn_labels fn' = fn_labels fn /\
    label_refs_from (K F) (fn_insts fn) (fn_insts fn')` suffices_by simp[] >>
  irule (BETA_RULE (Q.INST [`keeps` |-> `\out. mcopy_label_free (fn_insts out) /\
    fn_labels out = fn_labels fn /\
    label_refs_from (K F) (fn_insts fn) (fn_insts out)`]
    ricf_transform_function_preserves)) >>
  first_assum (irule_at Any) >> simp[label_refs_refl_no_new] >>
  rpt gen_tac >> strip_tac >> drule_all ricf_round_label_refs >> strip_tac >>
  mp_tac (Q.INST [`xs` |-> `fn_insts fn`, `ys` |-> `fn_insts curr`, `zs` |-> `fn_insts next`]
    label_refs_trans_no_new) >> fs[]
QED

Theorem riacf_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding)
Proof
  irule pass_data_refs_from_insts >> rpt gen_tac >> strip_tac >>
  drule_all label_ref_input_shape >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     venomPassDispatcherTheory.fn_pass_output_def, AllCaseEqs()] >> gvs[] >>
  `mcopy_label_free (fn_insts fn)` by
    (fs[EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `!e. MEM e (fn_insts fn) ==> o2_label_positions_ok e`
       (qspec_then `i` (fn th => assume_tac (MATCH_MP th (ASSUME ``MEM i (fn_insts fn)``)))) >>
     qpat_x_assum `o2_label_positions_ok i` mp_tac >>
     simp[NoAsms, Once o2_label_positions_ok_def, ASSUME ``i.inst_opcode = MCOPY``] >>
     simp[NoAsms, Once label_positions_ok_def, ASSUME ``i.inst_opcode = MCOPY``] >>
     simp[EXISTS_MEM, combinTheory.o_DEF] >>
     qexists_tac `Label l` >> simp[stackPlanTypesTheory.is_label_operand_def]) >>
  drule_all ricf_transform_label_refs >> simp[]
QED

Theorem ru_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_RemoveUnusedVariables)
Proof
  irule pass_data_refs_from_insts >> rpt gen_tac >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     venomPassDispatcherTheory.fn_pass_output_def] >>
  gvs[removeUnusedProofsTheory.remove_unused_function_instance, ru_function_labels] >>
  rpt strip_tac >> qexists_tac `j` >> simp[] >>
  metis_tac[ru_function_insts_sublist, rich_listTheory.sublist_mem]
QED

Triviality make_ssa_output_origin:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') ==>
  ?orig. !i. MEM i (fn_insts fn') ==> origin_after_cleanup fn orig i
Proof
  strip_tac >> qpat_x_assum `make_ssa_current_fn _ _ = _` mp_tac >>
  simp[makeSsaDefsTheory.make_ssa_current_fn_def] >> Cases_on `fn_entry_label fn` >> simp[]
  >- (strip_tac >> gvs[] >> qexists_tac `I` >> rpt strip_tac >>
      irule origin_before_after >> irule origin_input_identity >> simp[]) >>
  pairarg_tac >> gvs[] >> pairarg_tac >> gvs[] >> strip_tac >> gvs[] >>
  drule_all make_ssa_current_rename_origins >> strip_tac >>
  drule origin_cleanup_blocks >>
  disch_then (qspec_then `blocks_have_leading_phi fn.fn_blocks` mp_tac) >>
  strip_tac >> qexists_tac `orig` >>
  simp[fn_insts_def, make_ssa_order_blocks_insts_mem] >>
  fs[EVERY_MEM, fn_insts_blocks_MEM] >> metis_tac[]
QED

Triviality make_ssa_fn_label_refs:
  wf_function fn /\ fn_inst_wf fn /\ ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') ==>
  label_refs_from (K F) (fn_insts fn) (fn_insts fn')
Proof
  strip_tac >> drule_all make_ssa_output_origin >> strip_tac >>
  drule_all make_ssa_current_fn_inst_wf >> strip_tac >>
  rpt strip_tac >>
  `inst_wf j` by metis_tac[fn_inst_wf_def, venomFnInstsProofsTheory.fn_insts_mem_block] >>
  first_x_assum drule >>
  simp[origin_after_cleanup_def, origin_ordinary_def, origin_phi_def] >>
  strip_tac
  >- (qexists_tac `inst` >> simp[] >>
      mp_tac (Q.INST [`i` |-> `inst`, `j` |-> `j`] label_refs_same_opcode) >>
      simp[] >> impl_tac
      >- (qpat_assum `MAP _ j.inst_operands = inst.inst_operands` (SUBST1_TAC o SYM) >>
          simp[LIST_REL_MAP1, combinTheory.o_DEF] >>
          irule LIST_REL_refl >> Cases >> simp[]) >>
      rpt strip_tac >> first_x_assum drule_all >> simp[])
  >- (`?i. MEM i (fn_insts fn)` by
        (Cases_on `fn.fn_blocks` >> fs[wf_function_def, fn_has_entry_def] >>
         `bb_well_formed h` by metis_tac[] >>
         Cases_on `h.bb_instructions` >> fs[bb_well_formed_def] >>
         qexists_tac `h'` >> simp[fn_insts_def, fn_insts_blocks_def]) >>
      qexists_tac `i` >> simp[inst_value_operands_def]) >>
  qexists_tac `inst` >>
  gvs[inst_value_operands_def, inst_wf_def, phi_well_formed_value_no_label]
QED

(* The walk member supplies ir_supply_inst_ok at positions 2 and 10.
   Position 39 uses the later consumer's incoming supply. *)
Theorem make_ssa_data_refs_ok:
  !observed s fn out resolved.
    fn_pass_step rpolicy (CFP_Simple VP_MakeSSA) observed s fn out /\
    o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s /\
    resolve_label_map out.fpo_label_map = SOME resolved ==>
    (!l. MEM l (fn_labels out.fpo_function) /\ ~MEM l (fn_labels fn) ==>
         ~MEM l s.irs_used_labels /\ ~reserved_label l) /\
    (!inst l. MEM inst (fn_insts out.fpo_function) /\
              MEM (Label l) (inst_value_operands inst) ==>
       l = "code_end" \/
       ?inst0. MEM inst0 (fn_insts fn) /\
               MEM (Label l) (inst_value_operands inst0)) /\
    (!inst sel ops l.
       MEM inst (fn_insts out.fpo_function) /\ inst.inst_opcode = DJMP /\
       inst.inst_operands = sel :: ops /\ MEM (Label l) ops ==>
       ?inst0 sel0 ops0 l0.
         MEM inst0 (fn_insts fn) /\ inst0.inst_opcode = DJMP /\
         inst0.inst_operands = sel0 :: ops0 /\ MEM (Label l0) ops0 /\
         l = relabel_label (resolved ++ out.fpo_data_relabels) l0) /\
    EVERY (\e. MEM (FST e) (fn_labels fn) /\ FST e <> fn.fn_name)
      (resolved ++ out.fpo_data_relabels)
Proof
  rpt gen_tac >> strip_tac >> drule_all label_ref_input_shape >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     pairTheory.pair_case_eq] >>
  gvs[unitLabelMapTheory.resolve_label_map_def, unitLabelMapTheory.resolve_label_entries_def,
      relabel_label_nil] >>
  `ir_supply_covers_fn s fn` by
    (mp_tac (Q.INST [`s` |-> `s`, `unit` |-> `observed`] ir_supply_covers_unit_member) >> simp[]) >>
  drule make_ssa_current_fn_labels >> simp[GSYM fn_labels_def] >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`, `fn'` |-> `fn'`,
    `s` |-> `s`, `s'` |-> `s''`] make_ssa_fn_label_refs) >> simp[] >> strip_tac >>
  rpt strip_tac >> first_x_assum drule >> strip_tac
  >- (DISJ2_TAC >> qexists_tac `i` >> simp[]) >>
  qexists_tac `i` >> simp[] >> first_x_assum drule_all >> simp[]
QED

Theorem make_ssa_pass_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_MakeSSA)
Proof
  rewrite_tac[pass_data_refs_ok_def, make_ssa_data_refs_ok]
QED

(* AlgebraicOptimization's value part, the operand-origin fact:
   ao_handle_offset_inst moves the label of ADD [Label l; Lit d] into
   OFFSET [Lit d; Label l], a value operand under the same name. *)
Triviality ao_offset_label_refs:
  inst_label_refs_from (K F) i (algebraicOptDefs$ao_handle_offset_inst i)
Proof
  Cases_on `i.inst_opcode = ADD` >>
  simp[algebraicOptDefsTheory.ao_handle_offset_inst_def] >>
  Cases_on `i.inst_operands` >> simp[] >>
  Cases_on `h` >> simp[] >> Cases_on `t` >> simp[] >>
  Cases_on `h` >> simp[] >> Cases_on `t'` >>
  simp[inst_value_operands_def, DISJ_COMM]
QED

Triviality ao_main_inst_label_refs:
  (!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
     ~stackPlanTypes$is_label_operand op) /\
  MEM j (algebraicOptDefs$ao_transform_inst dfg ra lbl idx targets fr i) ==>
  inst_label_refs_from (K F) i j
Proof
  strip_tac >>
  Cases_on `MEM i.inst_opcode [JMP; JNZ; DJMP; PHI; INVOKE]`
  >- (`j = algebraicOptDefs$ao_resolve_iszero_inst targets i` by
        (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >>
         fs[algebraicOptShapeProofsTheory.ao_transform_inst_residual_singleton]) >>
      qpat_x_assum `j = _` SUBST1_TAC >>
      pure_rewrite_tac [algebraicOptDefsTheory.ao_resolve_iszero_inst_def] >>
      irule label_refs_map_operands >>
      metis_tac[algebraicOptShapeProofsTheory.ao_resolve_iszero_op_label]) >>
  fs[MEM] >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      drule_all algebraicOptShapeProofsTheory.ao_transform_inst_labels >>
      simp[pred_setTheory.SUBSET_DEF, irSupplyTheory.inst_ir_labels_def,
           irSupplyTheory.MEM_operand_ir_labels] >>
      disch_then (qspec_then `l` mp_tac) >>
      `MEM (Label l) j.inst_operands` by
        metis_tac[o2CfgNormShapeTheory.value_operands_subset] >>
      Cases_on `i.inst_opcode` >> gvs[inst_value_operands_def]) >>
  `!k. is_terminator k.inst_opcode ==>
      algebraicOptDefs$ao_transform_inst dfg ra lbl idx targets fr k =
      [algebraicOptDefs$ao_resolve_iszero_inst targets k]` by
    metis_tac[algebraicOptShapeProofsTheory.ao_transform_inst_control_owner] >>
  Cases_on `is_terminator i.inst_opcode`
  >- gvs[algebraicOptShapeProofsTheory.ao_resolve_iszero_inst_fields] >>
  drule_all (Q.INST [`inst` |-> `i`]
    algebraicOptShapeProofsTheory.ao_transform_inst_noncontrol) >>
  disch_then (qspecl_then [`targets`, `ra`, `lbl`, `idx`, `fr`, `dfg`]
    (mp_tac o CONJUNCT2)) >>
  simp[EVERY_MEM] >> disch_then drule >>
  rpt strip_tac >> gvs[is_terminator_def]
QED

Triviality ao_cmp_inst_label_refs:
  fn_inst_ids_distinct fn /\ MEM i (fn_insts fn) /\
  set insts SUBSET set (fn_insts fn) /\
  algebraicOptDefs$ao_cmp_flip_scan (dfgDefs$dfg_build_function fn)
    insts = (flips,removes,inserts) /\
  MEM j (algebraicOptDefs$ao_cmp_flip_apply_inst flips removes named i) ==>
  inst_label_refs_from (K F) i j
Proof
  strip_tac >>
  Cases_on `ALOOKUP flips i.inst_id`
  >- (Cases_on `MEM i.inst_id removes`
      >- (`i.inst_opcode = ISZERO` by
            (drule_all algebraicOptWfProofsTheory.ao_cmp_flip_scan_lookup_safety >>
             metis_tac[]) >>
          gvs[algebraicOptDefsTheory.ao_cmp_flip_apply_inst_def,
              inst_value_operands_def]) >>
      Cases_on `ALOOKUP named i.inst_id` >>
      gvs[algebraicOptDefsTheory.ao_cmp_flip_apply_inst_def] >>
      PairCases_on `x` >> gvs[algebraicOptDefsTheory.ao_cmp_flip_apply_inst_def] >>
      Cases_on `i.inst_opcode` >> simp[inst_value_operands_def, phi_value_operands_def]) >>
  PairCases_on `x` >>
  imp_res_tac alistTheory.ALOOKUP_MEM >>
  drule_all algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_flip_origin >>
  strip_tac >> rename1 `src.inst_id = i.inst_id` >>
  `MEM src (fn_insts fn)` by fs[pred_setTheory.SUBSET_DEF] >>
  `src = i` by metis_tac[algebraicOptSupplyProofsTheory.ao_fn_inst_id_injective] >>
  gvs[algebraicOptDefsTheory.ao_cmp_flip_apply_inst_def, passSharedDefsTheory.is_comparator_def] >>
  gvs[passSharedDefsTheory.flip_comparison_opcode_def, inst_value_operands_def]
QED

Triviality ao_cmp_function_label_refs:
  fn_inst_ids_distinct fn /\
  set insts SUBSET set (fn_insts fn) /\
  algebraicOptDefs$ao_cmp_flip_function_supply
    (dfgDefs$dfg_build_function fn) s insts fn = (fn',s') ==>
  fn_labels fn' = fn_labels fn /\
  label_refs_from (K F) (fn_insts fn) (fn_insts fn')
Proof
  Cases_on `algebraicOptDefs$ao_cmp_flip_scan (dfgDefs$dfg_build_function fn) insts` >>
  PairCases_on `r` >>
  rename1 `algebraicOptDefs$ao_cmp_flip_scan _ _ = (flips,removes,inserts)` >>
  Cases_on `NULL flips` >>
  simp[algebraicOptDefsTheory.ao_cmp_flip_function_supply_def,
       pairTheory.pair_case_eq] >> strip_tac
  >- (gvs[] >> rpt strip_tac >> qexists_tac `j` >> simp[]) >>
  gvs[algebraicOptDefsTheory.ao_cmp_flip_apply_fn_def, fn_labels_def,
      MAP_MAP_o, combinTheory.o_DEF, label_refs_refl] >>
  simp[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff, MEM_FLAT, MEM_MAP] >>
  rpt strip_tac >> gvs[MEM_FLAT, MEM_MAP] >>
  rename1 `MEM j (algebraicOptDefs$ao_cmp_flip_apply_inst _ _ _ src)` >>
  rename1 `MEM src src_bb.bb_instructions` >>
  `MEM src (fn_insts fn)` by
    (simp[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
     qexists_tac `src_bb` >> simp[]) >>
  drule_all ao_cmp_inst_label_refs >> strip_tac >>
  qexists_tac `src` >>
  conj_tac >- (qexists_tac `src_bb` >> simp[]) >>
  simp[] >> rpt strip_tac >> first_x_assum drule_all >> simp[]
QED

Triviality ao_main_blocks_label_refs:
  fn_inst_ids_distinct fn /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  (!v chain op. MEM (v,chain) targets /\ MEM op chain ==>
     ~stackPlanTypes$is_label_operand op) /\
  FOLDL (algebraicOptDefs$ao_visit ra targets) (fn,s) ps = (fn',s') ==>
  label_refs_from (K F) (fn_insts fn) (fn_insts fn')
Proof
  strip_tac >>
  mp_tac (Q.INST [`ra` |-> `ra`, `targets` |-> `targets`,
    `Q` |-> `\ps g t. label_refs_from (K F) (fn_insts fn) (fn_insts g)`]
    (Q.SPECL [`ps`,`fn`,`s`,`fn'`,`s'`] algebraicOptShapeProofsTheory.ao_fold_ids)) >>
  impl_tac >- (asm_simp_tac bool_ss [Q.INST [`extra` |-> `K F`] label_refs_refl] >>
    map_every qx_gen_tac [`p`,`g`,`t`,`g'`,`t'`] >> strip_tac >>
    simp_tac bool_ss [combinTheory.K_THM, OR_CLAUSES] >> match_mp_tac (Q.INST [`ys` |-> `fn_insts g`] label_refs_trans_no_new) >> conj_tac >- fs[] >>
    PairCases_on `p` >> Cases_on `FIND (\i. i.inst_id = p2) (fn_insts g)` >- (gvs[algebraicOptDefsTheory.ao_visit_def] >> metis_tac[]) >>
    rename1 `FIND _ _ = SOME i` >> Cases_on `ao_alloc_fresh t` >> rename1 `ao_alloc_fresh t = (fr,u)` >>
    qabbrev_tac `live = ao_live_targets (dfg_build_function g) targets` >>
    qabbrev_tac `d = dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] g)` >>
    qabbrev_tac `out = ao_transform_inst d ra p0 p1 live fr i` >> qabbrev_tac `mid = ao_put p2 out g` >>
    `fn_insts mid = FLAT (MAP (\j. if j.inst_id = p2 then out else [j]) (fn_insts g))` by
      simp[Abbr `mid`, algebraicOptDefsTheory.ao_put_def, fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
           MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT, rich_listTheory.FLAT_FLAT] >>
    drule_then assume_tac venomInstTheory.FIND_MEM >>
    `label_refs_from (K F) (fn_insts g) (fn_insts mid)` by
      (qpat_assum `fn_insts mid = _` SUBST1_TAC >> simp_tac bool_ss [MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
       map_every qx_gen_tac [`j`,`k`] >> strip_tac >>
       Cases_on `k.inst_id = p2` >- (qexists_tac `i` >> simp[] >>
         mp_tac (Q.INST [`dfg` |-> `d`, `targets` |-> `live`, `lbl` |-> `p0`, `idx` |-> `p1`] ao_main_inst_label_refs) >>
         impl_tac >- (fs[Abbr `out`, Abbr `live`] >> rpt strip_tac >> drule_then assume_tac alistTheory.ALOOKUP_MEM >>
           fs[algebraicOptDefsTheory.ao_live_targets_def,MEM_FILTER] >> res_tac) >> simp[] >> metis_tac[]) >>
       qexists_tac `k` >> gvs[] >> metis_tac[]) >>
    match_mp_tac (Q.INST [`ys` |-> `fn_insts mid`] label_refs_trans_no_new) >> conj_tac >- fs[] >>
    `ao_cmp_flip_function_supply (dfg_build_function mid) u out mid = (g',t')` by
      (fs[algebraicOptDefsTheory.ao_visit_def, LET_THM, Abbr `mid`] >> metis_tac[algebraicOptCmpScanProofsTheory.ao_visit_flip_dfg, markerTheory.Abbrev_def]) >>
    `ao_rewrite_layout i fr out` by
      (drule algebraicOptSupplyProofsTheory.ao_alloc_fresh_props >>
       simp[Abbr `out`, algebraicOptShapeProofsTheory.ao_transform_inst_layout]) >>
    `fn_inst_ids_distinct mid` by (simp[Abbr `mid`] >> metis_tac[algebraicOptShapeProofsTheory.ao_put_ids_distinct]) >>
    `set out SUBSET set (fn_insts mid)` by
      (drule venomInstTheory.FIND_P >> simp[pred_setTheory.SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
       rpt strip_tac >> qexists_tac `i` >> simp[]) >>
    drule_all ao_cmp_function_label_refs >> simp[]) >> simp[]
QED

Triviality ao_post_flip_label_refs:
  inst_label_refs_from (K F) i (algebraicOptDefs$ao_post_flip_cmp_inst i)
Proof
  Cases_on `i.inst_operands` >> simp[algebraicOptDefsTheory.ao_post_flip_cmp_inst_def] >>
  Cases_on `t` >> simp[algebraicOptDefsTheory.ao_post_flip_cmp_inst_def] >>
  Cases_on `t'` >> simp[algebraicOptDefsTheory.ao_post_flip_cmp_inst_def] >>
  IF_CASES_TAC >> gvs[passSharedDefsTheory.is_comparator_def,
                     passSharedDefsTheory.flip_comparison_opcode_def] >>
  simp[inst_value_operands_def, DISJ_COMM]
QED

Triviality ao_function_label_refs:
  wf_function fn /\ EVERY o2_label_positions_ok (fn_insts fn) /\
  EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn) /\
  algebraicOptDefs$ao_transform_function_supply s fn = (fn',s') ==>
  fn_labels fn' = fn_labels fn /\ label_refs_from (K F) (fn_insts fn) (fn_insts fn')
Proof
  strip_tac >> qabbrev_tac `fn0 = fn with fn_blocks :=
    MAP (\bb. bb with bb_instructions := MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` >>
  qabbrev_tac `targets = ao_compute_fn_iszero_targets fn0` >>
  `fn_insts fn0 = MAP ao_handle_offset_inst (fn_insts fn)` by simp[Abbr `fn0`, ao_offset_function_insts] >>
  `label_refs_from (K F) (fn_insts fn) (fn_insts fn0)` by
    (qpat_assum `fn_insts fn0 = _` SUBST1_TAC >>
     match_mp_tac label_refs_map >> gen_tac >> disch_tac >>
     ACCEPT_TAC ao_offset_label_refs) >>
  `fn_inst_ids_distinct fn0 /\ EVERY (\i. i.inst_id < s.irs_next_inst) (fn_insts fn0)` by
    (qpat_assum `Abbrev (fn0 = _)` (mp_tac o MATCH_MP ao_offset_function_ids_outputs o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     strip_tac >> gvs[wf_function_def, algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt] >>
     fs[EVERY_MAP, combinTheory.o_DEF, algebraicOptShapeProofsTheory.ao_handle_offset_inst_shape]) >>
  `!v chain op. MEM (v,chain) targets /\ MEM op chain ==> ~stackPlanTypes$is_label_operand op` by
    (simp[Abbr `targets`, algebraicOptDefsTheory.ao_compute_fn_iszero_targets_def] >>
     rpt strip_tac >> rename1 `MEM (key,ops) (ao_compute_iszero_targets _)` >>
     mp_tac (Q.INST [`insts` |-> `fn_insts fn0`, `targets` |-> `[(key:string, ops:operand list)]`]
       ao_compute_iszero_targets_no_labels) >>
     fs[EVERY_MEM, MEM_MAP, PULL_EXISTS, alistTheory.ALOOKUP_def, pred_setTheory.SUBSET_DEF] >>
     qexists_tac `op` >> simp[] >> rpt strip_tac >>
     irule ao_handle_offset_label_positions >> res_tac) >>
  qpat_x_assum `ao_transform_function_supply _ _ = _` mp_tac >>
  rewrite_tac[algebraicOptDefsTheory.ao_transform_function_supply_def, LET_THM] >>
  qpat_assum `Abbrev (fn0 = _)` (fn th => rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_assum `Abbrev (targets = _)` (fn th => rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  Cases_on `FOLDL (ao_visit (range_analyze fn) targets) (fn0,s) (ao_places fn0)` >>
  simp[] >> strip_tac >> drule ao_transform_blocks_supply_labels >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn0`, `fn'` |-> `q`, `s'` |-> `r`, `ra` |-> `range_analyze fn`,
    `ps` |-> `ao_places fn0`] ao_main_blocks_label_refs) >> simp[] >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  conj_tac >- gvs[algebraicOptDefsTheory.ao_post_flip_cmp_function_def, fn_labels_def, MAP_MAP_o, combinTheory.o_DEF, Abbr `fn0`] >>
  `label_refs_from (K F) (fn_insts q) (fn_insts (ao_post_flip_cmp_function q))` by
    (rewrite_tac[algebraicOptSsaCmpProofsTheory.ao_post_cmp_function_insts] >>
     match_mp_tac label_refs_map >> gen_tac >> disch_tac >> ACCEPT_TAC ao_post_flip_label_refs) >>
  match_mp_tac (Q.INST [`ys` |-> `fn_insts q`] label_refs_trans_no_new) >> conj_tac
  >- (match_mp_tac (Q.INST [`ys` |-> `fn_insts fn0`] label_refs_trans_no_new) >> fs[]) >>
  gvs[]
QED

Triviality ao_pass_label_refs:
  fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context ==>
  out.fpo_label_map = [] /\ out.fpo_data_relabels = [] /\
  fn_labels out.fpo_function = fn_labels fn /\
  label_refs_from (K F) (fn_insts fn) (fn_insts out.fpo_function)
Proof
  strip_tac >> drule_all label_ref_input_shape >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     pairTheory.pair_case_eq] >>
  gvs[venomPassDispatcherTheory.fn_pass_output_def] >>
  drule_all ao_function_label_refs >> simp[]
QED

Theorem ao_value_labels_from_input:
  fn_pass_step rpolicy (CFP_Simple VP_AlgebraicOptimization) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\
  MEM inst (fn_insts out.fpo_function) /\
  MEM (Label l) (inst_value_operands inst) ==>
  ?inst0. MEM inst0 (fn_insts fn) /\ MEM (Label l) (inst_value_operands inst0)
Proof
  strip_tac >> drule_all ao_pass_label_refs >> strip_tac >>
  first_x_assum drule >> simp[] >> metis_tac[]
QED

(* From pass_data_refs_ok_class, its other three parts for the pass and
   ao_value_labels_from_input. *)
Theorem ao_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_AlgebraicOptimization)
Proof
  irule pass_data_refs_ok_class >> rpt gen_tac >> strip_tac >>
  drule_all ao_pass_label_refs >> strip_tac >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> strip_tac >> metis_tac[]) >>
  metis_tac[ao_value_labels_from_input]
QED

(* LowerDload: its one new value label is "code_end", the definition's
   named exception; it reserves the name in the supply. *)
Triviality ld_inst_label_refs:
  lowerDloadDefs$lower_dload_inst_supply s i = (js,s') ==>
  label_refs_from ($= "code_end") [i] js
Proof
  Cases_on `i.inst_opcode = DLOAD`
  >- (simp[lowerDloadDefsTheory.lower_dload_inst_supply_def, AllCaseEqs()] >>
      rpt strip_tac >> gvs[inst_value_operands_def] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = DLOADBYTES` >>
  simp[lowerDloadDefsTheory.lower_dload_inst_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[inst_value_operands_def] >> metis_tac[]
QED

Triviality ld_insts_label_refs:
  !xs s ys s'.
    lowerDloadDefs$lower_dload_insts_supply s xs = (ys,s') ==>
    label_refs_from ($= "code_end") xs ys
Proof
  Induct >> simp[Once lowerDloadDefsTheory.lower_dload_insts_supply_def,
                 pairTheory.pair_case_eq] >>
  rpt strip_tac >> gvs[]
  >- (drule_all ld_inst_label_refs >> simp[] >> strip_tac >>
      qexists_tac `h` >> simp[] >> rpt strip_tac >>
      first_x_assum drule_all >> simp[]) >>
  first_x_assum (drule_all_then (qx_choose_then `src` strip_assume_tac)) >>
  qexists_tac `src` >> simp[] >> rpt strip_tac >>
  first_x_assum drule_all >> simp[]
QED

Triviality ld_blocks_label_refs:
  !bbs s bbs' s'.
    lowerDloadDefs$lower_dload_blocks_supply s bbs = (bbs',s') ==>
    label_refs_from ($= "code_end") (fn_insts_blocks bbs) (fn_insts_blocks bbs')
Proof
  Induct >> simp[Once lowerDloadDefsTheory.lower_dload_blocks_supply_def,
                 lowerDloadDefsTheory.lower_dload_block_supply_def,
                 pairTheory.pair_case_eq, fn_insts_blocks_def] >>
  rpt gen_tac >> strip_tac >> gvs[fn_insts_blocks_def, Excl "MEM_APPEND"] >>
  rename1 `lowerDloadDefs$lower_dload_insts_supply s _ = (insts,mid)` >>
  rename1 `lowerDloadDefs$lower_dload_blocks_supply mid _ = (tail,s')` >>
  mp_tac (Q.INST [`xs` |-> `h.bb_instructions`, `ys` |-> `insts`,
    `us` |-> `fn_insts_blocks bbs`, `vs` |-> `fn_insts_blocks tail`,
    `extra` |-> `$= "code_end"`] label_refs_from_append) >>
  impl_tac
  >- (conj_tac
      >- (mp_tac (Q.SPECL [`h.bb_instructions`, `s`, `insts`, `mid`]
            ld_insts_label_refs) >> simp[]) >>
      first_x_assum (qspecl_then [`mid`, `tail`, `s'`] mp_tac) >> simp[]) >>
  simp[]
QED

Theorem lower_dload_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_LowerDload)
Proof
  simp[pass_data_refs_ok_def, fn_pass_step_def] >>
  rpt gen_tac >> strip_tac >>
  fs[venomPassDispatcherTheory.execute_configured_fn_pass_def,
     pairTheory.pair_case_eq] >>
  gvs[unitLabelMapTheory.resolve_label_map_def,
      unitLabelMapTheory.resolve_label_entries_def] >>
  drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >>
  strip_tac >> simp[] >>
  qpat_x_assum `lowerDloadDefs$lower_dload_function_supply _ _ = _` mp_tac >>
  simp[lowerDloadDefsTheory.lower_dload_function_supply_def, pairTheory.pair_case_eq] >>
  strip_tac >> gvs[] >>
  drule ld_blocks_label_refs >> simp[fn_insts_def] >> strip_tac >>
  conj_tac >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >> metis_tac[]
QED

(* Data-reference preservation for the remaining O2 passes. *)

Triviality fmp_lower_inst_data_origin:
  fmp_lower_inst infos ctx runner su i = SOME (ys,su') /\ MEM j ys ==>
  inst_label_refs_from (K F) i j
Proof
  strip_tac >>
  gvs[fmpLowerDefsTheory.fmp_lower_inst_def, AllCaseEqs(), mk_inst_def] >>
  simp[inst_value_operands_def] >> rpt strip_tac >> gvs[]
  >- metis_tac[APPEND_FRONT_LAST, NULL_EQ, MEM_APPEND, MEM]
  >- metis_tac[APPEND_FRONT_LAST, NULL_EQ, MEM_APPEND, MEM] >>
  drule fmpLowerDefsTheory.fmp_resolve_invoke_some >> strip_tac >>
  gvs[inst_value_operands_def] >>
  qpat_x_assum `MEM (Label _) (if _ then _ else _)` mp_tac >>
  IF_CASES_TAC >> simp[]
QED

Overload fmp_data_origin[local] = ``\src j.
  (!l. MEM (Label l) (inst_value_operands j) ==>
       ?i. MEM i (fn_insts src) /\ MEM (Label l) (inst_value_operands i)) /\
  (!sel ops l. j.inst_opcode = DJMP /\ j.inst_operands = sel :: ops /\ MEM (Label l) ops ==>
       ?i sel0 ops0. MEM i (fn_insts src) /\ i.inst_opcode = DJMP /\
                    i.inst_operands = sel0 :: ops0 /\ MEM (Label l) ops0)``

Triviality fmp_label_free_origin:
  (!l. ~MEM (Label l) j.inst_operands) ==> fmp_data_origin src j
Proof
  metis_tac[value_operands_subset, MEM]
QED

Triviality fmp_function_data_origin:
  fmp_lower_function ctx su fn = SOME (dst,su') ==>
  EVERY (fmp_data_origin fn) (fn_insts dst)
Proof
  strip_tac >>
  drule (Q.INST [`P` |-> `fmp_data_origin fn`] fmp_lower_function_every) >>
  disch_then irule >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
  rpt conj_tac
  >~ [`fmp_emit_restores _ _ _ = _`]
  >- (rpt strip_tac >> drule fmp_emit_restores_restrictions >>
      simp[EVERY_MEM] >> strip_tac >> gen_tac >> strip_tac >>
      irule fmp_label_free_origin >> metis_tac[])
  >~ [`fmp_make_entry_roots _ _ _ _ _ = SOME _`]
  >- (rpt gen_tac >> strip_tac >> irule fmp_label_free_origin >>
      drule_all fmpEntryRootPhaseTheory.fmp_make_entry_roots_bound >>
      disch_then (qspec_then `eom` strip_assume_tac) >> simp[])
  >~ [`fmp_make_root_layout _ _ _ _ _ = SOME _`]
  >- (rpt strip_tac >> drule fmp_make_root_layout_restrictions >>
      simp[EVERY_MEM, MEM_APPEND] >> strip_tac >> gen_tac >> strip_tac >>
      irule fmp_label_free_origin >> metis_tac[])
  >~ [`fmp_lower_inst _ _ _ _ _ = SOME _`]
  >- (simp[EVERY_MEM] >> rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
      drule_all fmp_lower_inst_data_origin >> simp[] >> strip_tac >>
      conj_tac >> rpt strip_tac >> first_x_assum drule_all >> metis_tac[]) >>
  simp[EVERY_MEM] >> metis_tac[]
QED

(* The erase/lower walk retains block labels and tracks value and listed
   label operands separately through each instruction expansion. *)
Theorem fmp_lower_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_FmpLowering)
Proof
  irule pass_data_refs_ok_class >> rpt gen_tac >> strip_tac >>
  gvs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
      AllCaseEqs()] >>
  drule venomPassDispatcherTheory.fmp_lower_function_with_restores_strip >> strip_tac >>
  drule fmpStepLayoutTheory.fmp_lower_function_preserves_labels >> simp[] >> strip_tac >>
  drule fmp_function_data_origin >>
  simp[EVERY_MEM, fmpRestoreErasePropsTheory.strip_dalloca_restores_insts, MEM_FILTER] >>
  strip_tac >> rpt strip_tac >> first_x_assum drule >> strip_tac >> metis_tac[]
QED

Theorem scfg_collapse_every[local]:
  (!old new i. P i /\ i.inst_opcode = PHI ==> P (subst_label_inst old new i)) /\
  (!old new i. P i /\ is_terminator i.inst_opcode ==>
              P (canon_jnz_inst (subst_label_inst old new i))) /\
  (!a b i. P i ==> P (update_phi_bypass a b i)) ==>
  !f lm vis lbl. EVERY P (fn_insts f) ==>
  EVERY P (fn_insts (FST (collapse_dfs f lm vis lbl)))
Proof
  strip_tac >> ho_match_mp_tac collapse_dfs_preserves_predicate >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> irule do_merge_jump_every >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> irule chain_merge_every >> metis_tac[]
QED

Theorem scfg_round_every[local]:
  (!ps i. P i ==> P (fix_phi_inst ps i)) /\
  (!old new i. P i /\ i.inst_opcode = PHI ==> P (subst_label_inst old new i)) /\
  (!old new i. P i /\ is_terminator i.inst_opcode ==>
              P (canon_jnz_inst (subst_label_inst old new i))) /\
  (!a b i. P i ==> P (update_phi_bypass a b i)) /\
  (!lm i. P i ==> P (subst_block_labels_inst lm i)) /\
  EVERY P (fn_insts f) ==>
  EVERY P (fn_insts (FST (simplify_cfg_round_with_labels f)))
Proof
  strip_tac >>
  `EVERY P (fn_insts (fix_all_phis (remove_unreachable_blocks f)))` by
    metis_tac[fix_all_phis_every, remove_unreachable_blocks_every] >>
  simp[NoAsms, simplify_cfg_round_with_labels_def] >>
  Cases_on `fn_entry_label f` >> simp[] >>
  rename1 `fn_entry_label f = SOME entry` >>
  Cases_on `collapse_dfs (fix_all_phis (remove_unreachable_blocks f)) [] [] entry` >>
  rename1 `collapse_dfs _ _ _ _ = (g,rest)` >> Cases_on `rest` >>
  rename1 `collapse_dfs _ _ _ _ = (g,rels,vis)` >> simp[] >>
  `EVERY P (fn_insts g)` by
    metis_tac[scfg_collapse_every, pairTheory.FST] >>
  irule fix_all_phis_every >> simp[] >>
  irule remove_unreachable_blocks_every >>
  Cases_on `rels = []` >> simp[] >>
  irule subst_block_labels_fn_every >> simp[]
QED

Theorem scfg_iter_every[local]:
  (!ps i. P i ==> P (fix_phi_inst ps i)) /\
  (!old new i. P i /\ i.inst_opcode = PHI ==> P (subst_label_inst old new i)) /\
  (!old new i. P i /\ is_terminator i.inst_opcode ==>
              P (canon_jnz_inst (subst_label_inst old new i))) /\
  (!a b i. P i ==> P (update_phi_bypass a b i)) /\
  (!lm i. P i ==> P (subst_block_labels_inst lm i)) ==>
  !n f. EVERY P (fn_insts f) ==>
  EVERY P (fn_insts (FST (simplify_cfg_iter_with_labels n f)))
Proof
  strip_tac >> Induct >- simp[simplify_cfg_iter_with_labels_def] >>
  rpt gen_tac >> strip_tac >>
  simp[simplify_cfg_iter_with_labels_def] >>
  Cases_on `simplify_cfg_round_with_labels f` >>
  rename1 `simplify_cfg_round_with_labels f = (g,rels)` >> simp[] >>
  Cases_on `g.fn_blocks = f.fn_blocks` >> simp[] >>
  `EVERY P (fn_insts g)` by metis_tac[scfg_round_every, pairTheory.FST] >>
  Cases_on `simplify_cfg_iter_with_labels n g` >> gvs[] >>
  first_x_assum (qspec_then `g` mp_tac) >> simp[]
QED

Theorem scfg_instruction_origin[local]:
  simplify_cfg_fn_with_labels src = (dst,rels) /\ MEM i (fn_insts dst) ==>
  is_terminator i.inst_opcode \/ i.inst_opcode = PHI \/
  i.inst_opcode = NOP \/ i.inst_opcode = ASSIGN \/ MEM i (fn_insts src)
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `\j. is_terminator j.inst_opcode \/
    j.inst_opcode = PHI \/ j.inst_opcode = NOP \/ j.inst_opcode = ASSIGN \/
    MEM j (fn_insts src)`] scfg_iter_every) >>
  BETA_TAC >> impl_tac
  >- (rpt conj_tac
      >- (map_every qx_gen_tac [`ps`,`inst`] >> Cases_on `inst.inst_opcode = PHI` >>
          simp[fix_phi_inst_def] >>
          Cases_on `filter_phi_ops ps inst.inst_operands` >> simp[] >>
          rename1 `filter_phi_ops ps inst.inst_operands = op0::ops` >>
          Cases_on `ops` >> simp[] >>
          rename1 `filter_phi_ops ps inst.inst_operands = op0::op1::ops` >>
          Cases_on `ops` >> simp[])
      >- simp[subst_label_inst_def]
      >- (rpt gen_tac >> disch_then (assume_tac o CONJUNCT2) >> disj1_tac >>
          ho_match_mp_tac canon_jnz_inst_opcode_property >>
          simp[subst_label_inst_def, is_terminator_def])
      >- (map_every qx_gen_tac [`al`,`bl`,`inst`] >> Cases_on `inst.inst_opcode = PHI` >>
          simp[update_phi_bypass_def]) >>
      map_every qx_gen_tac [`lm`,`inst`] >> Cases_on `is_block_label_opcode inst.inst_opcode` >>
      fs[subst_block_labels_inst_def, subst_label_map_inst_def,
         is_block_label_opcode_def]) >>
  disch_then (qspecl_then [`LENGTH src.fn_blocks`,`src`] mp_tac) >>
  fs[GSYM simplify_cfg_fn_with_labels_def, EVERY_MEM]
QED

Theorem scfg_chronological_lookup[local]:
  !rels l next.
    chronological_label_map rels /\ ALOOKUP rels l = SOME next ==>
    relabel_label rels l = relabel_label rels next
Proof
  Induct >- simp[] >>
  rpt gen_tac >> rename1 `chronological_label_map (e::rels) /\ _ ==> _` >>
  PairCases_on `e` >> rename1 `chronological_label_map ((a,b)::rels) /\ _ ==> _` >>
  simp[chronological_label_map_def, alistTheory.ALOOKUP_def] >> strip_tac >>
  Cases_on `l = a` >> fs[relabel_label_def] >>
  `MEM (l,next) rels` by metis_tac[alistTheory.ALOOKUP_MEM] >>
  `next <> a` by (fs[MEM_MAP] >> metis_tac[pairTheory.SND]) >>
  gvs[] >> first_x_assum drule_all >> simp[]
QED

Theorem scfg_resolved_fuel_value[local]:
  !fuel rels seen l terminal.
    chronological_label_map rels /\
    resolve_label_fuel rels seen fuel l = SOME terminal ==>
    terminal = relabel_label rels l /\ ~MEM terminal (MAP FST rels)
Proof
  Induct >> simp[unitLabelMapTheory.resolve_label_fuel_def] >>
  rpt gen_tac >> Cases_on `ALOOKUP rels l` >> simp[AllCaseEqs()]
  >- metis_tac[alistTheory.ALOOKUP_NONE, relabel_label_avoids_sources]
  >- metis_tac[alistTheory.ALOOKUP_NONE, relabel_label_avoids_sources] >>
  rpt strip_tac >>
  drule_all scfg_chronological_lookup >> metis_tac[]
QED

Theorem scfg_resolved_entries_values[local]:
  !entries rels fuel resolved.
    chronological_label_map rels /\
    resolve_label_entries rels fuel entries = SOME resolved ==>
    EVERY (\p. SND p = relabel_label rels (FST p) /\
                ~MEM (SND p) (MAP FST rels)) resolved
Proof
  Induct >- simp[unitLabelMapTheory.resolve_label_entries_def] >>
  rpt gen_tac >> rename1 `_ /\ resolve_label_entries rels fuel (e::entries) = _ ==> _` >>
  PairCases_on `e` >>
  simp[unitLabelMapTheory.resolve_label_entries_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[scfg_resolved_fuel_value]
QED

Theorem scfg_resolved_fold[local]:
  !resolved raw l.
    EVERY (\p. SND p = relabel_label raw (FST p) /\
                ~MEM (SND p) (MAP FST raw)) resolved /\
    (!a. MEM a (MAP FST resolved) ==> MEM a (MAP FST raw)) /\
    MEM l (MAP FST resolved) ==>
    relabel_label resolved l = relabel_label raw l
Proof
  Induct >- simp[] >>
  rpt gen_tac >> rename1 `_ ==> relabel_label (e::resolved) l = _` >>
  PairCases_on `e` >> rename1 `_ ==> relabel_label ((a,b)::resolved) l = _` >>
  pure_once_rewrite_tac[o2DataLabelRefsTheory.relabel_label_cons] >>
  simp[combinTheory.o_THM, Q.SPEC `[(a,b)]` relabel_label_def] >> strip_tac >>
  Cases_on `l = a`
  >- (gvs[] >> irule relabel_label_avoids_sources >> metis_tac[]) >>
  gvs[] >> (metis_tac [relabel_label_avoids_sources])
QED

Theorem scfg_resolve_label_map_relabel[local]:
  chronological_label_map raw /\ resolve_label_map raw = SOME resolved ==>
  relabel_label resolved l = relabel_label raw l
Proof
  strip_tac >> drule_then assume_tac unitLabelMapIdentityTheory.resolve_label_map_sources >>
  Cases_on `MEM l (MAP FST raw)`
  >- (irule scfg_resolved_fold >> simp[] >>
      fs[unitLabelMapTheory.resolve_label_map_def, AllCaseEqs()] >>
      metis_tac[scfg_resolved_entries_values]) >>
  simp[relabel_label_avoids_sources]
QED

Theorem scfg_try_bypass_pair_inv[local]:
  (!f lm a b g lm'.
    Q f lm /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
    lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
    do_merge_jump f a b lm = SOME (g,lm') ==> Q g lm') ==>
  !succs f lm a.
    Q f lm /\ lookup_block a.bb_label f.fn_blocks = SOME a ==>
    Q (FST (try_bypass f lm a succs)) (FST (SND (try_bypass f lm a succs)))
Proof
  strip_tac >> Induct_on `succs` >> simp[try_bypass_def] >>
  rpt gen_tac >> strip_tac >>
  simp[Once try_bypass_def] >>
  rename1 `lookup_block a.bb_label f.fn_blocks = SOME a` >>
  qmatch_goalsub_abbrev_tac `lookup_block next f.fn_blocks` >>
  Cases_on `lookup_block next f.fn_blocks` >> simp[] >>
  rename1 `lookup_block next f.fn_blocks = SOME b` >>
  `lookup_block b.bb_label f.fn_blocks = SOME b` by
    metis_tac[lookup_block_member_label] >>
  Cases_on `can_bypass_jump f a b` >> simp[] >>
  Cases_on `lookup_block (HD (bb_succs b)) f.fn_blocks` >> simp[] >>
  rename1 `lookup_block (HD (bb_succs b)) f.fn_blocks = SOME target` >>
  Cases_on `phi_values_agree a.bb_label b.bb_label target.bb_instructions` >> simp[] >>
  Cases_on `do_merge_jump f a b lm` >> simp[] >>
  rename1 `do_merge_jump f a b lm = SOME r` >> PairCases_on `r` >>
  simp[] >> metis_tac[]
QED

Theorem scfg_collapse_pair_inv[local]:
  (!f lm a b g lm'.
    Q f lm /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
    lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
    do_merge_jump f a b lm = SOME (g,lm') ==> Q g lm') /\
  (!f lm lbl next a b.
    Q f lm /\ lookup_block lbl f.fn_blocks = SOME a /\
    lookup_block next f.fn_blocks = SOME b /\ can_merge_blocks f a b ==>
    Q (f with fn_blocks := update_succ_phi_labels next lbl
      (replace_block lbl (merge_blocks a b) (remove_block next f.fn_blocks))
      (bb_succs (merge_blocks a b))) ((next,lbl)::lm)) ==>
  (!f lm vis lbl. Q f lm ==>
    collapse_dfs_result (\r. Q (FST r) (FST (SND r))) f lm vis lbl) /\
  (!f lm vis succs. Q f lm ==>
    collapse_dfs_succs_result (\r. Q (FST r) (FST (SND r))) f lm vis succs)
Proof
  strip_tac >> rewrite_tac[collapse_dfs_result_def, collapse_dfs_succs_result_def] >>
  ho_match_mp_tac collapse_dfs_ind >> conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      qabbrev_tac `r = collapse_dfs f lm vis lbl` >>
      pop_assum mp_tac >> simp[markerTheory.Abbrev_def, Once collapse_dfs_def] >>
      Cases_on `lookup_block lbl f.fn_blocks` >> simp[] >>
      rename1 `lookup_block lbl f.fn_blocks = SOME bb` >>
      Cases_on `bb_succs bb`
      >- (gvs[try_bypass_def] >> Cases_on `MEM lbl vis` >> simp[] >> metis_tac[]) >>
      rename1 `bb_succs bb = next::rest` >> Cases_on `rest`
      >- (simp[] >> Cases_on `lookup_block next f.fn_blocks` >> simp[]
          >- (Cases_on `MEM lbl vis` >> simp[]) >>
          rename1 `lookup_block next f.fn_blocks = SOME b` >>
          Cases_on `can_merge_blocks f bb b`
          >- (`b.bb_label = next` by metis_tac[lookup_block_member_label] >>
              gvs[] >> disch_tac >> metis_tac[]) >>
          Cases_on `MEM lbl vis` >> simp[] >> gvs[]) >>
      rename1 `bb_succs bb = next::other::others` >>
      `lookup_block bb.bb_label f.fn_blocks = SOME bb` by
        metis_tac[lookup_block_member_label] >>
      `Q (FST (try_bypass f lm bb (next::other::others)))
         (FST (SND (try_bypass f lm bb (next::other::others))))` by
        (irule scfg_try_bypass_pair_inv >> simp[] >> metis_tac[]) >>
      Cases_on `try_bypass f lm bb (next::other::others)` >>
      rename1 `try_bypass _ _ _ _ = (g,suffix)` >> Cases_on `suffix` >>
      rename1 `try_bypass _ _ _ _ = (g,rels,changed)` >>
      Cases_on `changed` >> gvs[] >> Cases_on `MEM lbl vis` >> simp[] >> gvs[]) >>
  conj_tac
  >- simp[collapse_dfs_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  qabbrev_tac `r = collapse_dfs_succs f lm vis (lbl::succs)` >>
  pop_assum mp_tac >> simp[markerTheory.Abbrev_def, Once collapse_dfs_def] >>
  Cases_on `collapse_dfs f lm vis lbl` >>
  rename1 `collapse_dfs _ _ _ _ = (mid,suffix)` >> Cases_on `suffix` >> gvs[]
QED

Theorem scfg_djmp_target_local[local]:
  wf_function fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = DJMP /\
  MEM (Label l) (DROP 1 i.inst_operands) ==> MEM l (fn_labels fn)
Proof
  strip_tac >> drule venomFnInstsProofsTheory.fn_insts_mem_block >> strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >>
  `i = LAST bb.bb_instructions` by
    (irule bb_well_formed_terminator_last >> fs[wf_function_def, is_terminator_def]) >>
  `bb.bb_instructions <> []` by (strip_tac >> fs[]) >>
  `MEM (Label l) i.inst_operands` by metis_tac[rich_listTheory.MEM_DROP_IMP] >>
  `MEM l (bb_succs bb)` by
    gvs[cfgNormSupplySimTheory.bb_succs_instructions, MEM_REVERSE, MEM_nub,
        get_successors_mem_label, is_terminator_def] >>
  fs[wf_function_def, fn_succs_closed_def] >> metis_tac[]
QED

Theorem scfg_chain_target_origin[local]:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = (f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
        (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
        (bb_succs (merge_blocks a b))) /\
  MEM i (fn_insts g) /\ i.inst_opcode = DJMP /\ MEM (Label l) (DROP 1 i.inst_operands) ==>
  MEM i (fn_insts f) /\ l <> b.bb_label
Proof
  disch_then strip_assume_tac >>
  `wf_function g` by (gvs[] >> irule chain_merge_wf >> simp[]) >>
  drule_all_then assume_tac scfg_djmp_target_local >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  drule_all (SIMP_RULE (srw_ss()) [] chain_merge_event_labels) >> strip_tac >>
  conj_tac
  >- (gvs[] >> irule chain_nonphi_source >> simp[] >>
      metis_tac[lookup_block_member_label]) >>
  metis_tac[]
QED

Theorem scfg_bypass_edit_djmp[local]:
  i = (if same then
        (if target = al then update_phi_bypass al bl else I)
          (if ~is_terminator j.inst_opcode then j else canon_jnz_inst (subst_label_inst bl target j))
       else if hit then update_phi_bypass al bl j else j) /\
  i.inst_opcode = DJMP ==>
  j.inst_opcode = DJMP /\
  i.inst_operands = (if same then MAP (subst_label_op bl target) j.inst_operands
                     else j.inst_operands)
Proof
  `!a b x. (update_phi_bypass a b x).inst_opcode = DJMP ==>
            update_phi_bypass a b x = x` by
    simp[update_phi_bypass_opcode, update_phi_bypass_def] >>
  strip_tac >> Cases_on `same` >> Cases_on `hit` >> Cases_on `target = al` >>
  Cases_on `is_terminator j.inst_opcode` >> gvs[is_terminator_def] >>
  rename1 `(canon_jnz_inst (subst_label_inst bl dest j)).inst_opcode = DJMP` >>
  `canon_jnz_inst (subst_label_inst bl dest j) = subst_label_inst bl dest j` by
    (CCONTR_TAC >> drule simplifyCfgShapeTheory.canon_jnz_inst_changed >>
     strip_tac >> gvs[]) >>
  gvs[subst_label_inst_def, is_terminator_def]
QED

Theorem scfg_subst_tail_label[local]:
  MEM (Label l) (DROP 1 (MAP (subst_label_op old new) ops)) ==>
  ?k. MEM (Label k) (DROP 1 ops) /\ l = (if k = old then new else k)
Proof
  Cases_on `ops` >> simp[MEM_MAP] >> rpt strip_tac >>
  rename1 `Label l = subst_label_op old new op0` >> Cases_on `op0` >>
  gvs[subst_label_op_def] >> rename1 `MEM (Label k) tail` >>
  qexists_tac `k` >> Cases_on `k = old` >> gvs[]
QED

Theorem scfg_bypass_target_origin[local]:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\ MEM i (fn_insts g) /\
  i.inst_opcode = DJMP /\ MEM (Label l) (DROP 1 i.inst_operands) ==>
  ?target j k. lm' = (b.bb_label,target)::lm /\ MEM j (fn_insts f) /\
      j.inst_opcode = DJMP /\ MEM (Label k) (DROP 1 j.inst_operands) /\
      l = (if k = b.bb_label then target else k)
Proof
  strip_tac >>
  `wf_function g` by (irule do_merge_jump_wf >> metis_tac[]) >>
  `MEM l (fn_labels g)` by (irule scfg_djmp_target_local >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  drule_all do_merge_jump_event_labels >> strip_tac >>
  qpat_assum `MEM i (fn_insts g)`
    (strip_assume_tac o MATCH_MP venomFnInstsProofsTheory.fn_insts_mem_block) >>
  drule_all do_merge_jump_block_map >> strip_tac >>
  rename1 `bb_succs b = [dest]` >>
  `lm' = (b.bb_label,dest)::lm` by
    ((qpat_x_assum `do_merge_jump _ _ _ _ = _` mp_tac >>
     simp[do_merge_jump_def, AllCaseEqs()] >> (metisTools.METIS_TAC []))) >>
  fs[MEM_MAP] >> rename1 `MEM j orig.bb_instructions` >>
  `MEM j (fn_insts f)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  drule_all scfg_bypass_edit_djmp >> strip_tac >>
  qexists_tac `j` >> simp[] >>
  Cases_on `orig.bb_label = a.bb_label`
  >- (fs[] >> drule scfg_subst_tail_label >> metis_tac[]) >>
  qexists_tac `l` >> fs[] >> metis_tac[]
QED

Theorem scfg_collapse_target_origin[local]:
  wf_function src /\ collapse_dfs src [] vis entry = (dst,lm,vis') ==>
  wf_function dst /\
  (!i l. MEM i (fn_insts dst) /\ i.inst_opcode = DJMP /\
         MEM (Label l) (DROP 1 i.inst_operands) ==>
    ?j k. MEM j (fn_insts src) /\ j.inst_opcode = DJMP /\
           MEM (Label k) (DROP 1 j.inst_operands) /\ l = relabel_label (REVERSE lm) k)
Proof
  disch_then strip_assume_tac >>
  mp_tac (Q.INST [`Q` |-> `\fn rs. wf_function fn /\
    (!i l. MEM i (fn_insts fn) /\ i.inst_opcode = DJMP /\
           MEM (Label l) (DROP 1 i.inst_operands) ==>
      ?j k. MEM j (fn_insts src) /\ j.inst_opcode = DJMP /\
             MEM (Label k) (DROP 1 j.inst_operands) /\ l = relabel_label (REVERSE rs) k)`]
    scfg_collapse_pair_inv) >>
  BETA_TAC >> impl_tac
  >- (conj_tac
      >- (rpt gen_tac >> disch_then strip_assume_tac >>
          drule_all_then assume_tac do_merge_jump_wf >> simp[] >>
          rpt gen_tac >> strip_tac >> drule_all scfg_bypass_target_origin >> strip_tac >>
          gvs[o2DataLabelRefsTheory.relabel_label_append, combinTheory.o_THM] >>
          gvs[relabel_label_def] >> metis_tac[]) >>
      rpt gen_tac >> disch_then strip_assume_tac >>
      `lbl = a.bb_label /\ next = b.bb_label` by metis_tac[lookup_block_member_label] >>
      gvs[] >> drule_all_then assume_tac chain_merge_wf >>
      simp[] >> rpt gen_tac >> strip_tac >>
      `MEM i (fn_insts f) /\ l <> b.bb_label` by metis_tac[scfg_chain_target_origin] >>
      gvs[o2DataLabelRefsTheory.relabel_label_append, combinTheory.o_THM] >>
      gvs[relabel_label_def] >> metis_tac[]) >>
  disch_then (qspecl_then [`src`,`[]`,`vis`,`entry`] mp_tac o CONJUNCT1) >>
  simp[collapse_dfs_result_def, relabel_label_def] >> metis_tac[]
QED

Theorem scfg_cleanup_terminator_source[local]:
  MEM i (fn_insts (fix_all_phis (remove_unreachable_blocks f))) /\
  is_terminator i.inst_opcode ==> MEM i (fn_insts f)
Proof
  strip_tac >> irule (SIMP_RULE (srw_ss()) []
    (Q.INST [`P` |-> `\j. MEM j (fn_insts f)`] fix_all_phis_terminator_property)) >>
  simp[] >> qexists_tac `remove_unreachable_blocks f` >> simp[] >>
  `EVERY (\j. MEM j (fn_insts f)) (fn_insts (remove_unreachable_blocks f))` by
    (irule remove_unreachable_blocks_every >> simp[EVERY_MEM]) >>
  fs[EVERY_MEM]
  >> (metisTools.METIS_TAC [])
QED

Theorem scfg_round_post_terminator_source[local]:
  wf_function g /\ (!l. MEM l (fn_labels g) ==> ~MEM l (MAP FST lm)) /\
  MEM i (fn_insts (fix_all_phis (remove_unreachable_blocks
    (if lm = [] then g else subst_block_labels_fn lm g)))) /\
  is_terminator i.inst_opcode ==> MEM i (fn_insts g)
Proof
  strip_tac >> drule_all scfg_cleanup_terminator_source >>
  Cases_on `lm = []` >> simp[] >> strip_tac >>
  irule (SIMP_RULE (srw_ss()) []
    (Q.INST [`P` |-> `\j. MEM j (fn_insts g)`]
       subst_block_labels_fn_terminator_property)) >> simp[] >>
  qexistsl_tac [`g`,`lm`] >> simp[]
QED

Theorem scfg_round_target_origin[local]:
  wf_function src /\ simplify_cfg_round_with_labels src = (dst,lm) /\
  MEM i (fn_insts dst) /\ i.inst_opcode = DJMP /\
  MEM (Label l) (DROP 1 i.inst_operands) ==>
  ?j k. MEM j (fn_insts src) /\ j.inst_opcode = DJMP /\
        MEM (Label k) (DROP 1 j.inst_operands) /\ l = relabel_label lm k
Proof
  strip_tac >>
  qabbrev_tac `mid = fix_all_phis (remove_unreachable_blocks src)` >>
  `wf_function mid` by simp[Abbr `mid`, fix_all_phis_wf, remove_unreachable_blocks_wf] >>
  `ALL_DISTINCT (fn_labels mid)` by fs[wf_function_def] >>
  fs[simplify_cfg_round_with_labels_def, GSYM markerTheory.Abbrev_def] >>
  Cases_on `fn_entry_label src` >> fs[]
  >- (gvs[] >> (metisTools.METIS_TAC [])) >>
  rename1 `fn_entry_label src = SOME entry` >>
  qpat_x_assum `Abbrev (mid = _)` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  fs[] >> Cases_on `collapse_dfs mid [] [] entry` >>
  rename1 `collapse_dfs mid [] [] entry = (g,suffix)` >> Cases_on `suffix` >>
  rename1 `collapse_dfs mid [] [] entry = (g,raw,vis)` >> fs[] >>
  drule_all collapse_dfs_empty_log_sources_absent >> simp[EVERY_MEM, MEM_MAP] >> strip_tac >>
  drule_all scfg_collapse_target_origin >> strip_tac >>
  `is_terminator i.inst_opcode` by simp[is_terminator_def] >>
  `MEM i (fn_insts g)` by
    (irule scfg_round_post_terminator_source >> simp[] >> qexists_tac `raw` >>
     simp[MEM_MAP] >> metis_tac[]) >>
  qpat_x_assum `!i l. MEM i (fn_insts g) /\ _ ==> _` drule_all >> strip_tac >>
  fs[relabel_label_def] >>
  metis_tac[scfg_cleanup_terminator_source, is_terminator_def]
QED

Theorem scfg_iter_target_origin[local]:
  !fuel src dst lm i l.
  wf_function src /\ simplify_cfg_iter_with_labels fuel src = (dst,lm) /\
  MEM i (fn_insts dst) /\ i.inst_opcode = DJMP /\
  MEM (Label l) (DROP 1 i.inst_operands) ==>
  ?j k. MEM j (fn_insts src) /\ j.inst_opcode = DJMP /\
        MEM (Label k) (DROP 1 j.inst_operands) /\ l = relabel_label lm k
Proof
  Induct >- (simp[simplify_cfg_iter_with_labels_def, relabel_label_def] >> metis_tac[]) >>
  rpt gen_tac >>
  Cases_on `simplify_cfg_round_with_labels src` >>
  rename1 `simplify_cfg_round_with_labels src = (mid,here)` >>
  simp[simplify_cfg_iter_with_labels_def, AllCaseEqs()] >>
  disch_then strip_assume_tac >> gvs[]
  >- (irule scfg_round_target_origin >>
      fs[fn_insts_def] >> metis_tac[]) >>
  `wf_function mid` by metis_tac[simplify_cfg_round_wf, simplify_cfg_round_def, pairTheory.FST] >>
  Cases_on `simplify_cfg_iter_with_labels fuel mid` >> gvs[] >>
  first_x_assum drule_all >> strip_tac >>
  drule_all scfg_round_target_origin >> strip_tac >>
  simp[o2DataLabelRefsTheory.relabel_label_append, combinTheory.o_THM] >> metis_tac[]
QED

Theorem label_positions_no_terminator_value[local]:
  is_terminator i.inst_opcode /\ o2_label_positions_ok i ==>
  ~MEM (Label l) (inst_value_operands i)
Proof
  strip_tac >> drule terminator_opcode_cases >> strip_tac >>
  simp[inst_value_operands_def] >>
  qpat_x_assum `o2_label_positions_ok i` mp_tac >>
  simp[Once o2_label_positions_ok_def] >>
  simp[Once label_positions_ok_def] >>
  simp[EVERY_MEM, stackPlanTypesTheory.is_label_operand_def] >>
  `!op. op = Label l ==> is_label_operand op` by simp[stackPlanTypesTheory.is_label_operand_def]
  >~ [`i.inst_opcode = JNZ`] >-
   (Cases_on `i.inst_operands` >> simp[] >>
    rename1 `i.inst_operands = sel::ops` >>
    Cases_on `sel = Label l` >> simp[stackPlanTypesTheory.is_label_operand_def] >>
    Cases_on `ops` >> simp[] >>
    rename1 `i.inst_operands = sel::x::xs` >> Cases_on `x` >> simp[] >>
    Cases_on `xs` >> simp[] >>
    rename1 `i.inst_operands = sel::Label tx::y::ys` >> Cases_on `y` >> simp[] >>
    Cases_on `ys` >> simp[])
  >~ [`i.inst_opcode = DJMP`] >-
   (Cases_on `i.inst_operands` >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem scfg_edited_opcode_no_value_label[local]:
  inst_wf i /\ o2_label_positions_ok i /\
  (is_terminator i.inst_opcode \/ MEM i.inst_opcode [PHI; NOP; ASSIGN]) ==>
  ~MEM (Label l) (inst_value_operands i)
Proof
  simp[] >> disch_then strip_assume_tac
  >- metis_tac[label_positions_no_terminator_value]
  >- (qpat_x_assum `inst_wf i` mp_tac >>
      simp[inst_wf_def, inst_value_operands_def] >> metis_tac[phi_well_formed_value_no_label]) >>
  qpat_x_assum `o2_label_positions_ok i` mp_tac >>
  simp[inst_value_operands_def, Once o2_label_positions_ok_def] >>
  simp[Once label_positions_ok_def, EVERY_MEM] >>
  metis_tac[stackPlanTypesTheory.is_label_operand_def]
QED

Theorem scfg_function_target_origin[local]:
  wf_function src /\ simplify_cfg_fn_with_labels src = (dst,raw) /\
  resolve_label_map raw = SOME resolved /\
  MEM i (fn_insts dst) /\ i.inst_opcode = DJMP /\
  i.inst_operands = sel::ops /\ MEM (Label l) ops ==>
  ?j sel0 ops0 k. MEM j (fn_insts src) /\ j.inst_opcode = DJMP /\
    j.inst_operands = sel0::ops0 /\ MEM (Label k) ops0 /\
    l = relabel_label resolved k
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels src)` by fs[wf_function_def] >>
  drule simplify_cfg_fn_with_labels_transition >>
  simp[label_map_transition_def] >> strip_tac >>
  `MEM (Label l) (DROP 1 i.inst_operands)` by simp[] >>
  qpat_assum `simplify_cfg_fn_with_labels src = _`
    (assume_tac o REWRITE_RULE [simplify_cfg_fn_with_labels_def]) >>
  drule_all scfg_iter_target_origin >> strip_tac >>
  rename1 `MEM (Label k) (DROP 1 j.inst_operands)` >>
  Cases_on `j.inst_operands` >> fs[] >>
  rename1 `j.inst_operands = sel0::ops0` >>
  qexistsl_tac [`j`,`sel0`,`ops0`,`k`] >>
  simp[scfg_resolve_label_map_relabel]
QED

(* Collapse preserves surviving value-label instructions and traces DJMP
   targets backwards through the chronological log and its resolved map. *)
Theorem scfg_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_SimplifyCFG)
Proof
  pure_rewrite_tac[pass_data_refs_ok_def] >> rpt gen_tac >>
  disch_then strip_assume_tac >>
  drule_all_then assume_tac o2WalkCertIntroTheory.walk_step_input_shape >>
  drule_all o2_simplify_cfg_structural >> strip_tac >>
  fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  drule_all simplify_cfg_resolved_relabel_sources >> strip_tac >>
  fs[fn_pass_step_def] >>
  Cases_on `simplify_cfg_fn_with_labels fn` >>
  rename1 `simplify_cfg_fn_with_labels fn = (dst,raw)` >> gvs[] >>
  rpt conj_tac
  >- (fs[fn_labels_def, fresh_names_ok_def, EVERY_MEM, MEM_MAP] >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >> drule_all scfg_instruction_origin >> strip_tac >>
      `inst_wf inst` by (irule fn_inst_wf_MEM >> metis_tac[]) >>
      `o2_label_positions_ok inst` by fs[EVERY_MEM, inst_shape_ok_at_def] >>
      metis_tac[scfg_edited_opcode_no_value_label, MEM])
  >- (rpt gen_tac >> strip_tac >> irule scfg_function_target_origin >> metis_tac[]) >>
  drule_then assume_tac unitLabelMapIdentityTheory.resolve_label_map_sources >>
  `EVERY (\l. MEM l (fn_labels fn) /\ l <> fn.fn_name) (MAP FST raw)` by
    (fs[EVERY_MAP, EVERY_MEM, label_map_sources_ok_def] >> metis_tac[]) >>
  `EVERY (\l. MEM l (fn_labels fn) /\ l <> fn.fn_name) (MAP FST resolved)` by
    (qpat_assum `MAP FST resolved = MAP FST raw` (fn th => pure_rewrite_tac[th]) >>
     first_assum ACCEPT_TAC) >>
  pop_assum (mp_tac o REWRITE_RULE [EVERY_MAP]) >> simp[]
QED

Triviality mm_store_value:
  dload_store_destination v st = SOME dst ==>
  st.inst_opcode = MSTORE /\ MEM dst (inst_value_operands st)
Proof
  simp[dload_store_destination_def, AllCaseEqs()] >> rpt strip_tac >>
  gvs[inst_value_operands_def]
QED

Triviality mm_pair_values:
  find_dload_mstore_pair (dfg_build_function fn) ld = SOME dp ==>
  ld.inst_opcode = DLOAD /\ dp.dp_dload_id = ld.inst_id /\
  MEM dp.dp_src (inst_value_operands ld) /\
  (?st. MEM st (fn_insts fn) /\ st.inst_opcode = MSTORE /\
    dp.dp_mstore_id = st.inst_id /\ MEM dp.dp_dst (inst_value_operands st))
Proof
  simp[find_dload_mstore_pair_def, AllCaseEqs()] >> rpt strip_tac >>
  gvs[inst_value_operands_def] >>
  rename1 `dload_store_destination v st = SOME dst` >>
  drule mm_store_value >> strip_tac >> qexists_tac `st` >>
  `MEM st (dfg_get_uses (dfg_build_function fn) v)` by simp[] >>
  drule dfgAnalysisPropsTheory.dfg_build_function_uses_sound >> fs[inst_value_operands_def]
QED

Overload mm_label_fresh[local] = ``\_:instruction st.
  (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st)``

Triviality mm_load_value_cases:
  n < LENGTH fn.fn_blocks /\
  (!i. MEM i (fn_insts fn) /\ i.inst_id = id ==> i.inst_opcode = DLOAD) /\
  mm_merge_dload mm_label_fresh n (fn,s) id = (out,t) ==>
  (out = fn /\ t = s) \/
  (?dp ld st. MEM ld (fn_insts fn) /\ MEM st (fn_insts fn) /\
    ld.inst_opcode = DLOAD /\ st.inst_opcode = MSTORE /\ dp.dp_dload_id = id /\
    dp.dp_mstore_id = st.inst_id /\ MEM dp.dp_src (inst_value_operands ld) /\
    MEM dp.dp_dst (inst_value_operands st) /\
    out = fn with fn_blocks := MAP (transform_block_dload [dp]) fn.fn_blocks /\ t = s) \/
  (?ld st old src dst v u nid.
    MEM ld (fn_insts fn) /\ MEM st (fn_insts fn) /\
    ld.inst_opcode = DLOAD /\ st.inst_opcode = MSTORE /\
    MEM src (inst_value_operands ld) /\ MEM dst (inst_value_operands st) /\
    fresh_inst_id s = (nid,u) /\ fresh_ir_var u = (v,t) /\
    out = fn with fn_blocks := MAP (\b. b with bb_instructions :=
      FLAT (MAP (mm_dload_multi_inst id st.inst_id old src dst nid v) b.bb_instructions))
      fn.fn_blocks)
Proof
  simp[mm_merge_dload_def] >> rpt gen_tac >>
  Cases_on `dfg_get_inst_by_id (dfg_build_function fn) id` >> simp[] >>
  rename1 `dfg_get_inst_by_id _ id = SOME ld` >>
  `MEM ld (fn_insts fn) /\ ld.inst_id = id` by
    metis_tac[dfg_build_function_ids_sound, mmDfgProofsTheory.function_ids_key] >>
  strip_tac >> `ld.inst_opcode = DLOAD` by metis_tac[] >>
  qpat_x_assum `_ = (out,t)` mp_tac >>
  Cases_on `find_dload_mstore_pair (dfg_build_function fn) ld`
  >- (simp[] >> Cases_on `ld.inst_operands` >> simp[] >>
      rename1 `ld.inst_operands = src::ops` >> Cases_on `ops` >> simp[] >>
      Cases_on `ld.inst_outputs` >> simp[] >>
      rename1 `ld.inst_outputs = old::outs` >> Cases_on `outs` >> simp[] >>
      Cases_on `dfg_get_uses (dfg_build_function fn) old` >> simp[] >>
      rename1 `dfg_get_uses _ old = first::uses` >> Cases_on `uses` >> simp[] >>
      Cases_on `FIND (\i. MEM old (operand_vars i.inst_operands))
        (EL n fn.fn_blocks).bb_instructions` >> simp[] >>
      rename1 `FIND _ _ = SOME st` >>
      Cases_on `dload_store_destination old st` >> simp[] >>
      rename1 `dload_store_destination old st = SOME dst` >>
      Cases_on `fresh_inst_id s` >> simp[] >> rename1 `fresh_inst_id s = (nid,u)` >>
      Cases_on `fresh_ir_var u` >> simp[] >> strip_tac >> gvs[] >>
      drule mm_store_value >> strip_tac >> disj2_tac >> disj2_tac >>
      qexistsl_tac [`ld`,`st`,`old`,`src`,`dst`] >> simp[inst_value_operands_def] >>
      metis_tac[FIND_MEM, EL_MEM, venomFnInstsProofsTheory.MEM_fn_insts]) >>
  rename1 `find_dload_mstore_pair _ ld = SOME dp` >>
  simp[] >> strip_tac >> gvs[] >> drule mm_pair_values >> strip_tac >>
  disj2_tac >> disj1_tac >> qexistsl_tac [`dp`,`ld`] >> simp[] >> metis_tac[]
QED

Overload mm_label_ids[local] = ``MAP (\i:instruction. i.inst_id)``

Overload mm_ids_ok[local] = ``\su xs.
  ALL_DISTINCT (mm_label_ids xs) /\ EVERY (\i. i.inst_id < su.irs_next_inst) xs``

Overload mm_pending[local] = ``\ids xs.
  !i. MEM i xs /\ MEM i.inst_id ids ==> i.inst_opcode = DLOAD``

Triviality mm_label_origin_trans:
  EVERY (fmp_data_origin src) (fn_insts mid) /\
  EVERY (fmp_data_origin mid) (fn_insts dst) ==>
  EVERY (fmp_data_origin src) (fn_insts dst)
Proof
  simp[EVERY_MEM] >> rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  first_x_assum drule >> strip_tac >> conj_tac >> rpt strip_tac
  >- (qpat_assum `!l. MEM (Label l) (inst_value_operands _) ==> _` drule >>
      strip_tac >> simp[]) >>
  qpat_assum `!sel ops l. j.inst_opcode = DJMP /\ _ ==> _` drule_all >>
  strip_tac >> first_x_assum drule >> strip_tac >> metis_tac[]
QED

Triviality mm_load_blocks_flat:
  fn_insts (fn with fn_blocks :=
    MAP (\b. b with bb_instructions := FLAT (MAP edit b.bb_instructions)) fn.fn_blocks) =
    FLAT (MAP edit (fn_insts fn))
Proof
  simp[fn_insts_def] >> qspec_tac (`fn.fn_blocks`, `bbs`) >>
  Induct >> simp[fn_insts_blocks_def, MAP_APPEND, FLAT_APPEND]
QED

Triviality mm_load_ids_insert:
  !ids.
    (MEM e (FLAT (MAP (\id. if id = store_id then [nid; store_id] else [id]) ids)) <=>
      MEM e ids \/ (e = nid /\ MEM store_id ids))
Proof
  Induct >> simp[] >> gen_tac >> IF_CASES_TAC >> gvs[] >> metis_tac[]
QED

Triviality mm_load_ids_flat:
  !ids. ALL_DISTINCT ids /\ ~MEM nid ids ==>
  ALL_DISTINCT (FLAT (MAP (\id. if id = store_id then [nid; store_id] else [id]) ids))
Proof
  Induct >> simp[] >> gen_tac >> IF_CASES_TAC >> gvs[mm_load_ids_insert] >> metis_tac[]
QED

Triviality mm_load_multi_ids:
  mm_ids_ok su xs /\ fresh_inst_id su = (nid,u) /\ fresh_ir_var u = (v,t) ==>
  mm_ids_ok t (FLAT (MAP (mm_dload_multi_inst load_id store_id old src dst nid v) xs))
Proof
  strip_tac >>
  `nid = su.irs_next_inst /\ t.irs_next_inst = SUC su.irs_next_inst` by
    (drule fresh_ir_var_contract >> strip_tac >> gvs[fresh_inst_id_def]) >>
  `!i. mm_label_ids (mm_dload_multi_inst load_id store_id old src dst nid v i) =
     if i.inst_id <> load_id /\ i.inst_id = store_id then [nid; i.inst_id] else [i.inst_id]` by
    (gen_tac >> Cases_on `i.inst_id = load_id` >> Cases_on `i.inst_id = store_id` >>
     simp[mm_dload_multi_inst_def, mk_nop_from_def, mk_dloadbytes_inst_def]) >>
  conj_tac
  >- (`MAP mm_label_ids (MAP (mm_dload_multi_inst load_id store_id old src dst nid v) xs) =
        MAP (\k. if k <> load_id /\ k = store_id then [nid; k] else [k]) (mm_label_ids xs)` by
        (simp[MAP_MAP_o, combinTheory.o_DEF] >> irule MAP_CONG >> simp[]) >>
      simp[MAP_FLAT] >> Cases_on `load_id = store_id` >> gvs[]
      >- (`!ls:num list. FLAT (MAP (\k. [k]) ls) = ls` by (Induct >> simp[]) >> simp[]) >>
      `!k. (k <> load_id /\ k = store_id) <=> k = store_id` by metis_tac[] >>
      simp[] >> irule mm_load_ids_flat >> fs[EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
      rpt strip_tac >> first_x_assum drule >> simp[]) >>
  simp[EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `MEM src_inst xs` >>
  qpat_assum `EVERY _ xs` (drule_then assume_tac o REWRITE_RULE [EVERY_MEM]) >>
  Cases_on `src_inst.inst_id = load_id` >> Cases_on `src_inst.inst_id = store_id` >>
  gvs[mm_dload_multi_inst_def, mk_nop_from_def, mk_dloadbytes_inst_def] >> decide_tac
QED

Triviality mm_load_memory_origin:
  MEM ld (fn_insts fn) /\ MEM st (fn_insts fn) /\
  MEM src (inst_value_operands ld) /\ MEM dst (inst_value_operands st) ==>
  fmp_data_origin fn (mk_dloadbytes_inst i src dst)
Proof
  simp[mk_dloadbytes_inst_def, inst_value_operands_def] >> metis_tac[]
QED

Triviality mm_load_single_progress:
  ~MEM id ids /\ mm_pending (id::ids) (fn_insts fn) /\
  MEM ld (fn_insts fn) /\ MEM st (fn_insts fn) /\ st.inst_opcode = MSTORE /\
  dp.dp_dload_id = id /\ dp.dp_mstore_id = st.inst_id /\
  MEM dp.dp_src (inst_value_operands ld) /\ MEM dp.dp_dst (inst_value_operands st) /\
  out = fn with fn_blocks := MAP (transform_block_dload [dp]) fn.fn_blocks ==>
  fn_labels out = fn_labels fn /\ mm_label_ids (fn_insts out) = mm_label_ids (fn_insts fn) /\
  mm_pending ids (fn_insts out) /\ EVERY (fmp_data_origin fn) (fn_insts out)
Proof
  strip_tac >> gvs[] >> rpt conj_tac
  >- simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF, transform_block_dload_def]
  >- simp[fn_insts_def, venomInstIdsPropsTheory.fn_insts_blocks_map_id, MAP_MAP_o,
          combinTheory.o_DEF, mmWfProofsTheory.dload_preserves_ids]
  >- (simp[fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS, MEM_MAP,
           transform_block_dload_def] >>
      rpt strip_tac >> rename1 `MEM i b.bb_instructions` >>
      `MEM i (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
      Cases_on `dp.dp_dload_id = i.inst_id` >> Cases_on `dp.dp_mstore_id = i.inst_id` >>
      gvs[transform_dload_inst_def, FIND_thm, mk_nop_from_def, mk_dloadbytes_inst_def] >>
      metis_tac[]) >>
  simp[EVERY_MEM] >> gen_tac >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss())
    [fn_insts_def, MEM_fn_insts_blocks_iff, MEM_MAP, transform_block_dload_def]) >>
  gvs[MEM_MAP] >> rename1 `MEM i b.bb_instructions` >>
  `MEM i (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  Cases_on `dp.dp_dload_id = i.inst_id`
  >- (simp[transform_dload_inst_def] >> irule fmp_label_free_origin >> simp[mk_nop_from_def]) >>
  Cases_on `dp.dp_mstore_id = i.inst_id`
  >- (simp[transform_dload_inst_def, FIND_thm] >> irule mm_load_memory_origin >> metis_tac[]) >>
  simp[transform_dload_inst_def, FIND_thm] >> metis_tac[]
QED

Triviality mm_load_multi_progress:
  ~MEM id ids /\ mm_pending (id::ids) (fn_insts fn) /\
  EVERY (\k. k < s.irs_next_inst) ids /\
  mm_ids_ok s (fn_insts fn) /\ fresh_inst_id s = (nid,u) /\ fresh_ir_var u = (v,t) /\
  MEM ld (fn_insts fn) /\ MEM st (fn_insts fn) /\ st.inst_opcode = MSTORE /\
  MEM src (inst_value_operands ld) /\ MEM dst (inst_value_operands st) /\
  out = fn with fn_blocks := MAP (\b. b with bb_instructions :=
    FLAT (MAP (mm_dload_multi_inst id st.inst_id old src dst nid v) b.bb_instructions))
      fn.fn_blocks ==>
  fn_labels out = fn_labels fn /\ mm_ids_ok t (fn_insts out) /\
  mm_pending ids (fn_insts out) /\ EVERY (fmp_data_origin fn) (fn_insts out)
Proof
  strip_tac >> qpat_x_assum `out = _` SUBST1_TAC >>
  simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF, mm_load_blocks_flat, Excl "EVERY_MEM"] >>
  `mm_ids_ok t (FLAT (MAP (mm_dload_multi_inst id st.inst_id old src dst nid v) (fn_insts fn)))` by
    (irule mm_load_multi_ids >> metis_tac[]) >>
  simp[] >>
  `!k. MEM k ids ==> k <> nid` by
    (qpat_x_assum `EVERY _ ids` mp_tac >> gvs[fresh_inst_id_def, EVERY_MEM] >>
     metis_tac[prim_recTheory.LESS_REFL]) >>
  conj_tac
  >- (simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
      rename1 `MEM result (mm_dload_multi_inst id st.inst_id old src dst nid v src_inst)` >>
      Cases_on `src_inst.inst_id = id` >> Cases_on `src_inst.inst_id = st.inst_id` >>
      gvs[mm_dload_multi_inst_def, mk_nop_from_def, mk_dloadbytes_inst_def] >> metis_tac[]) >>
  simp[EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  rename1 `MEM result (mm_dload_multi_inst id st.inst_id old src dst nid v src_inst)` >>
  Cases_on `src_inst.inst_id = id`
  >- (gvs[mm_dload_multi_inst_def] >> irule fmp_label_free_origin >> simp[mk_nop_from_def]) >>
  Cases_on `src_inst.inst_id = st.inst_id`
  >- (gvs[mm_dload_multi_inst_def]
      >- (irule mm_load_memory_origin >> metis_tac[]) >>
      simp[inst_value_operands_def] >> rpt strip_tac >> qexists_tac `st` >>
      fs[inst_value_operands_def]) >>
  gvs[mm_dload_multi_inst_def] >>
  `inst_label_refs_from (K F) src_inst
     (src_inst with inst_operands := MAP (\op. if op = Var old then Var v else op) src_inst.inst_operands)` by
    (irule (Q.INST [`extra` |-> `K F`, `f` |-> `\op. if op = Var old then Var v else op`]
             label_refs_map_operands) >>
     Cases >> simp[venomStateTheory.get_label_def] >> rw[] >> simp[venomStateTheory.get_label_def]) >>
  fs[] >> conj_tac >> rpt strip_tac >> qexists_tac `src_inst` >> simp[] >>
  first_x_assum drule_all >> simp[]
QED

Triviality mm_load_label_step:
  n < LENGTH fn.fn_blocks /\ mm_ids_ok s (fn_insts fn) /\
  ALL_DISTINCT (id::ids) /\ EVERY (\k. k < s.irs_next_inst) ids /\
  mm_pending (id::ids) (fn_insts fn) /\
  mm_merge_dload mm_label_fresh n (fn,s) id = (out,t) ==>
  fn_labels out = fn_labels fn /\ mm_ids_ok t (fn_insts out) /\
  EVERY (\k. k < t.irs_next_inst) ids /\ mm_pending ids (fn_insts out) /\
  EVERY (fmp_data_origin fn) (fn_insts out)
Proof
  strip_tac >>
  `!i. MEM i (fn_insts fn) /\ i.inst_id = id ==> i.inst_opcode = DLOAD` by
    (fs[] >> metis_tac[]) >>
  drule_all (BETA_RULE mm_load_value_cases) >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac
    (DISJ_CASES_THEN2
      (qx_choose_then `dp` (qx_choose_then `ld` (qx_choose_then `st` strip_assume_tac)))
      strip_assume_tac))
  >- (gvs[EVERY_MEM] >> metis_tac[]) >>
  fs[]
  >- (`fn_labels out = fn_labels fn /\ mm_label_ids (fn_insts out) = mm_label_ids (fn_insts fn) /\
        mm_pending ids (fn_insts out) /\ EVERY (fmp_data_origin fn) (fn_insts out)` by
        (irule mm_load_single_progress >> qexistsl_tac [`dp`,`id`,`ld`,`st`] >> simp[] >> metis_tac[]) >>
      `EVERY (\k. k < s.irs_next_inst) (mm_label_ids (fn_insts out))` by
        (qpat_assum `mm_label_ids (fn_insts out) = _` (pure_once_rewrite_tac o single) >>
         simp[EVERY_MAP, combinTheory.o_DEF]) >>
      gvs[EVERY_MAP, combinTheory.o_DEF]) >>
  `fn_labels out = fn_labels fn /\ mm_ids_ok t (fn_insts out) /\
   mm_pending ids (fn_insts out) /\ EVERY (fmp_data_origin fn) (fn_insts out)` by
    (drule_all (SIMP_RULE (srw_ss()) [] mm_load_multi_progress) >> simp[]) >>
  `t.irs_next_inst = SUC s.irs_next_inst` by
    (drule fresh_ir_var_contract >> strip_tac >> gvs[fresh_inst_id_def]) >>
  `EVERY (\k. k < t.irs_next_inst) ids` by
    (qpat_x_assum `EVERY _ ids` mp_tac >> simp[EVERY_MEM] >> strip_tac >>
     rpt gen_tac >> strip_tac >>
     (gvs [prim_recTheory.LESS_SUC, EVERY_MEM])) >>
  gvs[] >> metis_tac[]
QED

Triviality mm_load_label_fold:
  !ids fn s out t. n < LENGTH fn.fn_blocks /\ mm_ids_ok s (fn_insts fn) /\
    ALL_DISTINCT ids /\ EVERY (\k. k < s.irs_next_inst) ids /\ mm_pending ids (fn_insts fn) /\
    FOLDL (mm_merge_dload mm_label_fresh n) (fn,s) ids = (out,t) ==>
    fn_labels out = fn_labels fn /\ mm_ids_ok t (fn_insts out) /\
    EVERY (fmp_data_origin fn) (fn_insts out)
Proof
  Induct >- (simp[EVERY_MEM] >> metis_tac[]) >>
  rpt gen_tac >> rename1 `FOLDL (mm_merge_dload _ _) _ (head::tail) = _` >>
  Cases_on `mm_merge_dload mm_label_fresh n (fn,s) head` >>
  rename1 `mm_merge_dload _ n (fn,s) head = (mid,u)` >>
  simp[] >> strip_tac >>
  drule_all_then strip_assume_tac (SIMP_RULE (srw_ss()) [] mm_load_label_step) >>
  `n < LENGTH mid.fn_blocks` by
    (qpat_x_assum `fn_labels mid = _` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[fn_labels_def]) >>
  first_x_assum (qspecl_then [`mid`,`u`,`out`,`t`] mp_tac) >> simp[] >>
  strip_tac >> simp[] >> irule mm_label_origin_trans >> qexists_tac `mid` >> simp[]
QED

Triviality mm_ids_on_block:
  MEM bb fn.fn_blocks /\ mm_ids_ok s (fn_insts fn) ==> mm_ids_ok s bb.bb_instructions
Proof
  strip_tac >> conj_tac
  >- (fs[fn_insts_def, venomInstIdsPropsTheory.fn_insts_blocks_map_id] >>
      metis_tac[venomWfTheory.fn_inst_ids_distinct_def, mmWfProofsTheory.fn_inst_ids_distinct_block]) >>
  fs[EVERY_MEM] >> metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]
QED

Triviality mm_local_update_ids:
  n < LENGTH fn.fn_blocks /\ mm_ids_ok s (fn_insts fn) /\
  transform_block_supply g s (EL n fn.fn_blocks) = (cc,t) ==>
  mm_ids_ok t (fn_insts (fn with fn_blocks := LUPDATE cc n fn.fn_blocks))
Proof
  strip_tac >>
  `mm_ids_ok s (EL n fn.fn_blocks).bb_instructions` by
    (irule mm_ids_on_block >> qexists_tac `fn` >> simp[EL_MEM]) >>
  fs[] >> drule_all mmSupplySsaProofsTheory.transform_block_supply_ids >> strip_tac >>
  `ALL_DISTINCT (FLAT (MAP (\b. mm_label_ids b.bb_instructions) (LUPDATE cc n fn.fn_blocks))) /\
   EVERY (\k. k < t.irs_next_inst)
     (FLAT (MAP (\b. mm_label_ids b.bb_instructions) (LUPDATE cc n fn.fn_blocks)))` by
    (irule mmSupplySsaProofsTheory.mm_projection_lupdate_ids >>
     simp[GSYM venomInstIdsPropsTheory.fn_insts_blocks_map_id, EVERY_MAP,
       combinTheory.o_DEF] >>
     fs[fn_insts_def] >> qexists_tac `s.irs_next_inst` >> simp[] >> metis_tac[MEM_MAP]) >>
  fs[GSYM venomInstIdsPropsTheory.fn_insts_blocks_map_id, EVERY_MAP,
     combinTheory.o_DEF] >> simp[fn_insts_def]
QED

Triviality mm_local_update_labels:
  n < LENGTH fn.fn_blocks /\ transform_block_supply g s (EL n fn.fn_blocks) = (cc,t) ==>
  fn_labels (fn with fn_blocks := LUPDATE cc n fn.fn_blocks) = fn_labels fn /\
  EVERY (fmp_data_origin fn) (fn_insts (fn with fn_blocks := LUPDATE cc n fn.fn_blocks))
Proof
  strip_tac >> conj_tac
  >- (drule mmSupplyWfProofsTheory.transform_block_supply_label >> strip_tac >>
      `cc.bb_label = EL n (MAP (\b. b.bb_label) fn.fn_blocks)` by simp[EL_MAP] >>
      pure_once_rewrite_tac [fn_labels_def] >>
      simp[LUPDATE_MAP, LUPDATE_SAME, Excl "EL_MAP"]) >>
  drule o2WalkMmLocalSyntaxTheory.mm_walk_local_syntax >>
  simp_tac bool_ss [EVERY_MEM] >> strip_tac >>
  simp[EVERY_MEM] >> gen_tac >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [fn_insts_def, MEM_fn_insts_blocks_iff]) >>
  `!i. MEM i (fn_insts fn) ==> fmp_data_origin fn i` by metis_tac[] >>
  imp_res_tac MEM_LUPDATE_E >> gvs[Excl "isPREFIX"]
  >- (qpat_assum `!i. MEM i _ ==> _ \/ _` drule >> strip_tac
      >- metis_tac[EL_MEM, venomFnInstsProofsTheory.MEM_fn_insts] >>
      irule fmp_label_free_origin >> simp[]) >>
  metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]
QED

Triviality mm_load_initial_pending:
  n < LENGTH fn.fn_blocks /\ mm_ids_ok s (fn_insts fn) /\
  ids = MAP (\i. i.inst_id) (FILTER (\i. i.inst_opcode = DLOAD) (EL n fn.fn_blocks).bb_instructions) ==>
  ALL_DISTINCT ids /\ EVERY (\k. k < s.irs_next_inst) ids /\ mm_pending ids (fn_insts fn)
Proof
  strip_tac >>
  `mm_ids_ok s (EL n fn.fn_blocks).bb_instructions` by
    (irule mm_ids_on_block >> qexists_tac `fn` >> simp[EL_MEM]) >>
  gvs[] >> conj_tac
  >- (irule dftPipelineInvarTheory.all_distinct_map_filter >> simp[]) >>
  `!i. MEM i (EL n fn.fn_blocks).bb_instructions ==> MEM i (fn_insts fn)` by
    metis_tac[venomFnInstsProofsTheory.MEM_fn_insts, EL_MEM] >>
  fs[EVERY_MEM, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  metis_tac[mmWfProofsTheory.all_distinct_map_inv]
QED

Triviality mm_supply_label_step:
  mm_ids_ok s (fn_insts fn) /\ mmSupplyWfProofs$supply_step (fn,s) n = (out,t) ==>
  fn_labels out = fn_labels fn /\ mm_ids_ok t (fn_insts out) /\
  EVERY (fmp_data_origin fn) (fn_insts out)
Proof
  strip_tac >> qpat_x_assum `mmSupplyWfProofs$supply_step _ _ = _` mp_tac >>
  simp[mmSupplyWfProofsTheory.supply_step_def] >> IF_CASES_TAC
  >- (pairarg_tac >> simp[] >>
      qabbrev_tac `ids = MAP (\i. i.inst_id)
        (FILTER (\i. i.inst_opcode = DLOAD) (EL n fn.fn_blocks).bb_instructions)` >>
      rename1 `FOLDL _ _ ids = (mid,u)` >>
      `ALL_DISTINCT ids /\ EVERY (\k. k < s.irs_next_inst) ids /\ mm_pending ids (fn_insts fn)` by
        (irule mm_load_initial_pending >> simp[Abbr `ids`] >> metis_tac[]) >>
      CASE_TAC >> simp[] >> strip_tac >>
      rename1 `transform_block_supply (dfg_build_function mid) u (EL n mid.fn_blocks) = (cc,z)` >>
      drule_all (SIMP_RULE (srw_ss()) [] mm_load_label_fold) >> strip_tac >>
      `n < LENGTH mid.fn_blocks` by
        (qpat_assum `fn_labels mid = _` (mp_tac o Q.AP_TERM `LENGTH`) >>
         simp[NoAsms, fn_labels_def] >> metis_tac[]) >>
      drule_all (SIMP_RULE (srw_ss()) [] mm_local_update_ids) >> strip_tac >>
      drule_all mm_local_update_labels >> strip_tac >> gvs[] >>
      irule mm_label_origin_trans >> qexists_tac `mid` >> simp[]) >>
  strip_tac >> gvs[EVERY_MEM] >> metis_tac[]
QED

Triviality mm_supply_label_fold:
  !ns fn s out t. mm_ids_ok s (fn_insts fn) /\ FOLDL mmSupplyWfProofs$supply_step (fn,s) ns = (out,t) ==>
  fn_labels out = fn_labels fn /\ mm_ids_ok t (fn_insts out) /\
  EVERY (fmp_data_origin fn) (fn_insts out)
Proof
  Induct >- (simp[EVERY_MEM] >> metis_tac[]) >>
  rpt gen_tac >> rename1 `FOLDL mmSupplyWfProofs$supply_step _ (head::tail) = _` >>
  Cases_on `mmSupplyWfProofs$supply_step (fn,s) head` >>
  rename1 `mmSupplyWfProofs$supply_step (fn,s) head = (mid,u)` >>
  simp[] >> strip_tac >> drule_all (SIMP_RULE (srw_ss()) [] mm_supply_label_step) >> strip_tac >>
  first_x_assum (qspecl_then [`mid`,`u`,`out`,`t`] mp_tac) >> simp[] >> strip_tac >>
  simp[] >> irule mm_label_origin_trans >> qexists_tac `mid` >> simp[]
QED

Theorem mm_supply_entry_label:
  wf_function f /\ ir_supply_covers_fn sp f /\
  mmTransformSupply$transform_function_supply sp f = (h,sp') ==>
  fn_entry_label h = fn_entry_label f
Proof
  strip_tac >>
  `mm_ids_ok sp (fn_insts f)` by
    (simp[] >> conj_tac
     >- fs[wf_function_def, venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct] >>
     metis_tac[algebraicOptSupplyProofsTheory.ao_initial_inst_id_bound]) >>
  fs[mmSupplyWalkWfProofsTheory.transform_function_supply_fold] >>
  drule_all (SIMP_RULE (srw_ss()) [] mm_supply_label_fold) >>
  strip_tac >>
  Cases_on `f.fn_blocks` >> Cases_on `h.fn_blocks` >>
  gvs[fn_labels_def, fn_entry_label_def, entry_block_def]
QED

(* Track the pending DLOAD IDs through the load fold. Local block edits
   retain their source instruction or emit label-free memory operations. *)
Theorem mm_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_MemMerge memory_abstract)
Proof
  irule pass_data_refs_ok_class >> rpt gen_tac >> strip_tac >>
  drule_all label_ref_input_shape >> strip_tac >>
  `mm_ids_ok s (fn_insts fn)` by
    (simp[] >> irule venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct >> fs[wf_function_def]) >>
  gvs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
      venomPassDispatcherTheory.fn_pass_output_def, AllCaseEqs()] >>
  fs[transform_function_supply_fold] >>
  drule_all (SIMP_RULE (srw_ss()) [] mm_supply_label_fold) >>
  simp[EVERY_MEM] >> strip_tac >> rpt strip_tac >> first_x_assum drule >> metis_tac[]
QED

Triviality branch_block_label_refs:
  branch_opt_block_supply dfg live su bb = (dst,su') /\
  (!v i. dfg_get_def dfg v = SOME i /\ i.inst_opcode = ISZERO ==>
         !l. HD i.inst_operands <> Label l) ==>
  dst.bb_label = bb.bb_label /\
  label_refs_from (K F) bb.bb_instructions dst.bb_instructions
Proof
  strip_tac >> drule branch_opt_block_supply_cases >> strip_tac >> gvs[] >>
  rpt strip_tac >> gvs[]
  >- (qexists_tac `j` >> simp[])
  >- (qexists_tac `j` >> simp[])
  >- (rename1 `t.inst_opcode = JNZ` >> qexists_tac `t` >>
      simp[inst_value_operands_def] >> metis_tac[])
  >- (qexists_tac `j` >> simp[]) >>
  rename1 `t.inst_opcode = JNZ` >> qexists_tac `t` >> simp[inst_value_operands_def]
QED

Triviality branch_blocks_label_refs:
  !bbs su dst su'.
    branch_opt_blocks_supply dfg live su bbs = (dst,su') /\
    (!v i. dfg_get_def dfg v = SOME i /\ i.inst_opcode = ISZERO ==>
           !l. HD i.inst_operands <> Label l) ==>
    MAP (\bb. bb.bb_label) dst = MAP (\bb. bb.bb_label) bbs /\
    label_refs_from (K F) (fn_insts_blocks bbs) (fn_insts_blocks dst)
Proof
  Induct >> simp[branchOptDefsTheory.branch_opt_blocks_supply_def,
                 pairTheory.pair_case_eq, fn_insts_blocks_def] >>
  rpt gen_tac >> strip_tac >> gvs[fn_insts_blocks_def, Excl "MEM_APPEND"] >>
  drule_all branch_block_label_refs >> strip_tac >>
  first_x_assum drule_all >> strip_tac >> simp[] >>
  rpt strip_tac >> first_x_assum drule >>
  disch_then (qx_choose_then `src` strip_assume_tac) >>
  qexists_tac `src` >> simp[] >> rpt strip_tac >>
  first_x_assum drule_all >> simp[]
QED

(* BranchOptimization only changes JNZs; the replacement tests a variable
   or the non-label operand of an existing ISZERO. *)
Theorem branch_opt_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_BranchOptimization)
Proof
  irule pass_data_refs_from_insts >> rpt gen_tac >> strip_tac >>
  drule_all label_ref_input_shape >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     pairTheory.pair_case_eq] >>
  gvs[venomPassDispatcherTheory.fn_pass_output_def,
      branchOptDefsTheory.branch_opt_function_supply_def, pairTheory.pair_case_eq] >>
  drule branch_blocks_label_refs >> impl_tac
  >- (rpt gen_tac >> strip_tac >> gen_tac >>
      drule dfgAnalysisPropsTheory.dfg_build_function_correct >> strip_tac >>
      `inst_wf i` by metis_tac[fn_inst_wf_def, venomFnInstsProofsTheory.fn_insts_mem_block] >>
      fs[EVERY_MEM] >>
      `o2_label_positions_ok i` by metis_tac[] >>
      Cases_on `i.inst_operands`
      >- (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def]) >>
      qpat_x_assum `!j. MEM j (fn_insts fn) ==> o2_label_positions_ok j` kall_tac >>
      qpat_x_assum `o2_label_positions_ok i` mp_tac >>
      simp[] >> rename1 `i.inst_operands = op::ops` >> Cases_on `op` >> simp[] >>
      pure_once_rewrite_tac [o2_label_positions_ok_def] >>
      asm_simp_tac bool_ss [pairTheory.pair_case_thm, opcode_case_def] >>
      pure_once_rewrite_tac [label_positions_ok_def] >>
      simp[stackPlanTypesTheory.is_label_operand_def]) >>
  simp[fn_labels_def, fn_insts_def] >> strip_tac >> simp[]
QED

Triviality ac_iszero_no_label:
  !dfg vis op. ac_get_iszero_operand dfg vis op <> SOME (Label l)
Proof
  ho_match_mp_tac assertCombinerDefsTheory.ac_get_iszero_operand_ind >>
  rpt gen_tac >> strip_tac >>
  simp[Once assertCombinerDefsTheory.ac_get_iszero_operand_def] >>
  rpt (CASE_TAC >> gvs[]) >> metis_tac[]
QED

Triviality ac_merge_label_member:
  !xs cands mp su ys su'.
    ac_merge_insts cands mp su xs = (ys,su') /\
    (!mc. MEM mc cands ==> mc.mc_first_pred <> Label l /\ mc.mc_second_pred <> Label l) /\
    (!k. ~MEM (k,Label l) mp) ==>
    !j. MEM j ys /\ MEM (Label l) j.inst_operands ==> MEM j xs
Proof
  Induct >> simp[assertCombinerDefsTheory.ac_merge_insts_def,
                 pairTheory.pair_case_eq] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  rename1 `ac_merge_inst cands mp su head = (mp1,head_out,s1)` >>
  rename1 `ac_merge_insts cands mp1 s1 tail = (outs,s2)` >>
  drule ac_merge_inst_operands >> strip_tac >>
  rpt strip_tac
  >- (Cases_on `EXISTS (\mc. mc.mc_first_id = head.inst_id) cands` >>
      drule ac_merge_inst_cases >> strip_tac >> gvs[Excl "NOT_EXISTS"] >>
      metis_tac[alistTheory.ALOOKUP_MEM]) >>
  disj2_tac >> first_x_assum irule >> simp[] >>
  qexistsl_tac [`cands`, `mp1`, `s1`, `s2`, `outs`] >> simp[] >>
  rpt strip_tac >> qpat_assum `!k p. MEM (k,p) mp1 ==> _` drule >>
  simp[] >> metis_tac[]
QED

Triviality ac_blocks_label_member:
  ac_transform_blocks dfg su bbs = (dst,su') /\
  MEM j (fn_insts_blocks dst) /\ MEM (Label l) j.inst_operands ==>
  MEM j (fn_insts_blocks bbs)
Proof
  simp[MEM_fn_insts_blocks_iff] >> rpt strip_tac >>
  drule ac_transform_blocks_rel >> strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> simp[] >> rpt strip_tac >>
  qpat_x_assum `ac_transform_block _ _ _ = _` mp_tac >>
  simp[assertCombinerDefsTheory.ac_transform_block_def, pairTheory.pair_case_eq] >>
  strip_tac >> gvs[] >> rename1 `MEM srcbb bbs` >>
  qexists_tac `srcbb` >> simp[] >>
  drule ac_merge_label_member >> disch_then (qspecl_then [`l`, `j`] irule) >>
  simp[] >> qexists_tac `l` >> simp[] >> qx_gen_tac `cand` >> strip_tac >>
  mp_tac (Q.SPECL [`dfg`, `srcbb.bb_instructions`, `NONE`, `cand`,
                    `\op. op <> Label l`] ac_scan_block_preds) >>
  simp[ac_iszero_no_label]
QED

(* AssertCombiner emits only label-free replacements: its ISZERO search
   returns a variable or literal, never a label. *)
Theorem ac_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_AssertCombiner)
Proof
  irule pass_data_refs_ok_class >> rpt gen_tac >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     venomPassDispatcherTheory.fn_pass_output_def, pairTheory.pair_case_eq] >>
  gvs[assertCombinerDefsTheory.ac_transform_function_def, pairTheory.pair_case_eq] >>
  conj_tac
  >- (drule ac_transform_blocks_rel >> disch_then (assume_tac o MATCH_MP ac_list_rel_labels) >>
      simp[fn_labels_def]) >>
  simp[fn_insts_def] >> conj_tac >> rpt strip_tac
  >- metis_tac[ac_blocks_label_member, MEM] >>
  metis_tac[ac_blocks_label_member, value_operands_subset]
QED

Triviality cse_data_ref_labels:
  fn_labels (cse_function cutoff fn) = fn_labels fn
Proof
  simp[cseDefsTheory.cse_function_def] >>
  Cases_on `cse_iterate cutoff fn` >>
  simp[passSharedDefsTheory.clear_nops_function_def,
       passSharedDefsTheory.clear_nops_block_def, fn_labels_def,
       MAP_MAP_o, combinTheory.o_DEF] >>
  rename1 `cse_iterate cutoff fn = SOME dst` >>
  qpat_x_assum `cse_iterate _ _ = SOME _` mp_tac >>
  simp[cseDefsTheory.cse_iterate_def, GSYM fn_labels_def] >>
  qid_spec_tac `dst` >> ho_match_mp_tac (GEN_ALL WhileTheory.OWHILE_INV_IND) >>
  simp[cseSsaPropsTheory.cse_single_pass_cfg]
QED

(* CSE preserves block labels across its fixpoint; a label-bearing
   instruction is retained unchanged. *)
Theorem cse_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_CSE gas_heuristic)
Proof
  irule pass_data_refs_ok_class >> rpt gen_tac >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     venomPassDispatcherTheory.fn_pass_output_def] >> gvs[cse_data_ref_labels] >>
  conj_tac >> rpt strip_tac
  >- metis_tac[cse_function_operand_origin, MEM] >>
  metis_tac[cse_function_operand_origin, value_operands_subset]
QED

(* Pruning preserves block labels, and any instruction with a label
   operand is unchanged. *)
Theorem fmp_prune_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_FmpPrune)
Proof
  irule pass_data_refs_ok_class >> rpt gen_tac >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     AllCaseEqs()] >> gvs[venomPassDispatcherTheory.fn_pass_output_def] >>
  conj_tac
  >- (drule fmp_prune_function_cases >> strip_tac >> simp[fn_labels_def] >>
      Cases_on `fn.fn_blocks` >>
      gvs[fmp_prune_delete_blocks, fmp_prune_kept_block_def, MAP_MAP_o,
          combinTheory.o_DEF]) >>
  conj_tac >> rpt strip_tac
  >- metis_tac[fmp_prune_operand_origin, MEM] >>
  metis_tac[fmp_prune_operand_origin, value_operands_subset]
QED

(* Dead-store elimination retains block labels and only replaces stores
   by operand-free NOPs. *)
Theorem dse_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_DeadStoreElimination space)
Proof
  irule pass_data_refs_from_insts >> rpt gen_tac >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_dead_store,
     AllCaseEqs()] >> gvs[venomPassDispatcherTheory.fn_pass_output_def] >>
  qspecl_then [`space`, `fn`] assume_tac
    deadStoreElimRefPropsTheory.dse_ref_function_space_block_origin >>
  conj_tac
  >- (gvs[fn_labels_def, LIST_REL_EL_EQN] >>
      simp[LIST_EQ_REWRITE, EL_MAP]) >>
  simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> rpt strip_tac >>
  drule_all LIST_REL_MEM_IMP >> simp[] >> strip_tac >>
  qpat_x_assum `LIST_REL _ _ fn.fn_blocks` kall_tac >>
  rename1 `MEM srcbb fn.fn_blocks` >>
  drule_all LIST_REL_MEM_IMP >> simp[] >> strip_tac
  >- (qexists_tac `j` >> simp[] >> metis_tac[]) >>
  rename1 `MEM src srcbb.bb_instructions` >>
  qexists_tac `src` >> gvs[passSharedDefsTheory.mk_nop_inst_def, inst_value_operands_def] >>
  metis_tac[]
QED

Triviality concretize_inst_label_refs:
  !p i. inst_label_refs_from (K F) i (concretize_inst_with_positions p i)
Proof
  rpt gen_tac >> Cases_on `i.inst_opcode = ALLOCA` >>
  simp[concretizeMemLocDefsTheory.concretize_inst_with_positions_def] >>
  rpt CASE_TAC >> simp[inst_value_operands_def,
    passSharedDefsTheory.mk_assign_inst_def, passSharedDefsTheory.mk_nop_inst_def]
QED

(* Concretization is either the identity or rewrites ALLOCA to an
   operand-free NOP or an ASSIGN of a literal. *)
Theorem concretize_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_ConcretizeMemLoc)
Proof
  irule pass_data_refs_from_insts >> rpt gen_tac >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_concretize,
     AllCaseEqs()] >> gvs[] >>
  Cases_on `fn.fn_eom`
  >- (drule_all concretizeStageShapeTheory.concretize_function_fresh_positions >>
      disch_then (qx_choose_then `layout` strip_assume_tac) >>
      Cases_on `observed.cu_context.ctx_entry = SOME fn.fn_name` >>
      gvs[concretizeMemLocDefsTheory.apply_context_concretize_layout_def,
          concretizeMemLocDefsTheory.apply_concretize_layout_def,
          fn_labels_def, fn_insts_def,
          GSYM concretizeStepStructureTheory.concretize_positions_labels] >>
      simp[GSYM fn_insts_def, GSYM fn_labels_def,
           concretizeStepStructureTheory.concretize_positions_labels] >>
      rpt strip_tac >> drule concretizeStepRetpcTheory.concretize_positions_fn_preimage >>
      disch_then (qx_choose_then `src` strip_assume_tac) >>
      qexists_tac `src` >> gvs[] >>
      mp_tac (Q.SPECL [`layout.cl_positions`, `src`] concretize_inst_label_refs) >>
      simp[] >> strip_tac >> metis_tac[]) >>
  gvs[concretizeMemLocDefsTheory.concretize_function_fuel_in_context_def,
      concretizeMemLocDefsTheory.fn_has_static_layout_def, AllCaseEqs()] >>
  metis_tac[]
QED

Triviality positional_label_refs:
  LIST_REL (\x y. !l. x = Label l <=> y = Label l) i.inst_operands ops /\
  (i.inst_opcode = PHI ==> phi_well_formed ops) ==>
  inst_label_refs_from (K F) i (i with inst_operands := ops)
Proof
  strip_tac >> conj_tac
  >- (`!l. MEM (Label l) ops <=> MEM (Label l) i.inst_operands` by
        metis_tac[sue_label_rel_mem] >>
      Cases_on `i.inst_opcode` >>
      gvs[inst_value_operands_def, phi_well_formed_value_no_label] >>
      Cases_on `i.inst_operands` >> Cases_on `ops` >> gvs[] >>
      rpt strip_tac >> gvs[] >> metis_tac[sue_label_rel_mem]) >>
  Cases_on `ops` >> Cases_on `i.inst_operands` >> gvs[] >>
  rpt strip_tac >> gvs[] >> metis_tac[sue_label_rel_mem]
QED

Triviality sue_segment_label_refs:
  EVERY (\a. ?op v. ((?w. op = Var w) \/ (?w. op = Lit w)) /\
      a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\ a.inst_outputs = [v]) pre /\
  inst_label_refs_from (K F) i (i with inst_operands := ops) /\
  MEM j (pre ++ [i with inst_operands := ops]) ==>
  inst_label_refs_from (K F) i j
Proof
  simp[EVERY_MEM] >> rpt strip_tac >> gvs[] >>
  first_x_assum drule >> rpt strip_tac >> gvs[inst_value_operands_def]
QED

Triviality sue_ordinary_label_refs:
  !xs su ys su'. sue_expand_insts_supply dfg su xs = (ys,su') /\
    EVERY (\i. i.inst_opcode <> PHI) xs ==>
  label_refs_from (K F) xs ys
Proof
  Induct >> simp[singleUseExpansionDefsTheory.sue_expand_insts_supply_def,
                 pairTheory.pair_case_eq] >>
  rpt gen_tac >> strip_tac >> gvs[] >> rpt strip_tac
  >- (rename1 `sue_expand_inst_supply dfg su head = _` >>
      drule sue_expand_inst_supply_syntax >>
      disch_then (qx_choose_then `pre` (qx_choose_then `ops` strip_assume_tac)) >>
      qexists_tac `head` >> simp[] >>
      `inst_label_refs_from (K F) head (head with inst_operands := ops)` by
        (irule positional_label_refs >> simp[]) >>
      irule (REWRITE_RULE [combinTheory.K_THM, OR_CLAUSES] sue_segment_label_refs) >>
      qexistsl_tac [`ops`, `pre`] >> gvs[]) >>
  first_x_assum drule_all >>
  disch_then (qx_choose_then `src` strip_assume_tac) >>
  qexists_tac `src` >> simp[] >> rpt strip_tac >> first_x_assum drule_all >> simp[]
QED

Triviality sue_join_label_refs:
  wf_function fn /\ fn_inst_wf fn /\ sue_join_fold fn su = (dg,edits,su') /\
  MEM i (fn_insts fn) /\ MEM j (sue_join_segment edits i) ==>
  inst_label_refs_from (K F) i j
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI`
  >- (drule_all sue_join_fold_phi_edge_copy >>
      disch_then (qx_choose_then `ops` strip_assume_tac) >> gvs[] >>
      `inst_wf i` by metis_tac[fn_inst_wf_def, venomFnInstsProofsTheory.fn_insts_mem_block] >>
      `phi_well_formed i.inst_operands` by
        (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def]) >>
      `phi_well_formed ops` by fs[sue_join_phi_alignment_def] >>
      simp[inst_value_operands_def, phi_well_formed_value_no_label]) >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  drule_all sue_join_fold_segment_source >>
  disch_then (qx_choose_then `pre` (qx_choose_then `ops` strip_assume_tac)) >>
  `inst_label_refs_from (K F) i (i with inst_operands := ops)` by
    (irule positional_label_refs >> simp[]) >>
  irule sue_segment_label_refs >> qexistsl_tac [`ops`, `pre`] >> gvs[]
QED

(* SingleUseExpansion preserves label positions in ordinary instructions,
   and its PHI edge copies only replace value variables. *)
Theorem sue_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_SingleUseExpansion)
Proof
  irule pass_data_refs_from_insts >> rpt gen_tac >> strip_tac >>
  drule_all label_ref_input_shape >> strip_tac >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_def,
     pairTheory.pair_case_eq] >> gvs[] >>
  drule sue_expand_function_supply_labels >> simp[GSYM fn_labels_def] >> strip_tac >>
  Cases_on `EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn)`
  >- (Cases_on `sue_expand_blocks_supply (dfg_build_function fn) s fn.fn_blocks` >>
      gvs[singleUseExpansionDefsTheory.sue_expand_function_supply_def] >>
      fs[fn_insts_def, MEM_fn_insts_blocks_iff, PULL_EXISTS] >>
      rpt strip_tac >> drule_all sue_expand_blocks_supply_member >> strip_tac >>
      rename1 `MEM srcbb fn.fn_blocks` >>
      rename1 `sue_expand_block_supply _ su srcbb = (dstbb,_)` >>
      Cases_on `sue_expand_insts_supply (dfg_build_function fn) su srcbb.bb_instructions` >>
      gvs[singleUseExpansionDefsTheory.sue_expand_block_supply_def] >>
      `EVERY (\i. i.inst_opcode <> PHI) srcbb.bb_instructions` by
        (fs[EVERY_MEM, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
      drule_all sue_ordinary_label_refs >>
      disch_then (qx_choose_then `src` strip_assume_tac) >>
      qexistsl_tac [`src`, `srcbb`] >> simp[] >>
      rpt strip_tac >> first_x_assum drule_all >> simp[]) >>
  Cases_on `sue_join_fold fn s` >> rename1 `_ = zz` >> PairCases_on `zz` >>
  drule_all sue_expand_function_supply_join >> strip_tac >>
  gvs[sue_join_project_fn_insts, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `MEM src (fn_insts fn)` >>
  qexists_tac `src` >> simp[] >>
  drule_all sue_join_label_refs >> simp[] >> strip_tac >>
  rpt strip_tac >> first_x_assum drule_all >> simp[]
QED

Triviality dft_flip_label_refs:
  is_flippable i.inst_opcode ==> inst_label_refs_from (K F) i (flip_operands i)
Proof
  Cases_on `i.inst_opcode` >>
  simp[dftDefsTheory.is_flippable_def, venomEffectsTheory.is_commutative_def,
       passSharedDefsTheory.is_comparator_def] >>
  Cases_on `i.inst_operands` >> simp[dftDefsTheory.flip_operands_def] >>
  rename1 `i.inst_operands = a::tail` >> Cases_on `tail` >>
  simp[dftDefsTheory.flip_operands_def] >>
  rename1 `i.inst_operands = a::b::tail` >> Cases_on `tail` >>
  simp[dftDefsTheory.flip_operands_def, passSharedDefsTheory.is_comparator_def,
       passSharedDefsTheory.flip_comparison_opcode_def, inst_value_operands_def] >>
  metis_tac[]
QED

(* DFT only reorders instructions or flips ordinary scalar operands. *)
Theorem dft_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_DFT)
Proof
  irule pass_data_refs_from_insts >> rpt gen_tac >> strip_tac >>
  drule_all_then assume_tac o2WalkCertIntroTheory.walk_step_input_shape >>
  fs[fn_pass_step_def, venomPassDispatcherTheory.execute_configured_fn_pass_dft] >>
  gvs[fn_labels_def, dftCorrectnessTheory.dft_fn_labels_map] >>
  rpt strip_tac >> drule_all o1DftStepTheory.dft_shape_instruction_source_at >>
  disch_then (qx_choose_then `src` strip_assume_tac) >>
  qexists_tac `src` >> gvs[] >>
  drule dft_flip_label_refs >> simp[] >> strip_tac >> metis_tac[]
QED

Theorem cfg_split_block_no_value_label[local]:
  build_split_block_supply s pred target = (split,repls,t) /\
  MEM i split.bb_instructions ==>
  ~MEM (Label l) (inst_value_operands i)
Proof
  strip_tac >> drule supply_split_opcodes >>
  drule supply_split_label_positions >>
  simp[EVERY_MEM] >> ntac 2 disch_tac >>
  `label_positions_ok i` by metis_tac[] >>
  `i.inst_opcode = ASSIGN \/ i.inst_opcode = JMP` by metis_tac[] >>
  simp[inst_value_operands_def] >>
  qpat_x_assum `!e. MEM e _ ==> label_positions_ok e` kall_tac >>
  qpat_x_assum `label_positions_ok i` mp_tac >>
  simp[Once label_positions_ok_def, EVERY_MEM] >>
  metis_tac[stackPlanTypesTheory.is_label_operand_def]
QED

Theorem cfg_split_value_source[local]:
  wf_function src /\ ir_supply_covers_fn s src /\ ir_supply_inst_ok s /\
  fn_inst_wf dst /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts dst) /\
  MEM pred src.fn_blocks /\ MEM target src.fn_blocks /\
  insert_split_supply s src pred target = (dst,t) /\
  MEM j (fn_insts dst) /\ MEM (Label l) (inst_value_operands j) ==>
  MEM j (fn_insts src)
Proof
  strip_tac >> drule insert_split_supply_labels >> strip_tac >>
  drule_all insert_split_supply_inst_image >>
  disch_then (DISJ_CASES_THEN2 assume_tac (qx_choose_then `old` strip_assume_tac))
  >- metis_tac[cfg_split_block_no_value_label] >>
  drule supply_inst_image_metadata >> strip_tac >>
  Cases_on `j.inst_opcode = PHI`
  >- (`inst_wf j` by
        (irule fn_inst_wf_MEM >> metis_tac[]) >>
      qpat_x_assum `inst_wf j` mp_tac >>
      fs[inst_wf_def, inst_value_operands_def] >>
      metis_tac[phi_well_formed_value_no_label]) >>
  Cases_on `is_terminator j.inst_opcode`
  >- (`inst_shape_ok_at ShapeO2 j` by fs[EVERY_MEM] >>
      fs[inst_shape_ok_at_def] >> metis_tac[label_positions_no_terminator_value]) >>
  `j = old` by (irule supply_inst_image_unchanged >> metis_tac[]) >> simp[]
QED

Theorem cfg_split_critical_source[local]:
  wf_function src /\ ir_supply_covers_fn s src /\ ir_supply_inst_ok s /\
  MEM pred src.fn_blocks /\ MEM target src.fn_blocks /\
  fn_cfg_edge src pred.bb_label target.bb_label /\
  insert_split_supply s src pred target = (dst,t) /\
  MEM l (fn_labels dst) /\ 1 < num_preds dst l ==>
  MEM l (fn_labels src) /\ 1 < num_preds src l
Proof
  strip_tac >> drule insert_split_supply_labels >> strip_tac >>
  drule_all insert_split_supply_num_preds >> strip_tac >>
  fs[MEM_APPEND] >> (bossLib.gvs [])
QED

Theorem cfg_split_steps_refs[local]:
  wf_function src /\ ir_supply_covers_fn s src /\ ir_supply_inst_ok s /\
  fn_inst_wf src /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts src) /\
  RTC cfg_norm_split_step (s,src) (t,dst) ==>
  wf_function dst /\ ir_supply_covers_fn t dst /\ ir_supply_inst_ok t /\
  fn_inst_wf dst /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts dst) /\
  (!i l. MEM i (fn_insts dst) /\ MEM (Label l) (inst_value_operands i) ==>
         MEM i (fn_insts src)) /\
  (!l. MEM l (fn_labels dst) /\ 1 < num_preds dst l ==>
       MEM l (fn_labels src) /\ 1 < num_preds src l)
Proof
  disch_then strip_assume_tac >>
  mp_tac (Q.INST [`P` |-> `\u fn.
    wf_function fn /\ ir_supply_covers_fn u fn /\ ir_supply_inst_ok u /\
    fn_inst_wf fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) /\
    (!i l. MEM i (fn_insts fn) /\ MEM (Label l) (inst_value_operands i) ==>
           MEM i (fn_insts src)) /\
    (!l. MEM l (fn_labels fn) /\ 1 < num_preds fn l ==>
         MEM l (fn_labels src) /\ 1 < num_preds src l)`]
    cfg_norm_split_steps_invariant) >>
  BETA_TAC >> impl_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all insert_split_supply_ir_covered >> strip_tac >>
      drule_all_then assume_tac insert_split_supply_wf_function >>
      drule_all_then assume_tac insert_split_supply_fn_inst_wf >>
      drule_all_then assume_tac o1ContractCfgNormStepTheory.insert_split_supply_inst_shape_at >>
      simp[] >> conj_tac
      >- (rpt gen_tac >> strip_tac >>
          drule_all_then assume_tac cfg_split_value_source >> metis_tac[]) >>
      rpt gen_tac >> strip_tac >>
      drule_all cfg_split_critical_source >> metis_tac[]) >>
  disch_then (qspecl_then [`s`,`src`,`t`,`dst`] mp_tac) >> simp[]
  >> (metisTools.METIS_TAC [])
QED

Theorem cfg_scan_relabel_critical[local]:
  !bs snapshot fn s dst changed rels t e.
  find_and_split_supply snapshot fn s bs = SOME (dst,changed,rels,t) /\
  MEM e rels ==>
  MEM (FST e) (MAP (\bb. bb.bb_label) bs) /\ 1 < num_preds snapshot (FST e)
Proof
  Induct >- simp[find_and_split_supply_def] >>
  rpt gen_tac >> simp[Once find_and_split_supply_def, num_preds_def] >>
  simp[AllCaseEqs(), PULL_EXISTS] >>
  fs[num_preds_def] >> rpt strip_tac >> gvs[] >>
  metis_tac[arithmeticTheory.NOT_LESS_EQUAL]
QED

Theorem cfg_round_relabel_critical[local]:
  cfg_norm_round_supply s fn = SOME (dst,changed,rels,t) ==>
  EVERY (\e. MEM (FST e) (fn_labels fn) /\ 1 < num_preds fn (FST e)) rels
Proof
  simp[cfg_norm_round_supply_def, EVERY_MEM, fn_labels_def] >>
  metis_tac[cfg_scan_relabel_critical]
QED

Theorem cfg_iter_ref_sources[local]:
  !n s src dst rels t.
  wf_function src /\ ir_supply_covers_fn s src /\ ir_supply_inst_ok s /\
  fn_inst_wf src /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts src) /\
  cfg_norm_iter_supply n s src = SOME (dst,rels,t) ==>
  RTC cfg_norm_split_step (s,src) (t,dst) /\
  EVERY (\e. MEM (FST e) (fn_labels src) /\ 1 < num_preds src (FST e)) rels
Proof
  Induct >- simp[cfg_norm_iter_supply_def] >>
  rpt gen_tac >>
  Cases_on `cfg_norm_round_supply s src` >> simp[cfg_norm_iter_supply_def] >>
  rename1 `cfg_norm_round_supply s src = SOME r` >> PairCases_on `r` >>
  rename1 `cfg_norm_round_supply s src = SOME (mid,changed,here,u)` >>
  ntac 5 (simp[GSYM AND_IMP_INTRO] >> disch_tac) >>
  drule_all_then assume_tac cfg_norm_round_supply_cases >>
  drule_then assume_tac cfg_round_relabel_critical >>
  Cases_on `changed` >> simp[AllCaseEqs()] >>
  disch_then strip_assume_tac >> gvs[] >>
  drule_all cfg_split_steps_refs >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  simp[EVERY_APPEND] >> conj_tac
  >- metis_tac[relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem cfg_djmp_target_blocks[local]:
  wf_function fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) ==>
  ((?i sel ops. MEM i (fn_insts fn) /\ i.inst_opcode = DJMP /\
              i.inst_operands = sel::ops /\ MEM (Label l) ops) <=>
   ?bb. MEM bb (block_preds fn l) /\ bb_ends_in_djmp bb)
Proof
  disch_then strip_assume_tac >> iff_tac
  >- (disch_then (qx_choose_then `i` (qx_choose_then `sel`
          (qx_choose_then `ops` strip_assume_tac))) >>
      drule venomFnInstsProofsTheory.fn_insts_mem_block >> strip_tac >>
      rename1 `MEM bb fn.fn_blocks` >> qexists_tac `bb` >>
      `i = LAST bb.bb_instructions` by
        (irule bb_well_formed_terminator_last >>
         fs[wf_function_def, is_terminator_def]) >>
      `bb.bb_instructions <> []` by (strip_tac >> fs[]) >>
      simp[block_preds_def, MEM_FILTER, bb_ends_in_djmp_def,
           cfgNormSupplySimTheory.bb_succs_instructions, MEM_REVERSE, MEM_nub,
           get_successors_mem_label, is_terminator_def] >>
      gvs[is_terminator_def]) >>
  simp[block_preds_def, MEM_FILTER, bb_ends_in_djmp_def] >> strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >>
  qabbrev_tac `i = LAST bb.bb_instructions` >>
  `MEM i (fn_insts fn)` by
    (irule venomFnInstsProofsTheory.MEM_fn_insts >> qexists_tac `bb` >>
     simp[Abbr `i`, rich_listTheory.MEM_LAST_NOT_NIL]) >>
  `MEM (Label l) i.inst_operands` by
    (fs[Abbr `i`, cfgNormSupplySimTheory.bb_succs_instructions, MEM_REVERSE, MEM_nub,
           get_successors_mem_label]) >>
  `inst_shape_ok_at ShapeO2 i` by fs[EVERY_MEM] >>
  Cases_on `i.inst_operands` >> fs[] >>
  rename1 `i.inst_operands = sel::ops` >>
  qexistsl_tac [`i`,`sel`,`ops`] >> simp[] >>
  qpat_x_assum `inst_shape_ok_at ShapeO2 i` mp_tac >>
  simp[inst_shape_ok_at_def, Once o2_label_positions_ok_def] >>
  metis_tac[stackPlanTypesTheory.is_label_operand_def]
QED

Theorem cfg_djmp_trace_backwards[local]:
  wf_function src /\ ir_supply_covers_fn s src /\ ir_supply_inst_ok s /\
  cfg_norm_function_supply s src = SOME (dst,rels,t) /\
  wf_function dst /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts dst) /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts src) /\
  MEM i (fn_insts dst) /\ i.inst_opcode = DJMP /\
  i.inst_operands = sel::ops /\ MEM (Label l) ops ==>
  ?j sel0 ops0 l0. MEM j (fn_insts src) /\ j.inst_opcode = DJMP /\
     j.inst_operands = sel0::ops0 /\ MEM (Label l0) ops0 /\
     l = relabel_label rels l0
Proof
  strip_tac >>
  `?bb. MEM bb (block_preds dst l) /\ bb_ends_in_djmp bb` by
    (irule (iffLR cfg_djmp_target_blocks) >> simp[] >> metis_tac[]) >>
  rename1 `MEM bb (block_preds dst l)` >>
  drule_all cfg_norm_function_supply_djmp_trace >> strip_tac >>
  `l IN {k | MEM bb.bb_label
               (MAP (\b. b.bb_label) (FILTER bb_ends_in_djmp (block_preds dst k)))}` by
    (simp[MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  qpat_x_assum `!a. _ = IMAGE _ _` (qspec_then `bb.bb_label`
    (mp_tac o Q.AP_TERM `(\ss:string set. l IN ss)`)) >>
  simp[pred_setTheory.IN_IMAGE] >> strip_tac >>
  rename1 `l = relabel_label rels k` >>
  `?bb. MEM bb (block_preds src k) /\ bb_ends_in_djmp bb` by
    (fs[MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  `?j sel0 ops0. MEM j (fn_insts src) /\ j.inst_opcode = DJMP /\
     j.inst_operands = sel0::ops0 /\ MEM (Label k) ops0` by
    (irule (iffRL cfg_djmp_target_blocks) >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem cfg_entry_num_preds_zero[local]:
  first_block_no_preds fn /\ fn_entry_label fn = SOME fn.fn_name ==>
  num_preds fn fn.fn_name = 0
Proof
  strip_tac >>
  `(HD fn.fn_blocks).bb_label = fn.fn_name` by
    (qpat_x_assum `fn_entry_label fn = _` mp_tac >>
     simp[fn_entry_label_def, entry_block_def] >> IF_CASES_TAC >> simp[]) >>
  fs[first_block_no_preds_def, num_preds_def, block_preds_def, FILTER_EQ_NIL]
QED

(* Edge splitting transports DJMP targets by the recorded relabels.
   Value-label instructions survive unchanged; relabel sources come from
   input blocks with more than one predecessor. *)
Theorem cfg_norm_data_refs_ok:
  pass_data_refs_ok rpolicy (CFP_Simple VP_CFGNormalization)
Proof
  pure_rewrite_tac[pass_data_refs_ok_def] >> rpt gen_tac >>
  disch_then strip_assume_tac >>
  drule_all_then assume_tac o2WalkCertIntroTheory.walk_step_input_shape >>
  drule_all label_ref_input_shape >> strip_tac >>
  fs[o1_fn_shape_at_def, fn_shape_ok_at_def, fn_pass_step_def] >>
  Cases_on `cfg_norm_function_supply s fn` >> fs[] >>
  rename1 `cfg_norm_function_supply s fn = SOME r` >> PairCases_on `r` >>
  rename1 `cfg_norm_function_supply s fn = SOME (dst,rels,t)` >>
  gvs[unitLabelMapTheory.resolve_label_map_def,
      unitLabelMapTheory.resolve_label_entries_def] >>
  `ir_supply_covers_fn s fn` by (irule ir_supply_covers_unit_member >> metis_tac[]) >>
  `RTC cfg_norm_split_step (s,fn) (t,dst) /\
   EVERY (\e. MEM (FST e) (fn_labels fn) /\ 1 < num_preds fn (FST e)) rels` by
    (irule cfg_iter_ref_sources >> fs[cfg_norm_function_supply_def] >>
     metis_tac[]) >>
  drule_all cfg_split_steps_refs >> strip_tac >>
  rpt conj_tac
  >- (drule_all cfg_norm_function_supply_label_bounds >>
      metis_tac[o1ContractCfgNormStepTheory.supply_formal_label_not_reserved])
  >- metis_tac[]
  >- (rpt gen_tac >> strip_tac >> irule cfg_djmp_trace_backwards >> metis_tac[]) >>
  drule_all_then assume_tac cfg_entry_num_preds_zero >>
  simp[EVERY_MEM] >> qx_gen_tac `e` >> strip_tac >>
  qpat_assum `EVERY _ rels` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `e` mp_tac) >> simp[] >>
  Cases_on `FST e = fn.fn_name` >> simp[]
QED

Theorem o2_fn_passes_data_refs_ok:
  EVERY (pass_data_refs_ok rp) o2_fn_passes
Proof
  simp[o2_fn_passes_def, scfg_data_refs_ok, make_ssa_pass_data_refs_ok,
       phi_elim_data_refs_ok, af_data_refs_ok, ao_data_refs_ok,
       sccp_data_refs_ok, ae_data_refs_ok, m2v_data_refs_ok, le_data_refs_ok,
       rta_data_refs_ok, ircf_data_refs_ok, riacf_data_refs_ok,
       lower_dload_data_refs_ok, ru_data_refs_ok, dse_data_refs_ok,
       cse_data_refs_ok, concretize_data_refs_ok, fmp_lower_data_refs_ok,
       mm_data_refs_ok, branch_opt_data_refs_ok, ac_data_refs_ok,
       fmp_prune_data_refs_ok, sue_data_refs_ok, dft_data_refs_ok,
       cfg_norm_data_refs_ok]
QED
