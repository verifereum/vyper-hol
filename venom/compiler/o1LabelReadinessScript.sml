(* Preserve the absence of the constructor runtime symbol through an
   actual configured pass. Function shape excludes reserved block labels,
   including labels introduced into PHIs or substituted by CFG passes. *)
Theory o1LabelReadiness
Ancestors
  o1PassContract venomInst list o1LabelReadinessSimple o1LabelReadinessFmp
  o1LabelReadinessCfgNorm o1LabelReadinessDload o1LabelReadinessSsa
  o1LabelReadinessSimplify singleUseExpansionSupplyLabels venomPassDispatcher
  assignElimCorrectness[qualified,ignore_grammar]
  loadElimLabelOrigin[qualified,ignore_grammar]
  venomPassDispatcherProps[qualified,ignore_grammar]
  deadStoreElimRefProps[qualified,ignore_grammar]
  algebraicOptMainShapeProofs[qualified,ignore_grammar]
  acSupplyProofs[qualified,ignore_grammar] assertCombinerDefs
  branchOptSupplyProofs[qualified,ignore_grammar]
  rtaSupplyProofs[qualified,ignore_grammar]
  copyFwdLabels
Libs
  indexedListsTheory

Triviality affine_label_origin:
  MEM (Label l) (affineFoldingDefs$af_transform_inst dfg vi inst).inst_operands ==>
  MEM (Label l) inst.inst_operands
Proof
  simp[affineFoldingDefsTheory.af_transform_inst_def, AllCaseEqs()] >>
  Cases_on `affineFoldingDefs$af_rewrite_inst dfg vi inst` >> gvs[] >>
  gvs[affineFoldingDefsTheory.af_rewrite_inst_def, AllCaseEqs(), MEM] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[]
QED

Triviality phi_label_origin:
  MEM (Label l) (phiTransform$transform_inst dfg inst).inst_operands ==>
  MEM (Label l) inst.inst_operands
Proof
  Cases_on `phiOrigins$phi_single_origin dfg inst` >>
  simp[phiTransformTheory.transform_inst_def]
QED

Triviality assert_elim_label_origin:
  MEM (Label l) (assertElimDefs$assert_elim_inst v inst).inst_operands ==>
  MEM (Label l) inst.inst_operands
Proof
  simp[assertElimDefsTheory.assert_elim_inst_def,
       passSharedDefsTheory.mk_nop_inst_def, AllCaseEqs()] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[]
QED

Triviality lit_codesize_label_origin:
  MEM (Label l) (literalsCodesizeDefs$lit_codesize_inst inst).inst_operands ==>
  MEM (Label l) inst.inst_operands
Proof
  simp[literalsCodesizeDefsTheory.lit_codesize_inst_def, AllCaseEqs()] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[]
QED

Triviality overflow_elim_label_origin:
  !insts idx i.
    MEM i (overflowElimDefs$overflow_elim_block_insts dfg ra lbl idx insts) /\
    MEM (Label l) i.inst_operands ==>
    ?j. MEM j insts /\ MEM (Label l) j.inst_operands
Proof
  Induct >> simp[overflowElimDefsTheory.overflow_elim_block_insts_def] >>
  rpt strip_tac >> gvs[overflowElimDefsTheory.overflow_elim_inst_def,
                      passSharedDefsTheory.mk_nop_inst_def, AllCaseEqs()] >>
  metis_tac[]
QED

Triviality sccp_subst_label_origin:
  !ops. MEM (Label l) (MAP (sccpDefs$const_subst_op vals) ops) <=> MEM (Label l) ops
Proof
  Induct >> simp[] >> Cases_on `h` >>
  simp[sccpDefsTheory.const_subst_op_def, AllCaseEqs()]
QED

Triviality sccp_label_origin:
  MEM (Label l) (sccpDefs$sccp_inst vals inst).inst_operands ==>
  MEM (Label l) inst.inst_operands
Proof
  mp_tac (Q.SPEC `inst.inst_operands`
    (Q.INST [`l` |-> `l`, `vals` |-> `vals`] sccp_subst_label_origin)) >>
  Cases_on `inst.inst_opcode = PHI` >> simp[sccpDefsTheory.sccp_inst_def] >>
  Cases_on `inst.inst_opcode = JNZ` >> simp[]
  >- (rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
      rpt (IF_CASES_TAC >> gvs[]) >> rpt strip_tac >> gvs[] >>
      metis_tac[venomStateTheory.operand_distinct]) >>
  Cases_on `inst.inst_opcode = ASSERT \/ inst.inst_opcode = ASSERT_UNREACHABLE` >>
  simp[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  rpt (IF_CASES_TAC >> gvs[passSharedDefsTheory.mk_nop_inst_def]) >>
  rpt strip_tac >> gvs[passSharedDefsTheory.mk_nop_inst_def]
QED

Triviality rta_inst_label_origin:
  rtaDefs$rta_transform_inst_supply fn s i = (out,s') /\
  MEM j out /\ MEM (Label l) j.inst_operands ==>
  MEM (Label l) i.inst_operands
Proof
  simp[rtaDefsTheory.rta_transform_inst_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[rtaDefsTheory.mk_iszero_inst_def,
    rtaDefsTheory.mk_assert_inst_def, rtaDefsTheory.mk_jmp_inst_def, MEM] >>
  metis_tac[]
QED

Triviality rta_blocks_label_origin:
  !bbs s out s' bb j.
    rtaDefs$rta_transform_blocks_supply fn s bbs = (out,s') /\
    MEM bb out /\ MEM j bb.bb_instructions /\ MEM (Label l) j.inst_operands ==>
    ?b i. MEM b bbs /\ MEM i b.bb_instructions /\ MEM (Label l) i.inst_operands
Proof
  rpt strip_tac >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST [`Q` |-> `\i. MEM (Label l) i.inst_operands`]
    rtaSupplyProofsTheory.rta_transform_blocks_supply_property_origin)) >>
  metis_tac[rta_inst_label_origin]
QED

Triviality ac_label_origin:
  assertCombinerDefs$ac_transform_function s fn = (fn',s') /\
  MEM j (fn_insts fn') /\ MEM (Label l) j.inst_operands ==>
  ?i. MEM i (fn_insts fn) /\ MEM (Label l) i.inst_operands
Proof
  simp[assertCombinerDefsTheory.ac_transform_function_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  `!bb mc. MEM bb fn.fn_blocks /\
    MEM mc (assertCombinerDefs$ac_scan_block (dfg_build_function fn)
      bb.bb_instructions NONE) ==>
    (?i. MEM i (fn_insts fn) /\ MEM mc.mc_first_pred i.inst_operands) /\
    (?i. MEM i (fn_insts fn) /\ MEM mc.mc_second_pred i.inst_operands)` by
    (rpt gen_tac >> strip_tac >>
     qspecl_then [`dfg_build_function fn`, `bb.bb_instructions`, `NONE`, `mc`,
                  `\op. ?i. MEM i (fn_insts fn) /\ MEM op i.inst_operands`]
       mp_tac acSupplyProofsTheory.ac_scan_block_preds >>
     simp[] >> disch_then irule >> rpt strip_tac >>
     drule acSupplyProofsTheory.ac_get_iszero_operand_src >> strip_tac >>
     drule dfgAnalysisPropsTheory.dfg_build_function_correct >> metis_tac[]) >>
  drule acSupplyProofsTheory.ac_transform_blocks_operands >>
  disch_then (qspec_then `\op. ?i. MEM i (fn_insts fn) /\ MEM op i.inst_operands` mp_tac) >>
  fs[venomInstTheory.fn_insts_def] >>
  disch_then (qspecl_then [`j`, `Label l`] mp_tac) >> simp[] >> metis_tac[]
QED

Triviality ao_cmp_flip_scan_label:
  !insts flips removes inserts.
    algebraicOptDefs$ao_cmp_flip_scan dfg insts = (flips,removes,inserts) /\
    EVERY (\i. ~MEM (Label l) i.inst_operands) insts ==>
    EVERY (\(id,opc,w,op). op <> Label l) flips
Proof
  Induct >> simp[algebraicOptDefsTheory.ao_cmp_flip_scan_def] >>
  rpt gen_tac >>
  Cases_on `algebraicOptDefs$ao_cmp_flip_scan dfg insts` >>
  PairCases_on `r` >> simp[] >>
  rpt strip_tac >>
  gvs[Once algebraicOptDefsTheory.ao_cmp_flip_scan_def, AllCaseEqs()] >>
  pairarg_tac >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Triviality ao_cmp_flip_apply_label:
  EVERY (\(id,opc,w,op). op <> Label l) flips /\
  MEM j (algebraicOptDefs$ao_cmp_flip_apply_inst flips removes inserts i) /\
  MEM (Label l) j.inst_operands ==>
  MEM (Label l) i.inst_operands
Proof
  simp[algebraicOptDefsTheory.ao_cmp_flip_apply_inst_def, AllCaseEqs()] >>
  rpt strip_tac >> BasicProvers.EVERY_CASE_TAC >> gvs[MEM] >>
  imp_res_tac alistTheory.ALOOKUP_MEM >>
  gvs[EVERY_MEM, pairTheory.FORALL_PROD] >> res_tac
QED

Triviality ao_post_flip_cmp_label:
  MEM (Label l) (algebraicOptDefs$ao_post_flip_cmp_inst i).inst_operands ==>
  MEM (Label l) i.inst_operands
Proof
  simp[algebraicOptDefsTheory.ao_post_flip_cmp_inst_def, AllCaseEqs()] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[] >> metis_tac[]
QED

(* TEMPORARILY CHEATED - restated over the pass's one fold; its old proof.
Proof
  simp[algebraicOptDefsTheory.ao_cmp_flip_function_supply_def] >>
  pairarg_tac >> simp[] >> rpt strip_tac >> gvs[AllCaseEqs()] >>
  drule_all ao_cmp_flip_scan_label >> strip_tac >>
  fs[algebraicOptDefsTheory.ao_cmp_flip_apply_fn_def, EVERY_MEM,
     venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
     MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) [EVERY_MEM] ao_cmp_flip_apply_label) >>
  metis_tac[]
QED
*)
Triviality ao_cmp_flip_supply_label:
  set insts SUBSET set (fn_insts fn) /\
  algebraicOptDefs$ao_cmp_flip_function_supply (dfg_build_function fn) s insts fn = (out,s') /\
  EVERY (\i. ~MEM (Label l) i.inst_operands) (fn_insts fn) ==>
  EVERY (\i. ~MEM (Label l) i.inst_operands) (fn_insts out)
Proof
  simp[algebraicOptDefsTheory.ao_cmp_flip_function_supply_def] >>
  pairarg_tac >> simp[] >> rpt strip_tac >> gvs[AllCaseEqs()] >>
  `EVERY (\i. ~MEM (Label l) i.inst_operands) insts` by
    fs[EVERY_MEM, pred_setTheory.SUBSET_DEF] >>
  drule_all ao_cmp_flip_scan_label >> strip_tac >>
  fs[algebraicOptDefsTheory.ao_cmp_flip_apply_fn_def, EVERY_MEM,
     venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
     MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) [EVERY_MEM] ao_cmp_flip_apply_label) >>
  metis_tac[]
QED

(* PARKED FOR A TYPECHECK ONLY
Proof
  simp[algebraicOptDefsTheory.ao_transform_function_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  qspecl_then
    [`fn`, `fn with fn_blocks :=
       MAP (\bb. bb with bb_instructions :=
              MAP algebraicOptDefs$ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks`,
     `s`, `bbs`, `s1`, `fn with fn_blocks := bbs`]
    mp_tac algebraicOptMainShapeProofsTheory.ao_main_function_label_support >>
  impl_tac >- simp[] >>
  simp[pred_setTheory.SUBSET_DEF] >> strip_tac >>
  `~MEM l (fn_ir_labels (fn with fn_blocks := bbs))` by metis_tac[] >>
  `EVERY (\i. ~MEM (Label l) i.inst_operands) (fn_insts (fn with fn_blocks := bbs))` by
    (fs[irSupplyTheory.fn_ir_labels_def, irSupplyFreshPropsTheory.blocks_ir_labels_mem,
        venomInstTheory.fn_insts_def, irSupplyTheory.inst_ir_labels_def,
        irSupplyTheory.MEM_operand_ir_labels, MEM_FLAT, MEM_MAP, PULL_EXISTS, EVERY_MEM] >>
     metis_tac[]) >>
  drule_all ao_cmp_flip_supply_label >> strip_tac >>
  fs[algebraicOptDefsTheory.ao_post_flip_cmp_function_def, EVERY_MEM,
       venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
       MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[ao_post_flip_cmp_label]
QED
*)
Triviality ao_label_absent:
  algebraicOptDefs$ao_transform_function_supply s fn = (out,s') /\
  EVERY o2_label_positions_ok (fn_insts fn) /\ ~MEM l (fn_ir_labels fn) ==>
  EVERY (\i. ~MEM (Label l) i.inst_operands) (fn_insts out)
Proof
  strip_tac >>
  qabbrev_tac `fn0 = fn with fn_blocks :=
    MAP (\bb. bb with bb_instructions :=
      MAP algebraicOptDefs$ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks` >>
  Cases_on `FOLDL (algebraicOptDefs$ao_visit (rangeAnalysisDefs$range_analyze fn)
    (algebraicOptDefs$ao_compute_fn_iszero_targets fn0)) (fn0,s)
    (algebraicOptDefs$ao_places fn0)` >>
  rename1 `_ = (mid,s1)` >>
  `out = algebraicOptDefs$ao_post_flip_cmp_function mid` by
    fs[algebraicOptDefsTheory.ao_transform_function_supply_def, Abbr `fn0`] >>
  `set (fn_ir_labels mid) SUBSET set (fn_ir_labels fn)` by
    (qspecl_then [`fn`, `fn0`, `s`, `mid`, `s1`] mp_tac
       algebraicOptMainShapeProofsTheory.ao_main_function_label_support >>
     simp[Abbr `fn0`]) >>
  `~MEM l (fn_ir_labels mid)` by (fs[pred_setTheory.SUBSET_DEF] >> metis_tac[]) >>
  `EVERY (\i. ~MEM (Label l) i.inst_operands) (fn_insts mid)` by
    (fs[irSupplyTheory.fn_ir_labels_def, irSupplyFreshPropsTheory.blocks_ir_labels_mem,
        venomInstTheory.fn_insts_def, irSupplyTheory.inst_ir_labels_def,
        irSupplyTheory.MEM_operand_ir_labels, MEM_FLAT, MEM_MAP, PULL_EXISTS, EVERY_MEM] >>
     metis_tac[]) >>
  fs[algebraicOptDefsTheory.ao_post_flip_cmp_function_def, EVERY_MEM,
     venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
     MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[ao_post_flip_cmp_label]
QED

Triviality instruction_label_origin_of_subset:
  set (FLAT (MAP inst_ir_labels (fn_insts new_fn))) SUBSET
  set (FLAT (MAP inst_ir_labels (fn_insts old_fn))) /\
  MEM inst (fn_insts new_fn) /\ MEM (Label l) inst.inst_operands ==>
  ?original. MEM original (fn_insts old_fn) /\ MEM (Label l) original.inst_operands
Proof
  simp[pred_setTheory.SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS, irSupplyTheory.inst_ir_labels_def,
       irSupplyTheory.MEM_operand_ir_labels] >> metis_tac[]
QED

Theorem fn_pass_step_no_runtime_begin:
  fn_pass_step rpolicy pass observed s fn out /\
  o1_fn_shape observed.cu_context fn /\
  (!inst. MEM inst (fn_insts fn) ==>
    ~MEM (Label "runtime_begin") inst.inst_operands) ==>
  !inst. MEM inst (fn_insts out.fpo_function) ==>
    ~MEM (Label "runtime_begin") inst.inst_operands
Proof
  Cases_on `pass` >>
  TRY (rename1 `CFP_Simple tag` >> Cases_on `tag`) >>
  rpt strip_tac
  >- metis_tac[simple_pass_no_runtime_begin, MEM]
  >- metis_tac[cfgnorm_pass_no_runtime_begin]
  >- metis_tac[simple_pass_no_runtime_begin, MEM]
  >- metis_tac[simple_pass_no_runtime_begin, MEM]
  >- metis_tac[fmp_pass_no_runtime_begin]
  >- metis_tac[dload_pass_no_runtime_begin]
  >- metis_tac[ssa_pass_no_runtime_begin]
  >- metis_tac[simplify_pass_no_runtime_begin]
  >- (gvs[fn_pass_step_def, execute_configured_fn_pass_def, AllCaseEqs()] >>
      metis_tac[sue_expand_function_supply_label_origin]) >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, AllCaseEqs(),
      fn_pass_output_def]
  >~ [`assignElimDefs$assign_elim_function _`]
  >- metis_tac[assignElimCorrectnessTheory.assign_elim_function_label_origin]
  >> fs[venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
  >~ [`affineFoldingDefs$af_transform_function _`]
  >- (gvs[affineFoldingDefsTheory.af_transform_function_def,
          affineFoldingDefsTheory.af_transform_block_def, MEM_FLAT, PULL_EXISTS, MEM_MAP] >>
      metis_tac[affine_label_origin])
  >~ [`assertElimDefs$assert_elim_function _`]
  >- (gvs[assertElimDefsTheory.assert_elim_function_def,
           passSharedDefsTheory.clear_nops_function_def,
           passSharedDefsTheory.clear_nops_block_def,
           passTransformTheory.analysis_function_transform_widen_def,
           passTransformTheory.analysis_block_transform_widen_def,
           passTransformTheory.function_map_transform_def,
           indexedListsTheory.MEM_MAPi, MEM_FLAT, PULL_EXISTS, MEM_MAP, MEM_FILTER] >>
      metis_tac[assert_elim_label_origin, MEM_EL])
  >~ [`phiTransform$transform_function _`]
  >- metis_tac[phi_label_origin,
        SIMP_RULE (srw_ss()) [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
          phiTransformTheory.phi_transform_function_inst_mem]
  >~ [`literalsCodesizeDefs$lit_codesize_function _`]
  >- (gvs[literalsCodesizeDefsTheory.lit_codesize_function_def,
           passTransformTheory.function_map_transform_def,
           passTransformTheory.block_map_transform_def, MEM_FLAT, PULL_EXISTS, MEM_MAP] >>
      metis_tac[lit_codesize_label_origin])
  >~ [`overflowElimDefs$overflow_elim_function _`]
  >- (gvs[overflowElimDefsTheory.overflow_elim_function_def,
           overflowElimDefsTheory.overflow_elim_block_def,
           passSharedDefsTheory.clear_nops_function_def,
           passSharedDefsTheory.clear_nops_block_def,
           MEM_FLAT, PULL_EXISTS, MEM_MAP, MEM_FILTER] >>
      metis_tac[overflow_elim_label_origin])
  >~ [`fmpPruneDefs$fmp_prune_function _ = SOME _`]
  >- (imp_res_tac (SIMP_RULE (srw_ss())
        [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
        venomPassDispatcherPropsTheory.fmp_prune_operand_origin) >>
      metis_tac[])
  >~ [`mem2varDefs$m2v_transform_function_supply _ _ = SOME _`]
  >- (rename1 `mem2varDefs$m2v_transform_function_supply _ _ = SOME result` >>
      PairCases_on `result` >> gvs[] >>
      drule_all (SIMP_RULE (srw_ss())
        [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
        venomPassDispatcherPropsTheory.mem2var_supply_inst_origin) >>
      metis_tac[])
  >~ [`assertCombinerDefs$ac_transform_function _ _ = _`]
  >- (imp_res_tac (SIMP_RULE (srw_ss())
        [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
        ac_label_origin) >>
      metis_tac[])
  >~ [`branchOptDefs$branch_opt_function_supply _ _ _ = _`]
  >- (drule o1ContractCfgNormTheory.o1_fn_shape_label_positions_ok >>
      strip_tac >>
      gvs[o1_fn_shape_def, unitShapeDefsTheory.fn_shape_ok_def] >>
      fs[venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat] >>
      imp_res_tac (SIMP_RULE (srw_ss())
        [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
        branchOptSupplyProofsTheory.branch_opt_function_supply_label_origin) >>
      metis_tac[])
  >~ [`algebraicOptDefs$ao_transform_function_supply _ _ = _`]
  >- (gvs[o1_fn_shape_def, unitShapeDefsTheory.fn_shape_ok_def] >>
      `EVERY o2_label_positions_ok (fn_insts fn)` by
        (fs[EVERY_MEM] >> metis_tac[o2UnitShapeDefsTheory.inst_shape_ok_o2_label_positions_ok]) >>
      `~MEM "runtime_begin" (fn_ir_labels fn)` by
        (Cases_on `fn.fn_blocks` >>
         gvs[irSupplyTheory.fn_ir_labels_def, irSupplyFreshPropsTheory.blocks_ir_labels_mem,
             irSupplyTheory.block_ir_labels_def,
             venomInstTheory.fn_entry_label_def, venomInstTheory.entry_block_def,
             unitShapeDefsTheory.reserved_label_def,
             venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
             irSupplyTheory.inst_ir_labels_def, irSupplyTheory.MEM_operand_ir_labels,
             EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
         metis_tac[]) >>
      drule_all ao_label_absent >>
      simp[EVERY_MEM, EXISTS_MEM, combinTheory.o_DEF, venomInstTheory.fn_insts_def,
           venomWfPropsTheory.fn_insts_blocks_flat] >> metis_tac[])
  >~ [`removeUnusedDefs$remove_unused_function _`]
  >- (imp_res_tac (SIMP_RULE (srw_ss())
        [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
        venomPassDispatcherPropsTheory.remove_unused_function_inst_origin) >>
      Cases_on `inst.inst_operands` >> gvs[] >> metis_tac[MEM])
  >~ [`mmTransformSupply$transform_function_supply _ _ = _`]
  >- (imp_res_tac (SIMP_RULE (srw_ss())
        [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
        venomPassDispatcherPropsTheory.mm_transform_function_supply_label_origin) >>
      metis_tac[])
  >~ [`loadElimDefs$load_elim_function_supplied _ _ = _`]
  >- (`wf_function fn /\ ~MEM "runtime_begin" (fn_labels fn)` by
        (fs[o1_fn_shape_def, unitShapeDefsTheory.fn_shape_ok_def, fn_labels_def,
             MEM_MAP, EVERY_MEM, unitShapeDefsTheory.reserved_label_def] >>
         metis_tac[]) >>
      mp_tac (Q.INST [`l` |-> `"runtime_begin"`, `su` |-> `s`]
        loadElimLabelOriginTheory.le_supplied_label_absent) >>
      simp[EVERY_MEM, EXISTS_MEM, combinTheory.o_DEF,
           venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat] >>
      metis_tac[])
  >~ [`rtaDefs$rta_transform_function_supply _ _ = _`]
  >- (gvs[rtaDefsTheory.rta_transform_function_supply_def,
           AllCaseEqs(), MEM_FLAT, PULL_EXISTS, MEM_MAP] >>
      metis_tac[rta_blocks_label_origin])
  >~ [`sccpDefs$sccp_function _ = SOME _`]
  >- (gvs[sccpDefsTheory.sccp_function_def, AllCaseEqs(),
           passSharedDefsTheory.clear_nops_function_def,
           passSharedDefsTheory.clear_nops_block_def,
           passTransformTheory.analysis_function_transform_def,
           passTransformTheory.analysis_block_transform_def,
           passTransformTheory.function_map_transform_def,
           MEM_FLAT, PULL_EXISTS, MEM_MAP, MEM_FILTER, indexedListsTheory.MEM_MAPi] >>
      metis_tac[sccp_label_origin, MEM_EL])
  >~ [`internalReturnCopyFwdDefs$ircf_transform_function _ _ _ _`]
  >- metis_tac[ircf_preserves_labels, instruction_label_origin_of_subset, fn_insts_def,
               venomWfPropsTheory.fn_insts_blocks_flat]
  >~ [`readonlyInvokeCopyFwdDefs$ricf_transform_function _ _ _ _ _ = SOME _`]
  >- (drule ricf_preserves_labels >>
      metis_tac[instruction_label_origin_of_subset, fn_insts_def,
                venomWfPropsTheory.fn_insts_blocks_flat])
  >~ [`deadStoreElimRefDefs$dse_ref_function_space _ _`]
  >- (rename1 `deadStoreElimRefDefs$dse_ref_function_space space fn` >>
      qspecl_then [`space`, `fn`] assume_tac
        deadStoreElimRefPropsTheory.dse_ref_function_space_block_origin >>
      qpat_x_assum `MEM inst (FLAT _)`
        (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM_FLAT, MEM_MAP]) >>
      gvs[] >>
      drule_all LIST_REL_MEM_IMP >> strip_tac >> gvs[] >>
      qpat_x_assum `LIST_REL _ _ fn.fn_blocks` kall_tac >>
      drule_all LIST_REL_MEM_IMP >> strip_tac >> gvs[passSharedDefsTheory.mk_nop_inst_def] >>
      qpat_x_assum `!src. MEM src (FLAT _) ==> _` (qspec_then `inst` mp_tac) >>
      simp[MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  imp_res_tac (SIMP_RULE (srw_ss())
    [venomInstTheory.fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat]
    venomPassDispatcherPropsTheory.cse_function_operand_origin) >>
  qpat_x_assum `!src. MEM src (FLAT _) ==> _` (qspec_then `inst` mp_tac) >>
  simp[]
QED
