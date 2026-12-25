Theory o2MemMergeDloadAbsenceTrial
Ancestors
  o2FnRowCheck o2WalkLowerDloadContracts o1PassContract venomPassSchedule
  venomPassDispatcher venomInst list deadStoreElimRefProps
  o2ScfgOpcodeAbsenceEarly o2DseSyntax o2ScfgOpcodeAbsenceLocal
  o1ContractMakeSsaReplay o1MakeSsaStructuralShape sccpWeakSsa

Theorem fmp_lower_inst_opcode_property[local]:
  fmp_lower_inst infos ctxt runner supply i = SOME (is,supply') /\
  P i.inst_opcode /\ P ADD /\ P NOT /\ P AND /\ P BUMP /\ P ASSIGN /\ P RET ==>
  EVERY (\j. P j.inst_opcode) is
Proof
  strip_tac >> gvs[fmpLowerDefsTheory.fmp_lower_inst_def, AllCaseEqs(),
                   venomInstTheory.mk_inst_def]
QED

(* The existing return-PC parameter may be renumbered, but keeps its opcode. *)
Theorem fmp_root_layout_opcode_property[local]:
  fmp_make_root_layout ctxt func info runner supply =
    SOME (FmpRootLayout n root pc supply') /\
  P FMP_PARAM /\ EVERY (\i. P i.inst_opcode) (fn_insts func) ==>
  EVERY (\i. P i.inst_opcode) (OPTION_TO_LIST root) /\
  EVERY (\i. P i.inst_opcode) (OPTION_TO_LIST pc)
Proof
  strip_tac >>
  gvs[fmpLowerDefsTheory.fmp_make_root_layout_def, AllCaseEqs(),
      venomInstTheory.mk_inst_def] >>
  drule_at (Pat `split_fmp_entry _ = _`)
    fmpStepStructuralTheory.split_fmp_entry_retpc_every >>
  disch_then (qspec_then `\i. P i.inst_opcode` mp_tac) >>
  gvs[callLayoutDefsTheory.OPTION_TO_LIST_def, fmpLowerDefsTheory.set_param_index_def]
QED

(* Strip restore markers, then transport the opcode predicate through lowering. *)
Theorem fmp_lowering_fn_pass_opcode_property:
  fn_pass_step rp (CFP_Simple VP_FmpLowering) observed s f out /\
  P ADD /\ P NOT /\ P AND /\ P BUMP /\ P ASSIGN /\ P RET /\
  P FMP_PARAM /\ P INITIAL_FMP /\
  EVERY (\inst. P inst.inst_opcode) (fn_insts f) ==>
  EVERY (\inst. P inst.inst_opcode) (fn_insts out.fpo_function)
Proof
  strip_tac >> drule fmpStepBridgeTheory.fmp_fn_pass_step_result >> strip_tac >>
  `EVERY (\i. P i.inst_opcode) (fn_insts (strip_dalloca_restores f))` by
    fs[fmpRestoreErasePropsTheory.strip_dalloca_restores_insts, EVERY_MEM, MEM_FILTER] >>
  drule_at (Pat `fmp_lower_function _ _ _ = _`)
    fmpStepPredicateTransportTheory.fmp_lower_function_every >>
  disch_then (qspec_then `\i. P i.inst_opcode` mp_tac) >> simp[] >>
  impl_tac >-
    (conj_tac >-
       (rpt strip_tac >> drule fmp_lower_inst_opcode_property >> fs[EVERY_MEM]) >>
     conj_tac >-
       (rpt strip_tac >>
        drule_at (Pat `fmp_emit_restores _ _ _ = _`)
          fmpStepRewriteTheory.fmp_emit_restores_every >>
        disch_then irule >> simp[venomInstTheory.mk_inst_def]) >>
     conj_tac >-
       (rpt gen_tac >> disch_tac >> drule fmp_root_layout_opcode_property >> simp[]) >>
     rpt strip_tac >> drule_all fmpEntryRootPhaseTheory.fmp_make_entry_roots_bound >>
     disch_then (qspec_then `0` strip_assume_tac) >> simp[]) >>
  simp[]
QED

(* Lift the instruction rewrite through the indexed maps of SCCP's block image. *)
Theorem sccp_fn_pass_opcode_property:
  fn_pass_step rp (CFP_Simple VP_SCCP) observed s f out /\
  P JMP /\ P NOP /\
  EVERY (\inst. P inst.inst_opcode) (fn_insts f) ==>
  EVERY (\inst. P inst.inst_opcode) (fn_insts out.fpo_function)
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, AllCaseEqs()] >>
  strip_tac >>
  qpat_x_assum `out = fn_pass_output _ _` SUBST_ALL_TAC >>
  simp[fn_pass_output_def] >>
  drule sccp_block_image >> strip_tac >>
  fs[fn_insts_def, ctxLookupAgreeHelpersTheory.fn_insts_EVERY_block, EVERY_MAP] >>
  simp[EVERY_MEM, indexedListsTheory.MEM_MAPi, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `idx < LENGTH bb.bb_instructions` >>
  `P (EL idx bb.bb_instructions).inst_opcode` by
    (qpat_assum `EVERY _ f.fn_blocks`
       (qspec_then `bb` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[EL_MEM]) >>
  IF_CASES_TAC >-
    (simp[sccpDefsTheory.sccp_inst_def] >>
     rpt IF_CASES_TAC >> gvs[] >>
     rpt CASE_TAC >> gvs[passSharedDefsTheory.mk_nop_inst_def]) >>
  simp[]
QED

(* Transient DSE: each non-NOP instruction comes from the input. *)
Theorem o2_no_dload_step_30:
  fn_pass_step rp (EL 30 o2_fn_passes) observed s f out /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts out.fpo_function)
Proof
  `EL 30 o2_fn_passes = CFP_DeadStoreElimination AddrSp_Transient` by
    EVAL_TAC >>
  simp[fn_pass_step_def, configured_fn_pass_wf_def] >> strip_tac >>
  qpat_x_assum `fn_pass_output _ _ = _` (SUBST_ALL_TAC o SYM) >>
  simp[fn_pass_output_def, EVERY_MEM] >> gen_tac >> disch_tac >>
  rename1 `MEM i (fn_insts (deadStoreElimRefDefs$dse_ref_function_space _ _))` >>
  Cases_on `i.inst_opcode = NOP` >> gvs[] >>
  drule_all dse_ref_function_space_inst_origin >> fs[EVERY_MEM]
QED

(* AssignElimination preserves the absence of each opcode. *)
Theorem o2_no_dload_step_31:
  fn_pass_step rp (EL 31 o2_fn_passes) observed s f out /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts out.fpo_function)
Proof
  `EL 31 o2_fn_passes = CFP_Simple VP_AssignElimination` by EVAL_TAC >>
  simp[fn_pass_step_def, execute_configured_fn_pass_def, EVERY_CONJ] >>
  strip_tac >>
  qpat_x_assum `fn_pass_output _ _ = _` (SUBST_ALL_TAC o SYM) >>
  simp[fn_pass_output_def, scfg_opcode_absence_assign_elim]
QED

(* RemoveUnusedVariables preserves every instruction predicate. *)
Theorem o2_no_dload_step_32:
  fn_pass_step rp (EL 32 o2_fn_passes) observed s f out /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts out.fpo_function)
Proof
  `EL 32 o2_fn_passes = CFP_Simple VP_RemoveUnusedVariables` by EVAL_TAC >>
  simp[fn_pass_step_def, execute_configured_fn_pass_def] >> strip_tac >>
  qpat_x_assum `fn_pass_output _ _ = _` (SUBST_ALL_TAC o SYM) >>
  simp[fn_pass_output_def] >>
  irule remove_unused_function_preserves_inst_property >> simp[]
QED

(* CSE introduces only ASSIGN or NOP. *)
Theorem o2_no_dload_step_33:
  fn_pass_step rp (EL 33 o2_fn_passes) observed s f out /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts out.fpo_function)
Proof
  `EL 33 o2_fn_passes = CFP_CSE 6` by EVAL_TAC >>
  simp[fn_pass_step_def, execute_configured_fn_pass_def, EVERY_CONJ] >>
  strip_tac >>
  qpat_x_assum `fn_pass_output _ _ = _` (SUBST_ALL_TAC o SYM) >>
  simp[fn_pass_output_def, cse_opcode_absence]
QED

(* AssignElimination again preserves the absence of each opcode. *)
Theorem o2_no_dload_step_34:
  fn_pass_step rp (EL 34 o2_fn_passes) observed s f out /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts out.fpo_function)
Proof
  `EL 34 o2_fn_passes = CFP_Simple VP_AssignElimination` by EVAL_TAC >>
  simp[fn_pass_step_def, execute_configured_fn_pass_def, EVERY_CONJ] >>
  strip_tac >>
  qpat_x_assum `fn_pass_output _ _ = _` (SUBST_ALL_TAC o SYM) >>
  simp[fn_pass_output_def, scfg_opcode_absence_assign_elim]
QED

(* RemoveUnusedVariables again preserves every instruction predicate. *)
Theorem o2_no_dload_step_35:
  fn_pass_step rp (EL 35 o2_fn_passes) observed s f out /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts out.fpo_function)
Proof
  `EL 35 o2_fn_passes = CFP_Simple VP_RemoveUnusedVariables` by EVAL_TAC >>
  simp[fn_pass_step_def, execute_configured_fn_pass_def] >> strip_tac >>
  qpat_x_assum `fn_pass_output _ _ = _` (SUBST_ALL_TAC o SYM) >>
  simp[fn_pass_output_def] >>
  irule remove_unused_function_preserves_inst_property >> simp[]
QED

(* ConcretizeMemLoc preserves the opcode predicate with ASSIGN and NOP allowed. *)
Theorem o2_no_dload_step_36:
  fn_pass_step rp (EL 36 o2_fn_passes) observed s f out /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts out.fpo_function)
Proof
  `EL 36 o2_fn_passes = CFP_Simple VP_ConcretizeMemLoc` by EVAL_TAC >>
  pure_once_asm_rewrite_tac[] >> strip_tac >>
  drule_at (Pat `fn_pass_step _ _ _ _ _ _`)
    (Q.INST [`P` |-> `\opc. opc <> DLOAD /\ opc <> DLOADBYTES`]
      concretizeAllocationFreeTheory.concretize_fn_pass_opcode_property) >>
  fs[EVERY_MEM]
QED

(* The DLOAD exclusion predicate allows all opcodes emitted by FmpLowering. *)
Theorem o2_no_dload_step_37:
  fn_pass_step rp (EL 37 o2_fn_passes) observed s f out /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts out.fpo_function)
Proof
  `EL 37 o2_fn_passes = CFP_Simple VP_FmpLowering` by EVAL_TAC >>
  pure_once_asm_rewrite_tac[] >> strip_tac >>
  drule_at (Pat `fn_pass_step _ _ _ _ _ _`)
    (Q.INST [`P` |-> `\opc. opc <> DLOAD /\ opc <> DLOADBYTES`]
      fmp_lowering_fn_pass_opcode_property) >> simp[]
QED

(* Replay MakeSSA and allow only its additional PHI, ASSIGN and NOP opcodes. *)
Theorem o2_no_dload_step_38:
  fn_pass_step rp (EL 38 o2_fn_passes) observed s f out /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts out.fpo_function)
Proof
  `EL 38 o2_fn_passes = CFP_Simple VP_MakeSSA` by EVAL_TAC >>
  pure_once_asm_rewrite_tac[] >> strip_tac >>
  drule make_ssa_pass_step_replay >> strip_tac >>
  drule_at (Pat `make_ssa_current_fn _ _ = _`)
    (Q.INST [`P` |-> `\opc. opc <> DLOAD /\ opc <> DLOADBYTES`]
      make_ssa_current_fn_opcode_property) >> simp[]
QED

(* PhiElimination retains the source opcode or replaces it with ASSIGN. *)
Theorem o2_no_dload_step_39:
  fn_pass_step rp (EL 39 o2_fn_passes) observed s f out /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts out.fpo_function)
Proof
  `EL 39 o2_fn_passes = CFP_Simple VP_PhiElimination` by EVAL_TAC >>
  simp[fn_pass_step_def, execute_configured_fn_pass_def] >> strip_tac >>
  qpat_x_assum `fn_pass_output (phiTransform$transform_function _) _ = _`
    (SUBST_ALL_TAC o SYM) >>
  simp[fn_pass_output_def, EVERY_MEM] >> gen_tac >> disch_tac >>
  drule phiTransformTheory.phi_transform_function_inst_mem >> strip_tac >>
  gvs[phiTransformTheory.transform_inst_def, AllCaseEqs(), EVERY_MEM]
QED

(* The DLOAD exclusion predicate allows SCCP's JMP and NOP. *)
Theorem o2_no_dload_step_40:
  fn_pass_step rp (EL 40 o2_fn_passes) observed s f out /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts out.fpo_function)
Proof
  `EL 40 o2_fn_passes = CFP_Simple VP_SCCP` by EVAL_TAC >>
  pure_once_asm_rewrite_tac[] >> strip_tac >>
  drule_at (Pat `fn_pass_step _ _ _ _ _ _`)
    (Q.INST [`P` |-> `\opc. opc <> DLOAD /\ opc <> DLOADBYTES`]
      sccp_fn_pass_opcode_property) >> simp[]
QED

(* SimplifyCFG preserves the predicate allowing NOP, ASSIGN and JMP. *)
Theorem o2_no_dload_step_41:
  fn_pass_step rp (EL 41 o2_fn_passes) observed s f out /\
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts out.fpo_function)
Proof
  `EL 41 o2_fn_passes = CFP_Simple VP_SimplifyCFG` by EVAL_TAC >>
  pure_once_asm_rewrite_tac[] >> strip_tac >>
  drule o1ContractSimplifyCfgTheory.simplify_cfg_pass_step_function >>
  disch_then SUBST1_TAC >> simp[simplifyCfgDefsTheory.simplify_cfg_fn_def] >>
  mp_tac (Q.INST [`R` |-> `\opc. opc <> DLOAD /\ opc <> DLOADBYTES`]
    simplifyCfgInvariantTheory.simplify_cfg_fn_with_labels_opcodes) >> simp[]
QED

Theorem fn_steps_preserve_predicate[local]:
  !passes func target.
    fn_steps rp passes func target /\ Q func /\
    EVERY (\pass. !observed supply src out.
      fn_pass_step rp pass observed supply src out /\ Q src ==>
      Q out.fpo_function) passes ==> Q target
Proof
  Induct >> simp[fn_steps_def] >> metis_tac[]
QED

(* Row 30 provides the input invariant; each pass up to MemMerge preserves it. *)
Theorem o2_no_dload_memmerge_input:
  o2_fn_row 30 f /\
  fn_steps rp (TAKE 12 (DROP 30 o2_fn_passes)) f g ==>
  EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts g)
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts f)` by
    fs[o2_fn_row_def] >>
  drule_at (Pat `fn_steps _ _ _ _`)
    (Q.INST [`Q` |-> `\func. EVERY (\i. i.inst_opcode <> DLOAD /\
                                        i.inst_opcode <> DLOADBYTES) (fn_insts func)`]
      fn_steps_preserve_predicate) >>
  simp[] >> disch_then irule >>
  `TAKE 12 (DROP 30 o2_fn_passes) =
    [EL 30 o2_fn_passes; EL 31 o2_fn_passes; EL 32 o2_fn_passes;
     EL 33 o2_fn_passes; EL 34 o2_fn_passes; EL 35 o2_fn_passes;
     EL 36 o2_fn_passes; EL 37 o2_fn_passes; EL 38 o2_fn_passes;
     EL 39 o2_fn_passes; EL 40 o2_fn_passes; EL 41 o2_fn_passes]` by EVAL_TAC >>
  simp[] >>
  conj_tac >- metis_tac[o2_no_dload_step_30] >>
  conj_tac >- metis_tac[o2_no_dload_step_31] >>
  conj_tac >- metis_tac[o2_no_dload_step_32] >>
  conj_tac >- metis_tac[o2_no_dload_step_33] >>
  conj_tac >- metis_tac[o2_no_dload_step_34] >>
  conj_tac >- metis_tac[o2_no_dload_step_35] >>
  conj_tac >- metis_tac[o2_no_dload_step_36] >>
  conj_tac >- metis_tac[o2_no_dload_step_37] >>
  conj_tac >- metis_tac[o2_no_dload_step_38] >>
  conj_tac >- metis_tac[o2_no_dload_step_39] >>
  conj_tac >- metis_tac[o2_no_dload_step_40] >>
  metis_tac[o2_no_dload_step_41]
QED
