(* Assembly and memory facts at the selected raw deployment entry. *)
Theory e2eDeployAtMarks
Ancestors linkedDeployEntry[qualified]
  codegenLabelDisciplined fnPlanPlaceRevertPostamble finite_map
  ownSymSrcUnit codegenSymOwnRel ctorDeployRawEntryFacts
  e2eDeployDefs e2eDefs ctorDeployDefs deployUnitExecution deployUnitExitSafe
  totalBalanceOverflowCore
  ctorDeployMemoryFrontier ctorDeployImmBudget ctorDeployInitcode
  ctorDeployEntry ctorDeployShape ctorDeployDefsReach ctorDeployDead
  ctorDeployLoweringSource
  ctorDeployFrame compileVyper codegen e2eProducers e2eComposition e2eEntry
  o1PipelineCorrect o1PipelineCompose o1PassContract codegenCorrectness passSimulationDefs
  lowerDloadDefs gasSummary vyperStorageFootprint
  deploySymSrcGeneratorFrame[qualified] runtimeSymSrcPackageTransport[qualified] codegenAsmOpt codegenSymRel codegenEntryRel asmFrameRel
  compilePhasesProps asmOptimizer contextCodegenRel contextRawReachable
  contextPlanLayoutProps asmDataSuffixProps frameRel codegenRel
  loweringStateRelDefs vyperArith callTrace memSafeRun frameObsStep
  asmOptNonemptyFinalizer o1SymStaticData o1SymStaticPipeline
  venomPipelineDriverProps venomCompilerWf venomWf o1LabelFlowCompose
  stepWriteFootprint deployUnitProducers ctorDeployInitcodeAsm
  immutableCodeLayout codegenEncodingWf unitMemInv deployFrameReplay
  vyperInterpreter

Theorem opt_deploy_asm_rels_own:
  !tops prog prog' am tx es cplan.
    deploy_state_rel tops (assemble prog') am tx es /\
    assemble prog' <> [] ==>
    (opt_deploy_entry_state_own prog prog' cplan tops es).vs_code =
      assemble prog' ++ (opt_deploy_entry_state_own prog prog' cplan tops es).vs_data_section /\
    codegen_asm_entry_rel_reloc (lo_reloc prog prog') cplan prog
      (opt_deploy_entry_state_own prog prog' cplan tops es)
      (entry_asm_state (opt_deploy_entry_state_own prog prog' cplan tops es)
        (shadow_head es)) /\
    asm_frame_rel prog'
      (opt_deploy_entry_state_own prog prog' cplan tops es).vs_data_section
      (shadow_head es)
      (entry_asm_state (opt_deploy_entry_state_own prog prog' cplan tops es)
        (shadow_head es))
      (shadow_head es)
Proof
  rpt gen_tac >>
  qspecl_then [`[(NONE,tops)]`, `[]`, `prog`, `prog'`, `am`, `tx`, `es`,
               `cplan`, `opt_deploy_entry_state_own prog prog' cplan tops es`]
    mp_tac linkedDeployEntryTheory.opt_deploy_asm_rels_own_mods >>
  simp[e2eDeployModsDefsTheory.deploy_state_rel_mods_singleton,
       immSectionDeadTheory.imm_len_mods_singleton, opt_deploy_entry_state_own_def]
QED

(* The bridges at the deployment entry: the S4 memory facts of vs from its
   memory-safe and pointer-safe runs from "__deploy". *)
Theorem deploy_selected_memory_from_checked:
  deploy_phases policy tops (deploy_bc, runtime_bc)
    (rpolicy, dunit, dout, prog, cplan) /\
  vs.vs_alloca_next = imm_len tops /\
  ctx_has_dalloca dunit.cu_context /\
  (ctx_has_dalloca dunit.cu_context ==>
     imm_len tops + unit_alloca_budget dunit.cu_context +
       32 * ctx_dload_count dunit.cu_context <= w2n vs.vs_initial_fmp) /\
  code_layout_valid vs /\
  lookup_function "__deploy" dunit.cu_context.ctx_functions = SOME func /\
  fn_entry_label func = SOME "__deploy" /\
  (!fuel. mem_safe_blocks fuel dunit.cu_context func
     (vs with <| vs_prev_bb := NONE; vs_current_bb := "__deploy";
                 vs_inst_idx := 0 |>)) /\
  (!fuel. ptr_safe_blocks F D (imm_len tops) fuel dunit.cu_context func [] FEMPTY
     entry_taint
     (vs with <| vs_prev_bb := NONE; vs_current_bb := "__deploy";
                 vs_inst_idx := 0 |>)) ==>
  raw_unit_memory_ok dunit.cu_context vs /\
  ptr_discipline F (imm_len tops) dunit.cu_context vs /\
  taint_within F D dunit.cu_context vs /\
  mem_inv dload_offset_ok dunit.cu_context vs /\
  mem_inv dload_headroom_ok dunit.cu_context vs
Proof
  strip_tac >>
  `lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit` by
    fs[deploy_phases_def] >>
  drule lower_vyper_deploy_unit_context_ok >> strip_tac >>
  `dunit.cu_context.ctx_entry = SOME "__deploy"` by
    (drule lower_vyper_deploy_unit_entry >> simp[]) >>
  drule deploy_imm_alloca_budget_ok >> strip_tac >>
  `imm_len tops + unit_alloca_budget dunit.cu_context < dimword (:256)` by
    (fs[wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `ptr_discipline F (imm_len tops) dunit.cu_context vs /\
   taint_within F D dunit.cu_context vs` by
    (match_mp_tac (Q.SPECL [`D`, `imm_len tops`, `dunit.cu_context`,
        `"__deploy"`, `func`, `"__deploy"`, `vs`] lowered_unit_ptr_taint) >>
     simp[]) >>
  `!f inst s. raw_reachable vs dunit.cu_context f inst s ==>
      dalloca_no_wrap inst s /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp` by
    (match_mp_tac (Q.SPECL [`imm_len tops`, `dunit.cu_context`,
        `"__deploy"`, `func`, `"__deploy"`, `vs`] lowered_unit_checked_dalloca_facts) >>
     simp[]) >>
  simp[] >> rpt conj_tac
  >- (qspecl_then [`imm_len tops`, `dunit.cu_context`, `"__deploy"`, `func`,
                   `"__deploy"`, `vs`] mp_tac lowered_unit_raw_memory_ok_from_no_wrap >>
      impl_tac >- (gvs[] >> first_assum ACCEPT_TAC) >> simp[])
  >- (qspecl_then [`dunit.cu_context`, `"__deploy"`, `func`, `"__deploy"`,
                   `vs`] mp_tac lowered_unit_dload_offset_ok >>
      impl_tac >- (gvs[] >> first_assum ACCEPT_TAC) >> simp[]) >>
  qspecl_then [`imm_len tops`, `dunit.cu_context`, `"__deploy"`, `func`, `vs`]
    mp_tac lowered_unit_dload_headroom_ok_from >>
  impl_tac >- (gvs[] >> first_assum ACCEPT_TAC) >> simp[]
QED

Theorem deploy_selected_memory:
  deploy_phases policy tops (deploy_bc, runtime_bc)
    (rpolicy, dunit, dout, prog, cplan) /\
  deploy_source_ok tops am tx /\
  ~ctx_has_dalloca dunit.cu_context /\
  vs.vs_alloca_next = imm_len tops /\
  w2n vs.vs_initial_fmp <= w2n vs.vs_fmp /\
  code_layout_valid vs /\
  lookup_function "__deploy" dunit.cu_context.ctx_functions = SOME func /\
  fn_entry_label func = SOME "__deploy" /\
  (!fuel. mem_safe_blocks fuel dunit.cu_context func
     (vs with <| vs_prev_bb := NONE; vs_current_bb := "__deploy";
                 vs_inst_idx := 0 |>)) /\
  (!fuel. ptr_safe_blocks F D (imm_len tops) fuel dunit.cu_context func [] FEMPTY
     entry_taint
     (vs with <| vs_prev_bb := NONE; vs_current_bb := "__deploy";
                 vs_inst_idx := 0 |>)) ==>
  raw_unit_memory_ok dunit.cu_context vs /\
  ptr_discipline F (imm_len tops) dunit.cu_context vs /\
  taint_within F D dunit.cu_context vs /\
  mem_inv dload_offset_ok dunit.cu_context vs /\
  mem_inv dload_headroom_ok dunit.cu_context vs
Proof
  strip_tac >>
  `lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME dunit` by
    fs[deploy_phases_def] >>
  drule lower_vyper_deploy_unit_context_ok >> strip_tac >>
  drule lower_vyper_deploy_unit_entry >> strip_tac >>
  drule_all deploy_unit_o1_shape_ok >> strip_tac >>
  drule deploy_imm_alloca_budget_ok >> strip_tac >>
  `EVERY pre_fmp_syntax_ok dunit.cu_context.ctx_functions` by
    (rw[listTheory.EVERY_MEM] >> irule source_pre_fmp_syntax_ok >> metis_tac[]) >>
  `imm_len tops + unit_alloca_budget dunit.cu_context < dimword (:256)` by
    (fs[wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  rpt conj_tac
  >- (qspecl_then [`imm_len tops`, `dunit.cu_context`, `"__deploy"`, `func`,
                   `"__deploy"`, `vs`] mp_tac lowered_unit_raw_memory_ok_from >>
      impl_tac >- fs[] >> simp[])
  >- (qspecl_then [`D`, `imm_len tops`, `dunit.cu_context`, `"__deploy"`,
                   `func`, `"__deploy"`, `vs`] mp_tac lowered_unit_ptr_taint >>
      impl_tac >- fs[] >> simp[])
  >- (qspecl_then [`D`, `imm_len tops`, `dunit.cu_context`, `"__deploy"`,
                   `func`, `"__deploy"`, `vs`] mp_tac lowered_unit_ptr_taint >>
      impl_tac >- fs[] >> simp[])
  >- (qspecl_then [`dunit.cu_context`, `"__deploy"`, `func`, `"__deploy"`,
                   `vs`] mp_tac lowered_unit_dload_offset_ok >>
      impl_tac >- fs[] >> simp[]) >>
  qspecl_then [`imm_len tops`, `dunit.cu_context`, `"__deploy"`, `func`, `vs`]
    mp_tac lowered_unit_dload_headroom_ok_from >>
  impl_tac >- fs[] >> simp[]
QED
