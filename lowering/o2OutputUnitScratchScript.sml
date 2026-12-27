(*
 * Scratch statements: what the rejected-selector arm of the first O2 top
 * (vyper_call_rejected_mods_o2_idle_fwd, o2IdleFwdTop) reads from the walk's
 * output unit.
 *
 * Two texts are O1's over the shape, O1's own being the ShapeO1 instance.
 * Three are twins: O1's name o1_pipeline, whose pass list their proofs read.
 *)
Theory o2OutputUnitScratch
Ancestors
  o2CompileEntry o2PolicySpec compileUnit vyperTypeContract
  vyperCompiler e2eEntry frameOutcome o1PassContract o2PassContract
  o2UnitShapeDefs unitShapeDefs codegenSymO2Rel codegenSymStaticAt
  codegenEntryRel stackPlanGen codegen asmSem venomCompilerTypes venomPolicyTypes
  venomPipelineRunner venomInst venomState vfmContext vfmExecution
  o2EntryProjection linkedOutputLayout venomPipelineData venomPipelineDriverProps
  venomCompilerWf venomWf
  o2PipelineStatements[ignore_grammar] o2PinWalkInput[ignore_grammar]
  o2WalkFirstPathScratch[qualified,ignore_grammar]
  venomPipelineRunnerProps[ignore_grammar] o1OpcodeRunnerPreservation[ignore_grammar]
  o1ComposeSupport[ignore_grammar] ctxLookupAgree[ignore_grammar]
  functionInlinerSnapshotFoldShape[ignore_grammar] functionInlinerSiteShape[ignore_grammar]
  functionInlinerContract[ignore_grammar] functionInlinerDefs[ignore_grammar] cfgTransform[ignore_grammar]
  o2IdleFwdDriver[qualified,ignore_grammar] runtimeUnitShapeMods[qualified,ignore_grammar]
  o1SymStaticData[qualified,ignore_grammar] o2DataLabelRefs[qualified,ignore_grammar]
  o1MakeSsaStructuralShape[qualified,ignore_grammar] venomFnInstsProofs[qualified,ignore_grammar]
  simplifyCfgReferences[qualified,ignore_grammar]

val _ = Parse.hide "tops";

(* As in o2SeedRowsScratch, with the compile run. *)
val compiled = ``
  resolve_o1_policy policy = SOME rp /\
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  o2_unit_pipeline rp unit = SOME out``;

(* ===== Over the shape ===== *)

(* o1_ctx_shape_unit_shape_ok (o1PipelineCompose). *)
Theorem o1_ctx_shape_unit_shape_ok_at:
  !shape unit.
    o1_ctx_shape_at shape unit.cu_context /\ entry_fn_first unit.cu_context ==>
    unit_shape_ok_at shape unit
Proof
  Cases_on `shape` >> rpt strip_tac >>
  fs[o1_ctx_shape_at_def, o1_ctx_shape_def] >>
  `entry_fn_no_ret (HD unit.cu_context.ctx_functions) /\
   get_params (HD (HD unit.cu_context.ctx_functions).fn_blocks).bb_instructions = []` by
    (gvs[entry_fn_first_def, listTheory.EVERY_DEF, o1_fn_shape_def, o1_fn_shape_at_def] >>
     conj_tac >- metis_tac[entry_fn_no_return_no_ret] >>
     irule entry_fn_no_params_get_params >>
     fs[venomWfTheory.wf_function_def, venomWfTheory.fn_has_entry_def]) >>
  gvs[unit_shape_ok_at_def, unit_shape_ok_def, listTheory.EVERY_MEM,
      o1_fn_shape_def, o1_fn_shape_at_def]
QED

(* entry_venom_state_initial_ctx_rel_frame (e2eProducers).  Of the shape it
   reads the entry function alone: it comes first and takes no parameters. *)
Theorem entry_venom_state_initial_ctx_rel_frame_at:
  !shape prog es u cplan ctxt rb rest mr.
    unit_shape_ok_at shape u /\ es.contexts = (ctxt, rb)::rest /\
    evm_state_ok es /\ (?d. es.msdomain = Collect d) /\
    frame_fresh ctxt /\ ctxt.msgParams.outputTo = Memory mr /\
    es.txParams.blockNumber < dimword (:256) /\
    (entry_venom_state prog cplan es).vs_code =
      assemble prog ++ (entry_venom_state prog cplan es).vs_data_section /\
    (lookup_account ctxt.msgParams.callee es.rollback.accounts).code <> [] ==>
    initial_ctx_rel cplan prog u.cu_context (entry_venom_state prog cplan es) es
Proof
  rpt gen_tac >> strip_tac >>
  `entry_fn_first u.cu_context /\
   get_params (HD (HD u.cu_context.ctx_functions).fn_blocks).bb_instructions = []` by
    (Cases_on `shape` >> fs[unit_shape_ok_at_def, unit_shape_ok_def]) >>
  qspecl_then [`es`, `ctxt`, `rb`, `rest`, `prog`, `cplan`]
    mp_tac entry_venom_state_evm_environment >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `initial_state_rel cplan prog 0 (HD u.cu_context.ctx_functions)
     (entry_venom_state prog cplan es) es` by
    gvs[e2eDefsTheory.frame_fresh_def, initial_state_rel_def, stack_params_rel_def,
        entry_venom_state_fresh, entry_venom_state_frame_fields,
        entry_venom_state_created_in_tx, contextPlanLayoutPropsTheory.asm_pc_to_offset_zero,
        contextCodegenRelTheory.context_memory_rel_def] >>
  `ctxt.msgParams.parsed = parse_code 0 FEMPTY ctxt.msgParams.code` by
    gvs[e2eDefsTheory.evm_state_ok_def, vfmExecutionPropTheory.wf_state_def, vfmExecutionPropTheory.wf_context_def] >>
  `(entry_venom_state prog cplan es).vs_params = []` by
    simp[entry_venom_state_def, venomStateTheory.init_venom_state_def] >>
  gvs[entry_fn_first_def, e2eDefsTheory.frame_fresh_def, e2eDefsTheory.evm_state_ok_def,
      initial_ctx_rel_def, entry_venom_state_fresh, entry_venom_state_frame_fields,
      vfmExecutionTheory.account_already_created_def, listTheory.NULL_EQ]
QED

(* ===== The entry function through the pre-walk ===== *)

(* o2_output_unit_shape_idle_fwd reads it: pruning keeps it by
   entry_fn_first_filter, the walk by entry_fn_first_names.  At the lowered
   unit it is source_entry_first.  The mapped stages keep the names; an inliner
   round keeps them by inline_at_site_fn_names and removes no entry function by
   select_inline_candidate_not_entry over the shape. *)
Theorem o2_pre_walk_entry_fn_first_idle_fwd:
  !deploy mods exps policy rp runtime_bc unit layouts addr art out pre supply.
    ^compiled /\
    run_pipeline_stages rp o2_pipeline_spec.ps_pre_walk_stages unit
      (init_ir_supply unit) = SOME (pre,supply) ==>
    entry_fn_first pre.cu_context
Proof
  rpt gen_tac >> strip_tac >>
  drule_then (assume_tac o CONJUNCT1) o2_unit_pipeline_success >>
  drule_then (assume_tac o CONJUNCT1) o2_driver_runs >>
  `entry_fn_first unit.cu_context` by
    (drule_all_then (assume_tac o CONJUNCT1)
       o2WalkFirstPathScratchTheory.lowered_source_unit_ok >>
     irule source_entry_first >> first_assum ACCEPT_TAC) >>
  qpat_assum `run_pipeline_stages _ o2_pipeline_spec.ps_pre_walk_stages _ _ = _`
    (assume_tac o SIMP_RULE (srw_ss()) [o2_pipeline_spec_def]) >>
  drule_all (BETA_RULE o2_pin_walk_invokes_disjoint) >> strip_tac >>
  drule_all (BETA_RULE o2_pin_walk_forwarded) >> strip_tac >>
  drule_all (BETA_RULE o2_pin_walk_ready) >> strip_tac >>
  `entry_fn_first ready.cu_context` by
    (qpat_assum `run_pipeline_stages _ [_;_;_] unit _ = SOME (ready,ready_supply)`
       (assume_tac o MATCH_MP run_pipeline_stages_entry) >>
     qpat_assum `run_pipeline_stages _ [_;_;_] unit _ = SOME (ready,ready_supply)` mp_tac >>
     disch_then (mp_tac o MATCH_MP
       (SIMP_RULE (srw_ss()) [] (Q.INST [`stages` |->
          `[PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
           PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                            CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
           PS_MapFunctions [CFP_Simple VP_DretDesugar]]`]
          run_pipeline_stages_structural))) >>
     strip_tac >> irule entry_fn_first_names >> qexists_tac `unit.cu_context` >> simp[]) >>
  fs[Excl "isPREFIX", Excl "isPREFIX_def", Excl "isPREFIX_THM"] >>
  `EVERY (\f. EVERY (\l. ~isPREFIX "inl" l)
       (fn_labels f ++ cfgTransform$fn_all_vars f))
    (functionInlinerContract$reachable_ctx ready.cu_context).ctx_functions` by
    (once_rewrite_tac[functionInlinerContractTheory.reachable_ctx_def] >>
     simp_tac bool_ss [listTheory.EVERY_MEM, listTheory.EVERY_APPEND] >>
     fs[functionInlinerContractTheory.reachable_ctx_def, listTheory.MEM_FILTER,
        listTheory.EVERY_MEM] >>
     metis_tac[]) >>
  `pre.cu_context = functionInlinerDefs$function_inliner_ctx 15 ready.cu_context` by
    (qpat_assum `run_pipeline_stages _ [_;_] ready _ = _`
       (strip_assume_tac o MATCH_MP run_pipeline_stages_cons_success) >>
     gvs[run_pipeline_stages_def, run_pipeline_stage_def]) >>
  asm_rewrite_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`C` |-> `ready.cu_context`,
    `threshold` |-> `15`, `R` |-> `\C j. entry_fn_first C`]
    function_inliner_ctx_invariant_o2)) >>
  impl_tac >-
    (asm_rewrite_tac[] >> conj_tac
     >- (rpt strip_tac >> drule_then assume_tac inline_at_site_fn_names >>
         irule entry_fn_first_names >> qexists_tac `A` >>
         simp[ctx_fn_names_def]) >>
     rpt strip_tac >>
     qpat_assum `entry_fn_first A` (strip_assume_tac o REWRITE_RULE [entry_fn_first_def]) >>
     once_rewrite_tac[remove_function_def] >>
     irule entry_fn_first_filter >> asm_rewrite_tac[] >>
     rpt strip_tac >> gvs[] >> metis_tac[fcg_analyze_entry_reachable]) >>
  simp[]
QED

(* ===== Twins at the O2 walk ===== *)

(* run_venom_pipeline_output_shape (o1PipelineCorrect).  Its last step is
   o1_ctx_shape_unit_shape_ok_at. *)
Theorem o2_output_unit_shape_idle_fwd:
  !deploy mods exps policy rp runtime_bc unit layouts addr art out.
    ^compiled ==>
    unit_shape_ok_at ShapeO2 out.po_unit
Proof
  cheat
QED

(* focus_opt_label_flow_own (gasFocusOptLabelFlow).  Its premise on the lowered
   unit is o2_walk_input_no_label_pointer's conclusion here. *)
Theorem o2_output_label_flow_idle_fwd:
  !deploy mods exps policy rp runtime_bc unit layouts addr art out.
    ^compiled ==>
    label_flow_own_ok_at ShapeO2 out.po_unit.cu_context
Proof
  cheat
QED

(* o1_pipeline_runtime_reference_reflects.  The walk's steps are
   fn_pass_step_no_runtime_begin over the shape. *)
Theorem o2_output_runtime_reference_reflects_idle_fwd:
  !mods exps policy rp unit layouts addr art out.
    resolve_o1_policy policy = SOME rp /\
    lower_vyper_runtime_unit_mods mods exps rp = SOME unit /\
    check_contract F layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\
    o2_unit_pipeline rp unit = SOME out /\
    (?fn inst. MEM fn out.po_unit.cu_context.ctx_functions /\
               MEM inst (fn_insts fn) /\
               MEM (Label "runtime_begin") inst.inst_operands) ==>
    ?fn inst. MEM fn unit.cu_context.ctx_functions /\
              MEM inst (fn_insts fn) /\
              MEM (Label "runtime_begin") inst.inst_operands
Proof
  rpt gen_tac >> strip_tac >>
  drule_then (assume_tac o CONJUNCT1) o2_unit_pipeline_success >>
  drule_then strip_assume_tac run_venom_pipeline_success_boundary >>
  drule_all_then (assume_tac o CONJUNCT1)
    runtimeUnitShapeModsTheory.lower_vyper_runtime_unit_source_unit_ok_mods >>
  drule_all_then assume_tac (SIMP_RULE bool_ss [COND_CLAUSES]
    (Q.INST [`deploy` |-> `F`] o2IdleFwdDriverTheory.o2_output_data_refs_ok)) >>
  drule_all_then assume_tac (SIMP_RULE bool_ss [COND_CLAUSES]
    (Q.SPEC `F` o2_output_unit_shape_idle_fwd)) >>
  drule_then assume_tac lower_vyper_runtime_unit_data_empty_mods >>
  `out.po_unit.cu_data_segment = []` by
    (drule o1SymStaticDataTheory.run_venom_pipeline_bytes_only >> simp[]) >>
  `!g. MEM g out.po_unit.cu_context.ctx_functions ==> fn_shape_ok_at ShapeO2 g` by
    fs[unit_shape_ok_at_def, listTheory.EVERY_MEM] >>
  `!g. MEM g out.po_unit.cu_context.ctx_functions ==>
      ~MEM "runtime_begin" (fn_labels g)` by
    (rpt strip_tac >>
     qpat_assum `!g. MEM g _ ==> fn_shape_ok_at ShapeO2 g`
       (drule_then assume_tac) >>
     fs[fn_shape_ok_at_def, fn_labels_def, listTheory.MEM_MAP,
          listTheory.EVERY_MEM, reserved_label_def] >> metis_tac[]) >>
  fs[unit_wf_def, venom_wf_def] >>
  qsuff_tac `F` >- simp[] >>
  Cases_on `is_terminator inst.inst_opcode`
  >- (drule_then strip_assume_tac venomFnInstsProofsTheory.fn_insts_mem_block >>
      `wf_function fn` by metis_tac[] >>
      `MEM "runtime_begin" (bb_succs bb)` by
        (irule simplifyCfgReferencesTheory.bb_terminator_label_successor >>
         fs[wf_function_def] >> qexists_tac `inst` >> simp[]) >>
      fs[wf_function_def, fn_succs_closed_def] >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = PHI`
  >- (`wf_ssa fn` by
        (fs[codegen_ready_def, codegen_ready_fn_def, listTheory.EVERY_MEM, wf_ssa_def] >>
         metis_tac[]) >>
      drule_all o1MakeSsaStructuralShapeTheory.wf_ssa_phi_label_ref >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (`?l args. inst.inst_operands = Label l :: args /\
               MEM l (ctx_fn_names out.po_unit.cu_context)` by
        metis_tac[wf_invoke_targets_def] >>
      `fn_shape_ok_at ShapeO2 fn` by metis_tac[] >>
      `EVERY (\op. ~is_label_operand op) args` by
        (qpat_assum `fn_shape_ok_at ShapeO2 fn`
           (mp_tac o SIMP_RULE bool_ss [listTheory.EVERY_MEM] o last o
            CONJUNCTS o REWRITE_RULE [fn_shape_ok_at_def]) >>
         disch_then (qspec_then `inst` mp_tac) >> asm_rewrite_tac[] >>
         disch_then (mp_tac o last o CONJUNCTS o
           REWRITE_RULE [inst_shape_ok_at_def]) >>
         simp[Once o2_label_positions_ok_def] >> simp[Once label_positions_ok_def]) >>
      `~MEM (Label "runtime_begin") args` by
        (qpat_assum `EVERY _ args`
           (qspec_then `Label "runtime_begin"` mp_tac o
            REWRITE_RULE [listTheory.EVERY_MEM]) >>
         simp[stackPlanTypesTheory.is_label_operand_def]) >>
      `l = "runtime_begin"` by fs[] >>
      qpat_assum `MEM l (ctx_fn_names _)`
        (qx_choose_then `callee` strip_assume_tac o
         SIMP_RULE bool_ss [ctx_fn_names_def, listTheory.MEM_MAP]) >>
      `fn_shape_ok_at ShapeO2 callee` by metis_tac[] >>
      `fn_entry_label callee = SOME "runtime_begin"` by fs[fn_shape_ok_at_def] >>
      `MEM "runtime_begin" (fn_labels callee)` by
        (Cases_on `callee.fn_blocks` >> fs[fn_entry_label_def, entry_block_def, fn_labels_def]) >>
      metis_tac[]) >>
  `o2DataLabelRefs$inst_value_operands inst = inst.inst_operands` by
    (qpat_assum `~is_terminator inst.inst_opcode` mp_tac >>
     qpat_assum `inst.inst_opcode <> INVOKE` mp_tac >>
     qpat_assum `inst.inst_opcode <> PHI` mp_tac >>
     once_rewrite_tac[o2DataLabelRefsTheory.inst_value_operands_def] >>
     Cases_on `inst.inst_opcode` >> simp_tac (srw_ss()) [is_terminator_def]) >>
  qpat_assum `o2DataLabelRefs$unit_data_refs_ok out.po_unit`
    (mp_tac o last o CONJUNCTS o REWRITE_RULE [o2DataLabelRefsTheory.unit_data_refs_ok_def]) >>
  disch_then (qspecl_then [`fn`, `inst`, `"runtime_begin"`] mp_tac) >>
  simp[]
QED

(* o1_pipeline_sym_unit_static_ok (e2eProducers), without the clause that the
   data section holds bytes only, which ShapeO2 does not ask.  A runtime unit
   names no "runtime_begin": lower_vyper_runtime_unit_label_checks_mods. *)
Theorem o2_output_sym_static_idle_fwd:
  !deploy mods exps policy rp runtime_bc unit layouts addr art out.
    ^compiled /\
    ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                MEM inst (fn_insts fn) /\
                MEM (Label "runtime_begin") inst.inst_operands) ==>
     EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment) ==>
    sym_unit_static_ok_at ShapeO2 out.po_unit
Proof
  rpt gen_tac >> strip_tac >>
  drule_then (assume_tac o cj 1) o2_unit_pipeline_success >>
  simp[sym_unit_static_ok_at_def] >> conj_tac
  >- (disch_tac >> Cases_on `deploy` >> fs[COND_CLAUSES]
      >- (`MEM <|ds_label := "runtime_begin"; ds_items := [DataBytes runtime_bc]|>
              unit.cu_data_segment` by
            (drule lower_vyper_deploy_unit_runtime_data_mods >> simp[]) >>
          drule_all_then assume_tac run_venom_pipeline_data_bytes_section >>
          simp[listTheory.EXISTS_MEM] >> first_assum (irule_at Any) >> simp[]) >>
      qspecl_then [`mods`, `exps`, `policy`, `rp`, `unit`, `layouts`, `addr`, `art`, `out`]
        mp_tac o2_output_runtime_reference_reflects_idle_fwd >> impl_tac
      >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
          qexistsl_tac [`fn`, `inst`] >> asm_rewrite_tac[]) >>
      disch_tac >>
      drule_then SUBST_ALL_TAC lower_vyper_runtime_unit_data_empty_mods >> fs[]) >>
  drule run_venom_pipeline_success_unit_wf >> simp[unit_wf_def, venom_wf_def]
QED
