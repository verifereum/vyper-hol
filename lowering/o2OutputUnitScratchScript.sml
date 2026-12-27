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
  cheat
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
  !deploy mods exps policy rp runtime_bc unit layouts addr art out.
    ^compiled /\
    (?fn inst. MEM fn out.po_unit.cu_context.ctx_functions /\
               MEM inst (fn_insts fn) /\
               MEM (Label "runtime_begin") inst.inst_operands) ==>
    ?fn inst. MEM fn unit.cu_context.ctx_functions /\
              MEM inst (fn_insts fn) /\
              MEM (Label "runtime_begin") inst.inst_operands
Proof
  cheat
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
      qspecl_then [`F`, `mods`, `exps`, `policy`, `rp`, `runtime_bc`, `unit`,
        `layouts`, `addr`, `art`, `out`] mp_tac o2_output_runtime_reference_reflects_idle_fwd >>
      PURE_REWRITE_TAC [COND_CLAUSES] >> impl_tac
      >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
          qexistsl_tac [`fn`, `inst`] >> asm_rewrite_tac[]) >>
      disch_tac >>
      drule_then SUBST_ALL_TAC lower_vyper_runtime_unit_data_empty_mods >> fs[]) >>
  drule run_venom_pipeline_success_unit_wf >> simp[unit_wf_def, venom_wf_def]
QED
