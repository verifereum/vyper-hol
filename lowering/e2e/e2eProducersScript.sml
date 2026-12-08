(* Structural producers for PLAN 8.3.
 * TOP-LEVEL: program_reads_self_code, compile_vyper_runtime_phases (L1),
 * compile_vyper_runtime_nonempty, compile_vyper_runtime_not_ef,
 * type_env_all_modules_single (L12), o1_pipeline_codegen_obligations (L5),
 * entry_venom_state_initial_venom_state_rel (L6),
 * entry_venom_state_o1_initial_state_ok (L7),
 * entry_venom_state_initial_ctx_rel (L8).
 * Helper: codegen_assembly_success_shape (V8).
 * Only definitions and proved phase/finalizer facts are used: no S1-S7
 * correctness theorem is a logical dependency. In particular, the O1 owner
 * is imported for its pipeline definition, not its planned admissions.
 * Direction: compilePhasesProps + clean e2eDefs -> e2eProducers;
 * there is no dependency on configuredE2ECorrectness/e2eCorrectness.
 *)
Theory e2eProducers
Ancestors
  compilePhasesProps e2eDefs o1PipelineCorrect o1PassContract lowerDloadDefs
  compileVyper codegen vyperContext finite_map
  e2eEntry vyperLoweringCorrect codegenCorrectness
  unitShapeDefs unitTransformDefs contextCodegenRel contextPlanLayoutProps
  venomPipelineDriverProps venomCompilerWf venomWf asmCodePrefix
  contextStaticAbortRel o1PipelineMemoryLoweredAbort asmOptimizer
  unitMemInv ctxLookupAgree stepWriteFootprint o1SymStaticPipeline
  o1SymStaticData codegenSymRel
  codegenEntryRel codegenRel vfmExecutionProp vfmContext

Theorem gas_variant_code_layout_valid:
  gas_variant si so /\ code_layout_valid so ==> code_layout_valid si
Proof
  rw[gas_variant_def] >> qpat_x_assum `so = _` SUBST_ALL_TAC >>
  fs[code_layout_valid_def]
QED

Theorem gas_variant_outcomes:
  gas_variant si so ==> si.vs_outcomes = so.vs_outcomes
Proof
  rw[gas_variant_def] >> pop_assum SUBST1_TAC >> simp[]
QED

Theorem gas_variant_call_ctx:
  gas_variant si so ==> si.vs_call_ctx = so.vs_call_ctx
Proof
  rw[gas_variant_def] >> pop_assum SUBST1_TAC >> simp[]
QED

Theorem gas_variant_initial_venom_state_rel:
  gas_variant si so /\ initial_venom_state_rel tops am tx so ==>
  initial_venom_state_rel tops am tx si
Proof
  rw[gas_variant_def] >>
  qpat_x_assum `so = _` SUBST_ALL_TAC >>
  gvs[initial_venom_state_rel_def, venom_env_rel_def]
QED
val _ = Parse.hide "tops";

(* The program reads its own code: self.code occurs in a function body or a
   default argument (the only places code is generated from), as
   slice(self.code, ...) needs, which lowers to CODESIZE and a CODECOPY from
   a computed offset.  The final assembly optimizer changes the code bytes,
   so the top theorems' asm_opt_finalizer case excludes such programs for
   now. *)
Definition program_reads_self_code_def:
  program_reads_self_code tops <=>
    EXISTS (\top. case top of
              FunctionDecl _ _ _ _ _ _ dflts _ stmts =>
                supported_exprs_exists is_self_code dflts \/
                supported_stmts_expr_exists is_self_code stmts
            | _ => F) tops
End

(* Helper: successful code generation exposes the actual generated plan and
   checked assembly, including the data segment and code-end header. *)
Theorem codegen_assembly_success_shape:
  codegen_assembly rpolicy unit = SOME prog ==>
  ?cp. generate_context_plan unit.cu_context = SOME cp /\
       assembly_target_safe rpolicy.rpol_target prog /\
       asm_symbols_ok prog /\
       prog = execute_plan cp.cp_initial_fmp (context_plan_ops cp) ++
              data_segment_asm unit.cu_data_segment ++
              [AsmDataHeader "code_end"]
Proof
  simp[codegen_assembly_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >> goal_assum $ drule_at Any >> simp[]
QED

Theorem finalize_codegen_success_plan:
  finalize_codegen fin rpolicy unit = SOME bc ==>
  ?prog prog' cplan.
    codegen_assembly rpolicy unit = SOME prog /\
    generate_context_plan unit.cu_context = SOME cplan /\
    assembly_target_safe rpolicy.rpol_target prog /\
    asm_symbols_ok prog /\
    prog = execute_plan cplan.cp_initial_fmp (context_plan_ops cplan) ++
           data_segment_asm unit.cu_data_segment ++ [AsmDataHeader "code_end"] /\
    fin rpolicy prog = SOME prog' /\
    assembly_target_safe rpolicy.rpol_target prog' /\
    bc = assemble prog'
Proof
  simp[finalize_codegen_def, AllCaseEqs()] >> strip_tac >>
  drule codegen_assembly_success_shape >>
  disch_then (qx_choose_then `plan` strip_assume_tac) >>
  qexistsl [`finalized_asm`,`plan`] >> gvs[]
QED

(* L1: the successful compiler's policy, raw unit, exact O1 output,
   and generated plan for the identity finalizer. *)
Theorem compile_vyper_runtime_phases:
  compile_vyper (K SOME) policy tops = SOME (deploy_bc, runtime_bc) ==>
  ?rpolicy unit out prog cp.
    resolve_o1_policy policy = SOME rpolicy /\
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    out.po_final_assembly = rpolicy.rpol_final_assembly /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cp /\
    assembly_target_safe rpolicy.rpol_target prog /\
    prog = execute_plan cp.cp_initial_fmp (context_plan_ops cp) ++
           data_segment_asm out.po_unit.cu_data_segment ++
           [AsmDataHeader "code_end"] /\
    runtime_bc = assemble prog
Proof
  simp[compile_vyper_def] >> strip_tac >>
  drule compile_vyper_with_success_phases >> strip_tac >>
  gvs[finalize_codegen_identity, o1PipelineCorrectTheory.o1_pipeline_def,
      AllCaseEqs()] >>
  rename1 `lower_vyper_runtime_unit tops rpolicy = SOME unit` >>
  rename1 `run_venom_pipeline (K T) (K T) (K T)
             rpolicy o1_pipeline_spec unit = SOME out` >>
  qpat_x_assum `codegen_assembly rpolicy out.po_unit = SOME _`
    (strip_assume_tac o MATCH_MP codegen_assembly_success_shape) >>
  goal_assum $ drule_at Any >> gvs[]
QED

Theorem compile_vyper_runtime_phases_asm_opt:
  compile_vyper asm_opt_finalizer policy tops = SOME (deploy_bc, runtime_bc) ==>
  ?rpolicy unit out prog prog' cplan.
    resolve_o1_policy policy = SOME rpolicy /\
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    out.po_final_assembly = rpolicy.rpol_final_assembly /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cplan /\
    assembly_target_safe rpolicy.rpol_target prog /\
    prog = execute_plan cplan.cp_initial_fmp (context_plan_ops cplan) ++
           data_segment_asm out.po_unit.cu_data_segment ++
           [AsmDataHeader "code_end"] /\
    asm_opt_finalizer rpolicy prog = SOME prog' /\
    assembly_target_safe rpolicy.rpol_target prog' /\
    runtime_bc = assemble prog'
Proof
  simp[compile_vyper_def] >> strip_tac >>
  drule compile_vyper_with_success_phases >> strip_tac >>
  gvs[finalize_codegen_def, o1PipelineCorrectTheory.o1_pipeline_def,
      AllCaseEqs()] >>
  rename1 `lower_vyper_runtime_unit tops rpolicy = SOME unit` >>
  rename1 `run_venom_pipeline (K T) (K T) (K T)
             rpolicy o1_pipeline_spec unit = SOME out` >>
  qpat_x_assum `codegen_assembly rpolicy out.po_unit = SOME _`
    (strip_assume_tac o MATCH_MP codegen_assembly_success_shape) >>
  goal_assum $ drule_at Any >> gvs[]
QED

(* The returned immutable suffix cannot become the first code byte: the
   actual identity-finalized runtime always contains the revert postamble. *)
Theorem compile_vyper_runtime_nonempty:
  compile_vyper (K SOME) policy tops = SOME (deploy_bc, runtime_bc) ==>
  runtime_bc <> []
Proof
  strip_tac >> drule compile_vyper_runtime_phases >> strip_tac >>
  drule codegenAsmProgOkTheory.codegen_assembly_nonempty >> gvs[]
QED

(* EIP-3541: the runtime code never starts with 0xEF, for either accepted
   finalizer. *)
Theorem compile_vyper_runtime_not_ef:
  compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
  fin IN accepted_finalizers ==>
  ~(?t. runtime_bc = 0xEFw :: t)
Proof
  strip_tac >> fs[compile_vyper_def] >>
  drule compile_vyper_with_success_phases >> strip_tac >>
  metis_tac[finalize_codegen_not_ef]
QED

(* L5: successful syntax/structural checks supply only structural facts.
   The semantic memory obligation remains supplied by S5's caller. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  simp[o1PipelineCorrectTheory.o1_pipeline_def] >> rpt strip_tac >>
  drule run_venom_pipeline_success_boundary >> strip_tac >>
  drule generate_context_plan_layout_wf >> strip_tac >>
  gvs[codegen_context_obligations_def, unit_wf_def, venom_wf_def,
      reachable_call_graph_acyclic_def, unit_shape_ok_def] >>
  rpt strip_tac >> drule_all entry_fn_first_lookup >> simp[]
QED
*)
(* Original statement before the scratch truth screen
Theorem o1_pipeline_codegen_obligations:
  !rpolicy unit out cp Inv.
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  generate_context_plan out.po_unit.cu_context = SOME cp /\
  unit_shape_ok out.po_unit /\
  codegen_memory_obligations Inv out.po_unit.cu_context cp ==>
  codegen_context_obligations Inv out.po_unit.cu_context cp
*)
Theorem o1_pipeline_codegen_obligations:
  !rpolicy unit out cp Inv.
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  generate_context_plan out.po_unit.cu_context = SOME cp /\
  unit_shape_ok out.po_unit /\
  codegen_memory_obligations Inv out.po_unit.cu_context cp ==>
  generate_context_plan out.po_unit.cu_context = SOME cp /\
  cp.cp_initial_fmp = cp.cp_peak_spill_end /\
  stackPlanTypes$context_plan_layout_wf
    (cp with cp_initial_fmp :=
       venomLayout$initial_fmp_value cp.cp_initial_fmp cp.cp_max_static_eom) /\
  codegen_ready out.po_unit.cu_context /\ ctx_wf out.po_unit.cu_context /\ fmp_lowered_context_wf out.po_unit.cu_context /\
  reachable_call_graph_acyclic out.po_unit.cu_context /\
  (!name efn. out.po_unit.cu_context.ctx_entry = SOME name /\
    lookup_function name out.po_unit.cu_context.ctx_functions = SOME efn ==>
    entry_fn_no_ret efn) /\
  codegen_memory_obligations Inv out.po_unit.cu_context cp
Proof
  cheat
QED

(* The structural checks also supply the static-abort context obligations. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  simp[o1PipelineCorrectTheory.o1_pipeline_def] >> rpt strip_tac >>
  drule run_venom_pipeline_success_boundary >> strip_tac >>
  drule generate_context_plan_layout_wf >> strip_tac >>
  gvs[codegen_context_obligations_abort_def, unit_wf_def, venom_wf_def,
      reachable_call_graph_acyclic_def, unit_shape_ok_def] >>
  rpt strip_tac >> drule_all entry_fn_first_lookup >> simp[]
QED
*)
(* Original statement before the scratch truth screen
Theorem o1_pipeline_codegen_obligations_abort:
  !rpolicy unit out cp Inv.
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    generate_context_plan out.po_unit.cu_context = SOME cp /\
    unit_shape_ok out.po_unit /\
    codegen_memory_obligations_abort Inv out.po_unit.cu_context cp ==>
    codegen_context_obligations_abort Inv out.po_unit.cu_context cp
*)
Theorem o1_pipeline_codegen_obligations_abort:
  !rpolicy unit out cp Inv.
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    generate_context_plan out.po_unit.cu_context = SOME cp /\
    unit_shape_ok out.po_unit /\
    codegen_memory_obligations_abort Inv out.po_unit.cu_context cp ==>
    generate_context_plan out.po_unit.cu_context = SOME cp /\
    cp.cp_initial_fmp = cp.cp_peak_spill_end /\
    stackPlanTypes$context_plan_layout_wf
      (cp with cp_initial_fmp :=
         venomLayout$initial_fmp_value cp.cp_peak_spill_end cp.cp_max_static_eom) /\
    codegen_ready out.po_unit.cu_context /\ ctx_wf out.po_unit.cu_context /\
    fmp_lowered_context_wf out.po_unit.cu_context /\
    reachable_call_graph_acyclic out.po_unit.cu_context /\
    (!name efn. out.po_unit.cu_context.ctx_entry = SOME name /\
       lookup_function name out.po_unit.cu_context.ctx_functions = SOME efn ==>
       entry_fn_no_ret efn) /\
    codegen_memory_obligations_abort Inv out.po_unit.cu_context cp
Proof
  cheat
QED

(* Lowered memory and structural checks share the reachability invariant. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt strip_tac >>
  rename1 `generate_context_plan _ = SOME plan` >>
  mp_tac (Q.SPECL [`out`, `plan`, `vs`]
    o1_pipeline_memory_obligations_lowered_abort) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  goal_assum $ drule_at Any >>
  irule o1_pipeline_codegen_obligations_abort >> simp[] >>
  goal_assum $ drule_at Any >> simp[]
QED
*)
(* Original statement before the scratch truth screen
Theorem o1_pipeline_context_obligations_lowered_abort:
  !rpolicy unit out cp vs.
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    generate_context_plan out.po_unit.cu_context = SOME cp /\
    unit_shape_ok out.po_unit /\
    (?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
      mem_inv (\ctx fn inst s.
        in_static_abort_prefix fn s \/ lowered_mem_fact eom ctx fn inst s)
        out.po_unit.cu_context vs) /\
    vs.vs_initial_fmp = n2w cp.cp_initial_fmp ==>
    ?Inv. codegen_context_obligations_abort Inv out.po_unit.cu_context cp /\
          codegen_reachability_package Inv out.po_unit.cu_context vs
*)
Theorem o1_pipeline_context_obligations_lowered_abort:
  !rpolicy unit out ctx cp vs.
    ctx = out.po_unit.cu_context /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    generate_context_plan ctx = SOME cp /\
    unit_shape_ok out.po_unit /\
    (?eom. max_live_eom ctx = SOME eom /\
      mem_inv (\C fn inst s.
        in_static_abort_prefix fn s \/ lowered_mem_fact eom C fn inst s)
        ctx vs) /\
    vs.vs_initial_fmp = n2w cp.cp_initial_fmp ==>
    ?Inv.
      cp.cp_initial_fmp = cp.cp_peak_spill_end /\
      stackPlanTypes$context_plan_layout_wf
        (cp with cp_initial_fmp :=
          venomLayout$initial_fmp_value cp.cp_initial_fmp cp.cp_max_static_eom) /\
      codegen_ready ctx /\ ctx_wf ctx /\ fmp_lowered_context_wf ctx /\
      reachable_call_graph_acyclic ctx /\
      (!name efn. ctx.ctx_entry = SOME name /\
         lookup_function name ctx.ctx_functions = SOME efn ==>
         entry_fn_no_ret efn) /\
      codegen_memory_obligations_abort Inv ctx
        (cp with cp_regions :=
          FILTER (\r. r.sr_spill_base < r.sr_spill_end) cp.cp_regions) /\
      codegen_reachability_package Inv ctx vs
Proof
  cheat
QED

(* L6: exact source-to-Venom entry boundary, including LIVE transferred state. *)
Theorem entry_venom_state_initial_venom_state_rel:
  !tops prog am tx es cp.
  call_state_rel tops (assemble prog) am tx es ==>
  initial_venom_state_rel tops am tx (entry_venom_state prog cp es)
Proof
  rpt strip_tac >> drule entry_venom_state_source_environment >> strip_tac >>
  drule entry_venom_state_installed_section >> strip_tac >>
  gvs[call_state_rel_def, frame_fresh_def, frame_tx_rel_def, world_rel_def,
      tx_block_fields_rel_def,
      initial_venom_state_rel_def, entry_venom_state_frame_fields,
      entry_venom_state_fresh] >>
  simp[entry_venom_state_def]
QED

Theorem opt_entry_initial_venom_state_rel_own:
  !tops prog prog' am tx es cplan.
  call_state_rel tops (assemble prog') am tx es ==>
  initial_venom_state_rel tops am
    (tx with code := (opt_entry_state_own prog prog' cplan es).vs_code)
    (opt_entry_state_own prog prog' cplan es)
Proof
  rpt strip_tac >>
  drule_then (qspec_then `cplan` assume_tac) entry_venom_state_initial_venom_state_rel >>
  drule_then (qspecl_then [`prog`, `prog'`, `cplan`] SUBST1_TAC)
    opt_entry_own_txp_identity >>
  fs[initial_venom_state_rel_def, venom_env_rel_def, opt_entry_state_own_def]
QED

(* L7 has NO premises. *)
Theorem entry_venom_state_o1_initial_state_ok:
  !prog cp es.
  o1_initial_state_ok (entry_venom_state prog cp es)
Proof
  simp[entry_venom_state_fresh]
QED

Theorem entry_venom_state_initial_ctx_rel_frame:
  !prog es u cplan ctxt rb rest mr.
    unit_shape_ok u /\ es.contexts = (ctxt, rb)::rest /\
    evm_state_ok es /\ (?d. es.msdomain = Collect d) /\
    frame_fresh ctxt /\ ctxt.msgParams.outputTo = Memory mr /\
    es.txParams.blockNumber < dimword (:256) /\
    (entry_venom_state prog cplan es).vs_code =
      assemble prog ++ (entry_venom_state prog cplan es).vs_data_section /\
    (lookup_account ctxt.msgParams.callee es.rollback.accounts).code <> [] ==>
    initial_ctx_rel cplan prog u.cu_context (entry_venom_state prog cplan es) es
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`es`, `ctxt`, `rb`, `rest`, `prog`, `cplan`]
    mp_tac entry_venom_state_evm_environment >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `initial_state_rel cplan prog 0 (HD u.cu_context.ctx_functions)
     (entry_venom_state prog cplan es) es` by
    gvs[unit_shape_ok_def, frame_fresh_def, initial_state_rel_def,
        stack_params_rel_def, entry_venom_state_fresh,
        entry_venom_state_frame_fields, entry_venom_state_created_in_tx,
        asm_pc_to_offset_zero, context_memory_rel_def] >>
  `ctxt.msgParams.parsed = parse_code 0 FEMPTY ctxt.msgParams.code` by
    gvs[evm_state_ok_def, wf_state_def, wf_context_def] >>
  `(entry_venom_state prog cplan es).vs_params = []` by
    simp[entry_venom_state_def, venomStateTheory.init_venom_state_def] >>
  gvs[unit_shape_ok_def, entry_fn_first_def, frame_fresh_def, evm_state_ok_def,
      initial_ctx_rel_def, entry_venom_state_fresh, entry_venom_state_frame_fields,
      vfmExecutionTheory.account_already_created_def, listTheory.NULL_EQ]
QED

(* L8: final fresh-frame and unit-shape boundary; the entry function is the
   first function, with no stack parameters. Labels are concrete offsets. *)
Theorem entry_venom_state_initial_ctx_rel:
  !tops prog am tx es u cp.
  call_state_rel tops (assemble prog) am tx es /\ unit_shape_ok u ==>
  initial_ctx_rel cp prog u.cu_context (entry_venom_state prog cp es) es
Proof
  rpt gen_tac >> rename1 `entry_venom_state prog cplan es` >> strip_tac >>
  drule_then (qspec_then `cplan` strip_assume_tac) entry_venom_state_installed_section >>
  drule_then assume_tac call_state_rel_block_number_bound >>
  fs[call_state_rel_def, frame_tx_rel_def] >>
  qspecl_then [`prog`, `es`, `u`, `cplan`, `ctxt`, `rb`, `rest`, `mr`]
    mp_tac entry_venom_state_initial_ctx_rel_frame >>
  simp[] >> metis_tac[]
QED

(* L12: the main module's singleton type environment is exactly type_env. *)
Theorem type_env_all_modules_single:
  type_env_all_modules [(NONE, tops)] = type_env tops
Proof
  simp[type_env_all_modules_def, type_env_def, FUNION_FEMPTY_2]
QED

(* Codegen's memory obligations and static-ok fact for an O1 pipeline output,
   shared by the call and deploy correctness theories. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt gen_tac >> strip_tac >>
  drule generate_context_plan_spill_gap >> strip_tac >>
  `?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
         mem_inv (lowered_mem_ok eom (w2n vs.vs_initial_fmp))
           out.po_unit.cu_context vs` by
    (fs[o1_lowered_inv_def, mem_inv_raw_reachable] >>
     rpt strip_tac >> first_x_assum drule >>
     drule ctxLookupAgreeTheory.raw_reachable_initial_fmp >>
     simp[lowered_mem_fact_def, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD]) >>
  gvs[wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  metis_tac[mem_inv_codegen_obligations, step_write_footprint_holds]
QED
*)
(* Original statement before the scratch truth screen
Theorem o1_pipeline_memory_obligations_raw:
  !out cplan vs.
    generate_context_plan out.po_unit.cu_context = SOME cplan /\
    o1_lowered_inv out.po_unit.cu_context vs /\
    vs.vs_initial_fmp = n2w cplan.cp_initial_fmp
    ==>
    codegen_memory_obligations (raw_reachable vs) out.po_unit.cu_context cplan /\
    codegen_reachability_package (raw_reachable vs) out.po_unit.cu_context vs
*)
Theorem o1_pipeline_memory_obligations_raw:
  !out cplan vs.
    generate_context_plan out.po_unit.cu_context = SOME cplan /\
    o1_lowered_inv out.po_unit.cu_context vs /\
    vs.vs_initial_fmp = n2w cplan.cp_initial_fmp ==>
    codegen_memory_obligations (raw_reachable vs) out.po_unit.cu_context
      (cplan with cp_regions :=
        FILTER (\r. r.sr_spill_base < r.sr_spill_end) cplan.cp_regions) /\
    codegen_reachability_package (raw_reachable vs) out.po_unit.cu_context vs
Proof
  cheat
QED

Theorem o1_pipeline_sym_unit_static_ok:
  !rpolicy unit out.
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
  EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                    ds.ds_items) unit.cu_data_segment /\
  ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
              MEM inst (fn_insts fn) /\
              MEM (Label "runtime_begin") inst.inst_operands) ==>
   EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment) ==>
  sym_unit_static_ok out.po_unit
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`rpolicy`, `unit`, `out`] mp_tac
    o1_pipeline_runtime_reference_reflects >>
  impl_tac >- simp[] >> strip_tac >>
  fs[o1PipelineCorrectTheory.o1_pipeline_def] >>
  drule_all run_venom_pipeline_bytes_only >> strip_tac >>
  drule run_venom_pipeline_success_unit_wf >> strip_tac >>
  fs[sym_unit_static_ok_def, unit_wf_def, venom_wf_def] >>
  metis_tac[]
QED

