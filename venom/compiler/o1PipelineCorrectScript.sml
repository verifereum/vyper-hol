(*
 * The three planned O1 producers, PLAN §5.8 S4-S6.
 * S4 (o1StaticPipelineCorrect) and S6 follow from the per-pass contracts
 * (o1ContractTheorems) by the pipeline composition. Each contract theorem
 * comes from its pass theory. S5 follows from the
 * output's memory invariant and the generated plan's spill layout.
 * No compiler hook or final-unit check is changed to obtain output shape.
 * The ordinary and static-prefix S4 cases give forward simulation. The
 * ordinary case supplies the lowered output invariant at its chosen input
 * oracle; S5 consumes that invariant for codegen. The static-prefix case
 * supplies memory facts outside the prefix, and the halting-create case
 * supplies a joint trace to the exemption. The latter two cases give source
 * exceptional halt on termination.
 * o1StaticPipelineCorrect.run_venom_pipeline_run_bounded (S6b) gives
 * a resource bound on the ordinary output run or a joint trace to a
 * halting-create exemption, with source exceptional halt and target
 * termination in that case. Codegen's gas proof handles both paths.
 *)
Theory o1PipelineCorrect
Ancestors
  unitTransformDefs unitShapeDefs unitMemInv venomPipelineDriver
  venomPassSchedule o1PassContract o1PipelineCompose ctxLookupAgree
  ptrDiscipline contextPlanLayoutProps stepWriteFootprint
  contextCodegenRel stackPlanGen venomCompilerTypes venomState words
  venomRunBounded rawReachableFmp ctxLookupAgreeHelpers list

(* This is the compiler's existing O1 hook, with all three checks K T.
 * Naming it does not change compile_vyper or its literal pipeline hooks. *)
Definition o1_pipeline_def:
  o1_pipeline rpolicy unit =
    run_venom_pipeline (K T) (K T) (K T) rpolicy o1_pipeline_spec unit
End

(* ===== S4: supporting facts ===== *)

(* No DALLOCA, stated per instruction. *)
Theorem every_no_dalloca:
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
    ctx.ctx_functions ==> ~ctx_has_dalloca ctx
Proof
  simp[ctx_has_dalloca_def, listTheory.EVERY_MEM, listTheory.EXISTS_MEM] >>
  metis_tac[]
QED

(* At the real state's own pointer the raw variant is a GAS variant. *)
Theorem raw_variant_gas_variant:
  s'.vs_fmp = s'.vs_initial_fmp ==>
  (raw_variant s'.vs_initial_fmp s s' <=> gas_variant s s')
Proof
  rw[raw_variant_def, gas_variant_def,
     venomStateTheory.venom_state_component_equality] >>
  EQ_TAC >> rw[]
QED

Theorem o1_lowered_inv_fixed_pointer[local]:
  o1_lowered_inv C vs ==>
  ?eom. max_live_eom C = SOME eom /\
        mem_inv (lowered_mem_ok eom (w2n vs.vs_initial_fmp)) C vs
Proof
  strip_tac >> fs[o1_lowered_inv_def] >>
  fs[mem_inv_raw_reachable] >>
  rpt strip_tac >> first_x_assum drule >>
  drule raw_reachable_initial_fmp >> simp[lowered_mem_fact_def]
QED

(* ===== S5: output codegen memory obligations ===== *)

(* S5 -- Milestone 5. The output row supplied by S4, the plan's spill
 * regions inside [max_live_eom, cp_initial_fmp), and the step write
 * footprint give codegen its memory obligations with raw_reachable vs
 * as the invariant. This consumes S4's output row without choosing
 * another input oracle. *)
Theorem o1_pipeline_memory_obligations:
  !out cp vs.
    generate_context_plan out.po_unit.cu_context = SOME cp /\
    o1_lowered_inv out.po_unit.cu_context vs /\
    vs.vs_initial_fmp = n2w cp.cp_initial_fmp
    ==>
    ?Inv. codegen_memory_obligations Inv out.po_unit.cu_context cp /\
          codegen_reachability_package Inv out.po_unit.cu_context vs
Proof
  rpt strip_tac >>
  drule generate_context_plan_spill_gap >> strip_tac >>
  drule o1_lowered_inv_fixed_pointer >> strip_tac >>
  gvs[w2n_n2w, arithmeticTheory.LESS_MOD] >>
  qexists_tac `raw_reachable vs` >>
  metis_tac[mem_inv_codegen_obligations, step_write_footprint_holds]
QED

Theorem generated_plan_rounded_seed[local]:
  !C cplan. generate_context_plan C = SOME cplan ==>
  max_live_eom C = SOME cplan.cp_max_static_eom /\
  cplan.cp_initial_fmp < dimword (:256) /\
  cplan.cp_initial_fmp <= initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom /\
  cplan.cp_max_static_eom <= initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom /\
  initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom < 2 ** 254
Proof
  rpt gen_tac >> strip_tac >>
  `max_live_eom C = SOME cplan.cp_max_static_eom /\
   initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom < 2 ** 254` by
    (qpat_x_assum `generate_context_plan C = SOME cplan` mp_tac >>
     simp[generate_context_plan_def, generate_context_plan_with_def, AllCaseEqs()] >>
     strip_tac >> gvs[finish_context_plan_def]) >>
  `cplan.cp_initial_fmp <= initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom /\
   cplan.cp_max_static_eom <= initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom` by
    (simp[venomLayoutTheory.initial_fmp_value_def] >>
     mp_tac (Q.INST [`n` |-> `MAX cplan.cp_max_static_eom cplan.cp_initial_fmp`]
       venomLayoutTheory.ceil32_ge) >>
     simp[arithmeticTheory.MAX_DEF] >> decide_tac) >>
  fs[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac
QED

Theorem generate_context_plan_eom_room:
  !C cp vs eom.
    generate_context_plan C = SOME cp /\
    vs.vs_initial_fmp = n2w cp.cp_initial_fmp /\
    max_live_eom C = SOME eom ==>
    eom <= w2n (n2w (initial_fmp_value (w2n vs.vs_initial_fmp) eom) : 256 word)
Proof
  rpt strip_tac >> rename1 `generate_context_plan C = SOME cplan` >>
  drule_then strip_assume_tac generated_plan_rounded_seed >>
  `eom = cplan.cp_max_static_eom` by fs[] >>
  `initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom < dimword (:256)` by
    fs[dimword_def, venomLayoutTheory.dimindex_256] >>
  fs[w2n_n2w, arithmeticTheory.LESS_MOD]
QED

(* ===== S6: output shape without new compiler checks ===== *)

(* S6 -- Milestone 3, from the per-pass contracts.
 * Premises added from the original admission: unit_entry_no_params,
 * unit_defs_reach_uses and unit_fmp_unsealed, as S4: the walk's runs
 * read their function rows (o1_fn_row), which start from these. *)
Theorem run_venom_pipeline_output_shape:
  !rpolicy unit out.
    o1_pipeline rpolicy unit = SOME out /\ o1_source_unit_ok unit /\
    unit_entry_no_params unit /\ unit_defs_reach_uses unit /\
    unit_fmp_unsealed unit
    ==> unit_shape_ok out.po_unit
Proof
  rpt strip_tac >> fs[o1_pipeline_def] >>
  drule o1ComposeSupportTheory.o1_driver_runs >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by metis_tac[o1_source_unit_ok_ctx_shape] >>
  `ir_supply_inst_ok (init_ir_supply unit)` by
    simp[irSupplyTheory.init_ir_supply_inst_ok] >>
  drule_all o1_pre_walk_rows >> strip_tac >>
  drule_all o1_pre_walk_sim >> strip_tac >>
  `ALL_DISTINCT (unit_label_namespace pre)` by
    fs[venomCompilerWfTheory.unit_labels_wf_def] >>
  mp_tac (Q.INST [`fcg` |-> `fcg_analyze pre.cu_context`,
                    `unit` |-> `pre`] o1_ctx_shape_prune) >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`fcg` |-> `fcg_analyze pre.cu_context`,
                    `unit` |-> `pre`] o1_walk_callee_first) >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  fs[venomPipelineRunnerTheory.run_callee_first_def] >>
  drule_at (Pos (el 3))
    (Q.INST [`R` |-> `o1_fn_row`] o1ComposeSupportTheory.o1_schedule_stages) >>
  impl_tac >-
    fs[o1LabelFlowStaticContractsTheory.o1_fn_passes_steps,
       o1FnScheduleDecompHelpersTheory.o1_step_contracts_from_rows, o1_prune_every] >>
  strip_tac >>
  `entry_fn_first pre.cu_context` by
    metis_tac[o1ComposeSupportTheory.source_entry_first,
              o1ComposeSupportTheory.entry_fn_first_names] >>
  `entry_fn_first
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context` by
    (simp[fcgDefsTheory.prune_unit_fcg_unreachable_def] >>
     irule o1ComposeSupportTheory.entry_fn_first_filter >> simp[] >>
     metis_tac[fcg_analyze_entry_reachable, o1ComposeSupportTheory.o1_ctx_shape_wf]) >>
  irule o1_ctx_shape_unit_shape_ok >>
  qpat_x_assum `!k. k <= _ ==> o1_ctx_shape _ /\ _`
    (qspec_then `LENGTH o1_fn_passes` mp_tac) >>
  simp[] >> strip_tac >>
  metis_tac[o1ComposeSupportTheory.entry_fn_first_names]
QED
