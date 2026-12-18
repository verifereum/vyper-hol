(*
 * The three planned O1 producers, PLAN §5.8 S4-S6.
 * S4 and S6 follow from the per-pass contracts (o1ContractTheorems) by the
 * composition in o1PipelineCompose. Each contract theorem comes from its
 * pass theory. S5 follows from the
 * output's memory invariant and the generated plan's spill layout.
 * No compiler hook or final-unit check is changed to obtain output shape.
 * S4 supplies the lowered output invariant at its chosen input oracle;
 * S5 consumes that same output invariant for codegen.
 * run_venom_pipeline_run_bounded (S6b) is the output's resource bound,
 * which codegen's gas proof consumes.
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

(* ===== S4: semantic forward simulation ===== *)

(* No DALLOCA, stated per instruction. *)
Theorem every_no_dalloca:
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
    ctx.ctx_functions ==> ~ctx_has_dalloca ctx
Proof
  simp[ctx_has_dalloca_def, listTheory.EVERY_MEM, listTheory.EXISTS_MEM] >>
  metis_tac[]
QED

(* S4 -- Milestone 3, from the per-pass contracts.
 * Premises added to the original admission: the source's entry function
 * has no PARAM (unit_entry_no_params); every variable a use reads is
 * written on every path to it (unit_defs_reach_uses), which SimplifyCFG's
 * pre-walk needs; no function has its FMP convention set yet
 * (unit_fmp_unsealed); the initial state's dynamic-memory pointer is its
 * initial free-memory pointer (o1_run_state_ok), as the entry state has
 * it; and the
 * context's global reservations are well-formed, which the stage
 * invariants from ConcretizeMemLoc on need for max_live_eom; and every
 * DLOAD/DLOADBYTES offset stays below 2^256 once added to the code
 * prefix's length (mem_inv dload_offset_ok), so LowerDload's code_end
 * offset does not wrap; and the alloca frontier stays below 2^256 with
 * 32 bytes to spare per DLOAD (mem_inv dload_headroom_ok), so LowerDload's
 * new scratch sites do not wrap either.
 * The runs match up to any well-formed set D of dead bytes (dead_wf):
 * ConcretizeMemLoc moves buffers, so bytes nothing reads may differ.
 * The source's static invariant rows remain premises: no function has
 * an eom, and the fixed region is reserved. Raw memory safety, pointer
 * discipline, taint bounds and DLOAD bounds guard the reconstructed
 * input oracle together; raw_unit_memory_ok includes DALLOCA's no-wrap
 * bound and the dynamic region's floor. The source has no DALLOCA
 * (~ctx_has_dalloca) here and in the theorems below.
 * The input state runs at a free-memory pointer fmp of the caller's
 * choice (raw_variant: its FMP fields are fmp, the rest as vs_out's up to
 * the GAS oracle), which FmpLowering relocates to the output state's
 * initial pointer; that pointer lies at or above the output's live static
 * layout end, and fmp at or above it. *)
Theorem run_venom_pipeline_fuel:
  !D lo rpolicy unit out vs_out fmp.
    o1_pipeline rpolicy unit = SOME out /\
    o1_source_unit_ok unit /\
    unit_entry_no_params unit /\
    unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\ o1_run_state_ok vs_out /\
    reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
    EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
    fixed_region_reserved lo unit.cu_context /\ dead_wf D /\
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out
    ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      (raw_unit_memory_ok unit.cu_context vs_in /\
       ptr_discipline lo unit.cu_context vs_in /\
       taint_within D unit.cu_context vs_in /\
       mem_inv dload_offset_ok unit.cu_context vs_in /\
       mem_inv dload_headroom_ok unit.cu_context vs_in ==>
       ctx_sim_fuel (cfg_norm_fuel out.po_unit.cu_context) D
         unit.cu_context out.po_unit.cu_context vs_in vs_out /\
       o1_lowered_inv out.po_unit.cu_context vs_out)
Proof
  rpt strip_tac >>
  `fmp_free_ctx unit.cu_context` by (irule source_fmp_free >> fs[]) >>
  `!vi. vi.vs_fmp = vi.vs_initial_fmp /\
        raw_unit_memory_ok unit.cu_context vi /\
        ptr_discipline lo unit.cu_context vi /\
        taint_within D unit.cu_context vi /\
        mem_inv dload_offset_ok unit.cu_context vi /\
        mem_inv dload_headroom_ok unit.cu_context vi ==>
        o1_pre_walk_inv D unit.cu_context vi` by
    (rpt strip_tac >>
     `mem_inv raw_mem_ok unit.cu_context vi` by
       (qpat_x_assum `raw_unit_memory_ok _ _` mp_tac >>
        simp[raw_unit_memory_ok_def, mem_inv_def, raw_mem_ok_def]) >>
     `o1_src_inv D unit.cu_context vi` by
       (fs[o1_src_inv_def] >> metis_tac[]) >>
     irule o1_source_pre_walk_inv >> simp[]) >>
  fs[o1_pipeline_def] >>
  drule_all o1_pipeline_stage_facts >> strip_tac >>
  first_x_assum (qspecl_then [`D`, `fmp`, `vs_out`] mp_tac) >>
  simp[fmp_variant_room_def] >> strip_tac >>
  qexists_tac `vs_in` >> simp[] >> strip_tac >>
  `vs_in.vs_fmp = vs_in.vs_initial_fmp` by
    gvs[raw_variant_def, gas_variant_def,
       venomStateTheory.venom_state_component_equality] >>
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

Theorem run_venom_pipeline_correct:
  !D lo rpolicy unit out vs_out fmp.
    o1_pipeline rpolicy unit = SOME out /\
    o1_source_unit_ok unit /\
    unit_entry_no_params unit /\
    unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\ o1_run_state_ok vs_out /\
    reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
    EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
    fixed_region_reserved lo unit.cu_context /\ dead_wf D /\
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out
    ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      (raw_unit_memory_ok unit.cu_context vs_in /\
       ptr_discipline lo unit.cu_context vs_in /\
       taint_within D unit.cu_context vs_in /\
       mem_inv dload_offset_ok unit.cu_context vs_in /\
       mem_inv dload_headroom_ok unit.cu_context vs_in ==>
       ctx_sim D unit.cu_context out.po_unit.cu_context vs_in vs_out /\
       o1_lowered_inv out.po_unit.cu_context vs_out)
Proof
  rpt strip_tac >>
  drule_all run_venom_pipeline_fuel >> strip_tac >>
  qexists_tac `vs_in` >> metis_tac[ctx_sim_fuel_imp_ctx_sim]
QED

(* S4 with the dead bytes chosen after the run, keeping a source revert's
 * payload. *)
Theorem run_venom_pipeline_correct_all_dead_revert_payload:
  !lo rpolicy unit out vs_out fmp.
    o1_pipeline rpolicy unit = SOME out /\
    o1_source_unit_ok unit /\
    unit_entry_no_params unit /\
    unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\ o1_run_state_ok vs_out /\
    reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
    EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
    fixed_region_reserved lo unit.cu_context /\
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out
    ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      !D. dead_wf D ==> (raw_unit_memory_ok unit.cu_context vs_in /\
       ptr_discipline lo unit.cu_context vs_in /\
       taint_within D unit.cu_context vs_in /\
       mem_inv dload_offset_ok unit.cu_context vs_in /\
       mem_inv dload_headroom_ok unit.cu_context vs_in ==>
       ctx_sim D unit.cu_context out.po_unit.cu_context vs_in vs_out /\
       o1_lowered_inv out.po_unit.cu_context vs_out /\
       !fuel fuel' post tpost.
         run_context fuel unit.cu_context vs_in = Abort Revert_abort post /\
         run_context fuel' out.po_unit.cu_context vs_out = Abort Revert_abort tpost ==>
         tpost.vs_returndata = post.vs_returndata)
Proof
  rpt strip_tac >>
  `fmp_free_ctx unit.cu_context` by (irule source_fmp_free >> fs[]) >>
  `!D vi. vi.vs_fmp = vi.vs_initial_fmp /\
        raw_unit_memory_ok unit.cu_context vi /\
        ptr_discipline lo unit.cu_context vi /\
        taint_within D unit.cu_context vi /\
        mem_inv dload_offset_ok unit.cu_context vi /\
        mem_inv dload_headroom_ok unit.cu_context vi ==>
        o1_pre_walk_inv D unit.cu_context vi` by
    (rpt strip_tac >>
     `mem_inv raw_mem_ok unit.cu_context vi` by
       (qpat_x_assum `raw_unit_memory_ok _ _` mp_tac >>
        simp[raw_unit_memory_ok_def, mem_inv_def, raw_mem_ok_def]) >>
     `o1_src_inv D unit.cu_context vi` by
       (fs[o1_src_inv_def] >> metis_tac[]) >>
     irule o1_source_pre_walk_inv >> simp[]) >>
  fs[o1_pipeline_def] >>
  drule_all o1_pipeline_stage_facts_all_dead >> strip_tac >>
  first_x_assum (qspecl_then [`fmp`, `vs_out`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `vi` strip_assume_tac) >>
  qexists_tac `vi` >> simp[] >> rpt gen_tac >> strip_tac >> strip_tac >>
  `vi.vs_fmp = vi.vs_initial_fmp` by
    gvs[raw_variant_def, gas_variant_def, venom_state_component_equality] >>
  `o1_pre_walk_inv D unit.cu_context vi` by metis_tac[] >>
  qpat_x_assum `!D. dead_wf D ==> _` (qspec_then `D` mp_tac) >>
  simp[fmp_variant_room_def] >> strip_tac >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `!fuel post. run_context fuel _ vi = _ ==> _` drule >>
  disch_then strip_assume_tac >>
  metis_tac[o1PassLiftTheory.run_context_revert_unique]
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

(* The output's memory invariant: every access is static (below some
 * layout end) or dynamic (at or above the initial frame pointer). *)
Theorem run_venom_pipeline_mem_inv:
  !lo rpolicy unit out vs_out.
    o1_pipeline rpolicy unit = SOME out /\
    o1_source_unit_ok unit /\ ~ctx_has_dalloca unit.cu_context /\
    unit_entry_no_params unit /\
    unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\ o1_run_state_ok vs_out /\
    reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
    EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
    fixed_region_reserved lo unit.cu_context /\
    fmp_variant_room (SOME vs_out.vs_initial_fmp) out.po_unit.cu_context vs_out
    ==>
    ?vs_in. gas_variant vs_in vs_out /\
      (raw_unit_memory_ok unit.cu_context vs_in /\
       ptr_discipline lo unit.cu_context vs_in /\
       mem_inv dload_offset_ok unit.cu_context vs_in /\
       mem_inv dload_headroom_ok unit.cu_context vs_in ==>
       ?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
             mem_inv (lowered_mem_ok eom (w2n vs_out.vs_initial_fmp))
               out.po_unit.cu_context vs_out)
Proof
  rpt strip_tac >>
  qabbrev_tac `D = <| d_stor := K (K UNIV); d_trans := K (K UNIV);
                      d_imm := K UNIV; d_ret := K UNIV |>` >>
  `dead_wf D` by simp[Abbr `D`, dead_wf_def] >>
  mp_tac (Q.SPECL [`D`, `lo`, `rpolicy`, `unit`, `out`, `vs_out`,
                   `vs_out.vs_initial_fmp`] run_venom_pipeline_correct) >>
  impl_tac >- fs[] >>
  strip_tac >>
  `gas_variant vs_in vs_out`
    by metis_tac[raw_variant_gas_variant, o1_run_state_ok_def] >>
  qexists_tac `vs_in` >> simp[] >> strip_tac >>
  `taint_within D unit.cu_context vs_in` by
    simp[Abbr `D`, taint_within_def] >>
  irule o1_lowered_inv_fixed_pointer >> metis_tac[]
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

(* ===== S6b: resource bound of the output (sufficient gas) ===== *)

(* The source pointer may differ from the generated frame's pointer.  The
   witnesses stay uniform in both states and that source pointer. *)
Theorem run_venom_pipeline_run_bounded_raw:
  !lo rpolicy unit out cp fuel.
    o1_pipeline rpolicy unit = SOME out /\
    generate_context_plan out.po_unit.cu_context = SOME cp
    ==>
    ?fuel' M. !D vs fmp.
      o1_source_unit_ok unit /\
      unit_entry_no_params unit /\
      unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
      o1_run_state_ok vs /\
      reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
      EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
      fixed_region_reserved lo unit.cu_context /\ dead_wf D /\
      vs.vs_initial_fmp = n2w cp.cp_initial_fmp /\
      fmp_variant_room (SOME fmp) out.po_unit.cu_context vs /\
      (!vs_in. raw_variant fmp vs_in vs ==>
         raw_unit_memory_ok unit.cu_context vs_in /\
         ptr_discipline lo unit.cu_context vs_in /\
         taint_within D unit.cu_context vs_in /\
         mem_inv dload_offset_ok unit.cu_context vs_in /\
         mem_inv dload_headroom_ok unit.cu_context vs_in /\
         terminates (run_context fuel unit.cu_context vs_in))
      ==>
      venom_run_bounded fuel' M out.po_unit.cu_context vs
Proof
  rpt gen_tac >> strip_tac >>
  qexistsl_tac [`cfg_norm_fuel out.po_unit.cu_context fuel`,
                `2 * dimword(:256)`] >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`D`, `lo`, `rpolicy`, `unit`, `out`, `vs`, `fmp`]
            run_venom_pipeline_fuel) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `!vs_in. raw_variant fmp vs_in vs ==> _`
    (qspec_then `vs_in` mp_tac) >>
  simp[] >> strip_tac >>
  `ctx_sim_fuel (cfg_norm_fuel out.po_unit.cu_context) D unit.cu_context
     out.po_unit.cu_context vs_in vs /\
   o1_lowered_inv out.po_unit.cu_context vs` by metis_tac[] >>
  `terminates
     (run_context (cfg_norm_fuel out.po_unit.cu_context fuel)
        out.po_unit.cu_context vs)` by
    (fs[ctx_sim_fuel_def] >> metis_tac[dead_result_rel_terminates]) >>
  fs[o1_lowered_inv_def, mem_inv_def] >>
  metis_tac[venom_run_bounded_word_ceiling]
QED

(* S6b.  A fuel bound on the source unit that holds for every entry state
 * gives the output a fuel bound and a memory bound that hold for every
 * entry state, so neither depends on the external-call outcomes or the GAS
 * readings.  Takes S4's premises, with the input-side facts and the
 * source's termination at every raw variant at the plan's rounded seed;
 * the plan cp locates the spill slots (below
 * cp_initial_fmp) and the DRET packing area (above it).  The output fuel
 * is cfg_norm_fuel of the source fuel (run_venom_pipeline_fuel), and the
 * memory bound is the uniform word ceiling, including dynamic accesses. *)
Theorem run_venom_pipeline_run_bounded:
  !lo rpolicy unit out cp fuel.
    o1_pipeline rpolicy unit = SOME out /\
    generate_context_plan out.po_unit.cu_context = SOME cp
    ==>
    ?fuel' M. !D vs.
      o1_source_unit_ok unit /\ ~ctx_has_dalloca unit.cu_context /\
      unit_entry_no_params unit /\
      unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
      o1_run_state_ok vs /\
      reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
      EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
      fixed_region_reserved lo unit.cu_context /\ dead_wf D /\
      vs.vs_initial_fmp = n2w cp.cp_initial_fmp /\
      (!vs_in. raw_variant
         (n2w (initial_fmp_value cp.cp_initial_fmp cp.cp_max_static_eom)) vs_in vs ==>
         raw_unit_memory_ok unit.cu_context vs_in /\
         ptr_discipline lo unit.cu_context vs_in /\
         taint_within D unit.cu_context vs_in /\
         mem_inv dload_offset_ok unit.cu_context vs_in /\
         mem_inv dload_headroom_ok unit.cu_context vs_in /\
         terminates (run_context fuel unit.cu_context vs_in))
      ==>
      venom_run_bounded fuel' M out.po_unit.cu_context vs
Proof
  rpt gen_tac >> strip_tac >>
  rename1 `generate_context_plan _ = SOME cplan` >>
  drule_all run_venom_pipeline_run_bounded_raw >>
  disch_then (qspecl_then [`lo`, `fuel`]
    (qx_choosel_then [`fuel'`, `M`] assume_tac)) >>
  qexistsl_tac [`fuel'`, `M`] >>
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac generated_plan_rounded_seed >>
  qabbrev_tac `seed = initial_fmp_value cplan.cp_initial_fmp cplan.cp_max_static_eom` >>
  `seed < dimword (:256) /\ cplan.cp_max_static_eom < 2 ** 254` by
    (fs[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `fmp_variant_room (SOME (n2w seed)) out.po_unit.cu_context vs` by
    fs[fmp_variant_room_def, w2n_n2w, arithmeticTheory.LESS_MOD, Abbr `seed`] >>
  qpat_x_assum `!D vs fmp. _ ==> venom_run_bounded _ _ _ _`
    (qspecl_then [`D`, `vs`, `n2w seed`] mp_tac) >>
  simp[Abbr `seed`]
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
