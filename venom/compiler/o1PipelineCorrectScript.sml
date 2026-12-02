(*
 * The three planned O1 producers, PLAN §5.8 S4-S6.
 * S4 and S6 follow from the per-pass contracts (o1ContractTheorems) by the
 * composition in o1PipelineCompose; the only admissions on their path are
 * the eleven contract theorems, one per pass run.  S5 follows from the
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
    (!eom. max_live_eom out.po_unit.cu_context = SOME eom ==>
           eom <= w2n vs_out.vs_initial_fmp) /\
    w2n vs_out.vs_initial_fmp <= w2n fmp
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
    (!eom. max_live_eom out.po_unit.cu_context = SOME eom ==>
           eom <= w2n vs_out.vs_initial_fmp) /\
    w2n vs_out.vs_initial_fmp <= w2n fmp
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

(* S4 with the dead bytes chosen after the run: one input state serves
 * every well-formed D (dead_wf). *)
Theorem run_venom_pipeline_correct_all_dead:
  !lo rpolicy unit out vs_out fmp.
    o1_pipeline rpolicy unit = SOME out /\
    o1_source_unit_ok unit /\
    unit_entry_no_params unit /\
    unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\ o1_run_state_ok vs_out /\
    reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
    EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
    fixed_region_reserved lo unit.cu_context /\
    (!eom. max_live_eom out.po_unit.cu_context = SOME eom ==>
           eom <= w2n vs_out.vs_initial_fmp) /\
    w2n vs_out.vs_initial_fmp <= w2n fmp
    ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      !D. dead_wf D ==> (raw_unit_memory_ok unit.cu_context vs_in /\
       ptr_discipline lo unit.cu_context vs_in /\
       taint_within D unit.cu_context vs_in /\
       mem_inv dload_offset_ok unit.cu_context vs_in /\
       mem_inv dload_headroom_ok unit.cu_context vs_in ==>
       ctx_sim D unit.cu_context out.po_unit.cu_context vs_in vs_out /\
       o1_lowered_inv out.po_unit.cu_context vs_out)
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
  simp[fmp_variant_room_def] >> strip_tac >>
  qexists_tac `vs_in` >> simp[] >> rpt strip_tac >>
  `vs_in.vs_fmp = vs_in.vs_initial_fmp` by
    gvs[raw_variant_def, gas_variant_def,
        venomStateTheory.venom_state_component_equality] >>
  metis_tac[]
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
    (!eom. max_live_eom out.po_unit.cu_context = SOME eom ==>
           eom <= w2n vs_out.vs_initial_fmp) /\
    w2n vs_out.vs_initial_fmp <= w2n fmp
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
    (!eom. max_live_eom out.po_unit.cu_context = SOME eom ==>
           eom <= w2n vs_out.vs_initial_fmp)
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

(* The generated plan's initial free-memory pointer is at or above every
 * live static layout end: S4's room premise at the codegen entry state. *)
Theorem generate_context_plan_eom_room:
  !C cp vs.
  generate_context_plan C = SOME cp /\ vs.vs_initial_fmp = n2w cp.cp_initial_fmp ==>
  !eom. max_live_eom C = SOME eom ==> eom <= w2n vs.vs_initial_fmp
Proof
  rpt strip_tac >> drule generate_context_plan_spill_gap >> strip_tac >>
  drule generate_context_plan_layout_wf >>
  gvs[stackPlanTypesTheory.context_plan_layout_wf_def, w2n_n2w, arithmeticTheory.LESS_MOD]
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
      w2n vs.vs_initial_fmp <= w2n fmp /\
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
  `!eom. max_live_eom out.po_unit.cu_context = SOME eom ==>
         eom <= w2n vs.vs_initial_fmp` by
    metis_tac[generate_context_plan_eom_room] >>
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
 * source's termination at every input state S4 may pick (a gas_variant of
 * the output state); the plan cp locates the spill slots (below
 * cp_initial_fmp) and the DRET packing area (above it).  The output fuel
 * is cfg_norm_fuel of the source fuel (run_venom_pipeline_fuel), and the
 * memory bound is the uniform word ceiling, including dynamic accesses. *)
(* Previous static-layout proof, retained for its pointer-transport steps.
 * Its final static bound does not follow from the dynamic lowered invariant:
Proof
  rpt gen_tac >> strip_tac >>
  qexistsl_tac [`cfg_norm_fuel out.po_unit.cu_context fuel`,
                `case max_live_eom out.po_unit.cu_context of
                   SOME eom => eom | NONE => 0`] >>
  rpt gen_tac >> strip_tac >>
  `!eom. max_live_eom out.po_unit.cu_context = SOME eom ==>
         eom <= w2n vs.vs_initial_fmp` by
    metis_tac[generate_context_plan_eom_room] >>
  mp_tac (Q.SPECL [`D`, `lo`, `rpolicy`, `unit`, `out`, `vs`,
                   `vs.vs_initial_fmp`]
            run_venom_pipeline_fuel) >>
  impl_tac >- simp[] >> strip_tac >>
  `gas_variant vs_in vs` by
    metis_tac[raw_variant_gas_variant, o1_run_state_ok_def] >>
  qpat_x_assum `!vs_in. gas_variant vs_in vs ==> _`
    (qspec_then `vs_in` mp_tac) >>
  simp[] >> strip_tac >>
  `ctx_sim_fuel (cfg_norm_fuel out.po_unit.cu_context) D unit.cu_context
     out.po_unit.cu_context vs_in vs /\
   o1_lowered_inv out.po_unit.cu_context vs` by metis_tac[] >>
  fs[o1_lowered_inv_def, ctx_sim_fuel_def] >>
  qpat_x_assum `!fuel. _` (qspec_then `fuel` mp_tac) >>
  simp[] >> strip_tac >>
  simp[venom_run_bounded_def] >> conj_tac
  >- metis_tac[dead_result_rel_terminates] >>
  `static_mem_ok eom =
     (\ctx fn inst s. in_revert_forward fn s \/
        EVERY (\(off,len). len = 0 \/ off + len <= eom)
          (inst_mem_ranges inst s))` by
    simp[FUN_EQ_THM, static_mem_ok_def] >>
  fs[]
QED
*)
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
      (!vs_in. gas_variant vs_in vs ==>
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
  drule_all run_venom_pipeline_run_bounded_raw >>
  disch_then (qspecl_then [`lo`, `fuel`]
    (qx_choosel_then [`fuel'`, `M`] assume_tac)) >>
  qexistsl_tac [`fuel'`, `M`] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum
    (qspecl_then [`D`, `vs`, `vs.vs_initial_fmp`] mp_tac) >>
  impl_tac
  >- (fs[] >> metis_tac[raw_variant_gas_variant, o1_run_state_ok_def]) >>
  simp[]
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
  drule_all o1_pipeline_stage_facts >> strip_tac >>
  irule o1_ctx_shape_unit_shape_ok >> simp[]
QED
