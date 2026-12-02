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

(* Only CFG normalization changes the fuel bound in these fixed-state rows. *)
Theorem o1_fixed_row_revert_payload[local]:
  k < LENGTH o1_fn_passes /\ k <> 3 /\ k <> 7 /\
  ctx_pass_stage rp (EL k o1_fn_passes) (o1_walk_view rp k) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row k) C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\ o1_inv D k C vs /\
  (k = 2 ==> fmp_variant_room NONE C' vs) /\
  run_context fuel C vs = Abort Revert_abort s ==>
  ?t. run_context (pass_fuel (EL k o1_fn_passes) C' fuel) C' vs =
        Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata
Proof
  strip_tac >>
  `k = 0 \/ k = 1 \/ k = 2 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 8` by
    (fs[o1_fn_passes_def] >> decide_tac) >>
  gvs[o1_fn_passes_def, pass_fuel_def]
  >- (irule o1ContractMakeSsaTheory.make_ssa_stage_revert_payload >>
      gvs[o1_inv_def, o1_walk_src_inv_def, o1_run_state_ok_def,
          o1_initial_state_ok_def] >> metis_tac[])
  >- (irule o1ContractLowerDloadSimTheory.lower_dload_stage_revert_payload >>
      gvs[o1_inv_def] >> metis_tac[])
  >- (gvs[o1_inv_def, o1_src_inv_def] >>
      `ctx_inst_ids_distinct C` by fs[o1_ctx_shape_def] >>
      `EVERY all_reachable C.ctx_functions /\
       EVERY fn_defs_reach_uses C.ctx_functions` by
        fs[EVERY_MEM, make_ssa_input_ok_def] >>
      drule_all concretizeStageShapeTheory.concretize_stage_shape >> strip_tac >>
      fs[fmp_variant_room_def] >>
      metis_tac[concretizeStageSimTheory.concretize_stage_revert_payload])
  >- (irule o1ContractMakeSsaTheory.make_ssa_stage_revert_payload >>
      gvs[o1_inv_def, o1_run_state_ok_def, o1_initial_state_ok_def] >> metis_tac[])
  >- (`EVERY simplifyCfgDefs$simplify_cfg_fn_ok C.ctx_functions` by
        (gvs[o1_inv_def, o1_ctx_shape_def, o1_ssa_inv_def, EVERY_MEM] >>
         rpt strip_tac >> irule o1ContractSimplifyCfgTheory.simplify_cfg_fn_ok_ssa >>
         metis_tac[o1_fn_shape_def]) >>
      metis_tac[o1ContractSimplifyCfgTheory.simplify_cfg_stage_revert_payload])
  >- (irule o1ContractSueTheory.sue_stage_revert_payload >>
      gvs[o1_inv_def, o1_ssa_inv_def, o1_run_state_ok_def,
          o1_initial_state_ok_def] >> metis_tac[]) >>
  irule o1ContractCfgNormTheory.cfg_norm_stage_revert_payload >>
  gvs[o1_inv_def, o1_ssa_inv_def, o1_run_state_ok_def,
      o1_initial_state_ok_def] >> metis_tac[]
QED

(* Choose DFT's gas oracle at the empty mask. Payload preservation and
   invariant transfer on that same oracle do not depend on the mask. *)
Theorem o1_dft_row_all_dead_payload[local]:
  ctx_pass_stage rp (EL 7 o1_fn_passes) (o1_walk_view rp 7) C C' /\
  o1_ctx_shape C /\ o1_pre 7 C C' /\ o1_run_state_ok vo ==>
  ?vi. gas_variant vi vo /\
    !D. dead_wf D ==> o1_inv D 7 C vi ==>
      ctx_sim D C C' vi vo /\ o1_inv D 8 C' vo /\
      (!fuel s. run_context fuel C vi = Abort Revert_abort s ==>
        ?j t. run_context j C' vo = Abort Revert_abort t /\
              t.vs_returndata = s.vs_returndata)
Proof
  strip_tac >> gvs[o1_fn_passes_def] >>
  Cases_on `EVERY wf_ssa C.ctx_functions`
  >- (drule_all o1DftStageSsaTheory.dft_stage_fn_rel >> strip_tac >>
      drule dftContractGasTheory.ctx_pass_stage_dft >> strip_tac >>
      `ctx_labels_bound C vo.vs_labels` by
        (irule dftContractGasTheory.dft_ctx_labels_bound >> gvs[o1_run_state_ok_def]) >>
      drule_all (Q.INST
        [`D` |-> `<| d_stor := K (K {}); d_trans := K (K {});
                     d_imm := K {}; d_ret := K {} |>`]
        dftContractGasTheory.dft_ctx_sim_gas_revert_payload) >>
      disch_then (qx_choose_then `vi` strip_assume_tac) >>
      `EVERY wf_ssa C'.ctx_functions` by metis_tac[o1DftStageSsaTheory.dft_stage_wf_ssa] >>
      qexists_tac `vi` >> simp[o1_inv_def, o1_ssa_inv_def] >> rpt strip_tac
      >- metis_tac[ctx_sim_empty, ctx_sim_fuel_imp_ctx_sim]
      >- metis_tac[] >>
      qpat_x_assum `!fuel s. run_context fuel C vi = _ ==> _` drule >>
      disch_then (qx_choose_then `t` strip_assume_tac) >>
      qexistsl_tac [`fuel`, `t`] >> simp[]) >>
  qexists_tac `vo` >> simp[gas_variant_refl, o1_inv_def, o1_ssa_inv_def]
QED

Theorem o1_fmp_row_all_dead_payload[local]:
  ctx_pass_stage rp (EL 3 o1_fn_passes) (o1_walk_view rp 3) C C' /\
  o1_ctx_shape C /\ o1_pre 3 C C' /\ o1_run_state_ok vo ==>
  ?vi. raw_variant fmp vi vo /\
    !D. dead_wf D ==> o1_inv D 3 C vi /\ fmp_variant_room (SOME fmp) C' vo ==>
      ctx_sim D C C' vi vo /\ o1_inv D 4 C' vo /\
      (!fuel s. run_context fuel C vi = Abort Revert_abort s ==>
        ?j t. run_context j C' vo = Abort Revert_abort t /\
              t.vs_returndata = s.vs_returndata)
Proof
  strip_tac >>
  qexists_tac `vo with <| vs_fmp := fmp; vs_initial_fmp := fmp |>` >>
  conj_tac >- simp[raw_variant_def, gas_variant_def, venom_state_component_equality] >>
  rpt gen_tac >> strip_tac >> strip_tac >> fs[o1_fn_passes_def, o1_run_state_ok_def] >>
  drule_all o1ContractFmpLoweringTheory.o1_static_stage_fmp_lowering_fixed >>
  disch_then (qspec_then `fmp` mp_tac) >>
  simp[] >> strip_tac >>
  conj_tac >- metis_tac[ctx_sim_fuel_imp_ctx_sim] >>
  rpt strip_tac >>
  drule_all o1ContractFmpLoweringTheory.fmp_lowering_stage_revert_payload >>
  disch_then (qx_choose_then `t` strip_assume_tac) >>
  qexistsl_tac [`fuel`, `t`] >> simp[]
QED

Theorem o1_gas_row_all_dead_payload[local]:
  k < LENGTH o1_fn_passes /\ k <> 3 /\
  ctx_pass_stage rp (EL k o1_fn_passes) (o1_walk_view rp k) C C' /\
  o1_ctx_shape C /\ o1_pre k C C' /\ o1_run_state_ok vo ==>
  ?vi. gas_variant vi vo /\
    !D. dead_wf D ==> o1_inv D k C vi /\
      (k = 2 ==> fmp_variant_room NONE C' vi) ==>
      ctx_sim D C C' vi vo /\ o1_inv D (SUC k) C' vo /\
      (!fuel s. run_context fuel C vi = Abort Revert_abort s ==>
        ?j t. run_context j C' vo = Abort Revert_abort t /\
              t.vs_returndata = s.vs_returndata)
Proof
  strip_tac >> Cases_on `k = 7`
  >- (gvs[] >> irule o1_dft_row_all_dead_payload >> metis_tac[]) >>
  qexists_tac `vo` >> simp[gas_variant_refl] >> rpt gen_tac >> strip_tac >> strip_tac >>
  `ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) C') D C C' vo vo /\
   o1_inv D (SUC k) C' vo` by
    (Cases_on `k = 2`
     >- (gvs[o1_run_state_ok_def] >>
         `ctx_has_dalloca C ==> fmp_variant_room NONE C' vo` by simp[] >>
         drule_all o1ContractConcretizeTheory.o1_static_stage_concretize_mem_loc_headroom >>
         simp[]) >>
     `o1_run_contract rp D k` by
       (`k = 0 \/ k = 1 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 8` by
          (fs[o1_fn_passes_def] >> decide_tac) >>
        gvs[o1ContractTheoremsTheory.o1_contract_make_ssa_1,
            o1ContractTheoremsTheory.o1_contract_lower_dload,
            o1ContractTheoremsTheory.o1_contract_make_ssa_2,
            o1ContractTheoremsTheory.o1_contract_simplify_cfg,
            o1ContractTheoremsTheory.o1_contract_sue,
            o1ContractTheoremsTheory.o1_contract_cfg_normalization]) >>
     fs[o1_run_contract_def, o1_stage_contract_def] >> metis_tac[]) >>
  conj_tac >- metis_tac[ctx_sim_fuel_imp_ctx_sim] >> simp[] >>
  rpt strip_tac >>
  fs[o1_pre_def] >> drule_all o1_fixed_row_revert_payload >>
  disch_then (qx_choose_then `t` strip_assume_tac) >>
  qexistsl_tac [`pass_fuel (EL k o1_fn_passes) C' fuel`, `t`] >> simp[]
QED

(* Select the intermediate oracle backwards, then propagate invariants
   and the revert run forwards, with the same states for every mask. *)

Theorem o1_gas_segments_all_dead_payload[local]:
  !n. m < n /\
  (!k vo. m <= k /\ k < n /\ o1_run_state_ok vo ==>
     ?vi. gas_variant vi vo /\
       !D. dead_wf D ==> Inv D k (stage k) vi ==>
        ctx_sim D (stage k) (stage (SUC k)) vi vo /\
        Inv D (SUC k) (stage (SUC k)) vo /\
        (!fuel s. run_context fuel (stage k) vi = Abort Revert_abort s ==>
          ?j t. run_context j (stage (SUC k)) vo = Abort Revert_abort t /\
                t.vs_returndata = s.vs_returndata)) ==>
  !vo. o1_run_state_ok vo ==>
    ?vi. gas_variant vi vo /\
      !D. dead_wf D ==> Inv D m (stage m) vi ==>
       ctx_sim D (stage m) (stage n) vi vo /\ Inv D n (stage n) vo /\
       (!fuel s. run_context fuel (stage m) vi = Abort Revert_abort s ==>
         ?j t. run_context j (stage n) vo = Abort Revert_abort t /\
               t.vs_returndata = s.vs_returndata)
Proof
  Induct >> rpt strip_tac >- fs[] >>
  Cases_on `m = n` >- (gvs[] >> first_x_assum irule >> simp[]) >>
  qpat_x_assum `m < n /\ _ ==> _` mp_tac >>
  (impl_tac >- (simp[] >> rpt strip_tac >> first_x_assum irule >> simp[])) >>
  strip_tac >>
  qpat_x_assum `!k vo. m <= k /\ k < SUC n /\ _ ==> _`
    (qspecl_then [`n`, `vo`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `b` strip_assume_tac) >>
  `o1_run_state_ok b` by metis_tac[gas_variant_run_state_ok] >>
  qpat_x_assum `!vo. o1_run_state_ok vo ==> _`
    (qspec_then `b` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `vi` strip_assume_tac) >>
  qexists_tac `vi` >> conj_tac >- metis_tac[gas_variant_trans] >>
  rpt strip_tac >> metis_tac[ctx_sim_trans]
QED

Theorem o1_gas_walk_all_dead_payload[local]:
  m < n /\ n <= LENGTH o1_fn_passes /\ ~(m <= 3 /\ 3 < n) /\
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k < LENGTH o1_fn_passes ==> o1_pre k (stage k) (stage (SUC k))) /\
  o1_run_state_ok vo ==>
  ?vi. gas_variant vi vo /\
    !D. dead_wf D ==> (o1_inv D m (stage m) vi /\
      fmp_variant_room NONE (stage 3) vi ==>
      ctx_sim D (stage m) (stage n) vi vo /\ o1_inv D n (stage n) vo /\
      fmp_variant_room NONE (stage 3) vo /\
      (!fuel s. run_context fuel (stage m) vi = Abort Revert_abort s ==>
        ?j t. run_context j (stage n) vo = Abort Revert_abort t /\
              t.vs_returndata = s.vs_returndata))
Proof
  strip_tac >>
  irule (SIMP_RULE (srw_ss()) [GSYM CONJ_ASSOC]
     (Q.INST [`Inv` |-> `\D k C v. o1_inv D k C v /\
                                    fmp_variant_room NONE (stage 3) v`]
        (Q.SPEC `n` o1_gas_segments_all_dead_payload))) >>
  simp[] >> rpt strip_tac >>
  `k < LENGTH o1_fn_passes /\ k <> 3` by decide_tac >>
  `?vi. gas_variant vi vo' /\
      !D. dead_wf D ==> o1_inv D k (stage k) vi /\
        (k = 2 ==> fmp_variant_room NONE (stage (SUC k)) vi) ==>
        ctx_sim D (stage k) (stage (SUC k)) vi vo' /\
        o1_inv D (SUC k) (stage (SUC k)) vo' /\
        (!fuel s. run_context fuel (stage k) vi = Abort Revert_abort s ==>
          ?j t. run_context j (stage (SUC k)) vo' = Abort Revert_abort t /\
                t.vs_returndata = s.vs_returndata)` by
    (irule o1_gas_row_all_dead_payload >> simp[] >>
     qexists_tac `rpolicy` >> simp[]) >>
  qexists_tac `vi` >> simp[] >> rpt gen_tac >> strip_tac >> strip_tac >>
  `vo'.vs_initial_fmp = vi.vs_initial_fmp` by metis_tac[gas_variant_initial_fmp] >>
  `fmp_variant_room NONE (stage 3) vo'` by fs[fmp_variant_room_def] >>
  `k = 2 ==> fmp_variant_room NONE (stage (SUC k)) vi` by simp[] >>
  simp[] >> metis_tac[]
QED

Theorem o1_walk_stages_all_dead_payload[local]:
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k < LENGTH o1_fn_passes ==> o1_pre k (stage k) (stage (SUC k))) /\
  o1_run_state_ok vo ==>
  ?vi. raw_variant fmp vi vo /\
    !D. dead_wf D ==> (o1_inv D 0 (stage 0) vi /\
      fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vo ==>
      ctx_sim D (stage 0) (stage (LENGTH o1_fn_passes)) vi vo /\
      o1_inv D (LENGTH o1_fn_passes) (stage (LENGTH o1_fn_passes)) vo /\
      (!fuel s. run_context fuel (stage 0) vi = Abort Revert_abort s ==>
        ?j t. run_context j (stage (LENGTH o1_fn_passes)) vo = Abort Revert_abort t /\
              t.vs_returndata = s.vs_returndata))
Proof
  strip_tac >>
  drule o1_walk_stages_max_live_eom >>
  disch_then (fn th => mp_tac (Q.SPEC `1` th) >> mp_tac (Q.SPEC `6` th)) >>
  `LENGTH o1_fn_passes = 9` by simp[o1_fn_passes_def] >> simp[] >> rpt strip_tac >>
  drule_at (Pos (el 4))
    (Q.INST [`m` |-> `4`, `n` |-> `9`] o1_gas_walk_all_dead_payload) >>
  simp[] >> disch_then (qspec_then `vo` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `v4` strip_assume_tac) >>
  `o1_run_state_ok v4` by metis_tac[gas_variant_run_state_ok] >>
  `?v3. raw_variant fmp v3 v4 /\
     !D. dead_wf D ==> o1_inv D 3 (stage 3) v3 /\
       fmp_variant_room (SOME fmp) (stage 4) v4 ==>
       ctx_sim D (stage 3) (stage 4) v3 v4 /\ o1_inv D 4 (stage 4) v4 /\
       (!fuel s. run_context fuel (stage 3) v3 = Abort Revert_abort s ==>
         ?j t. run_context j (stage 4) v4 = Abort Revert_abort t /\
               t.vs_returndata = s.vs_returndata)` by
    (irule o1_fmp_row_all_dead_payload >>
     qpat_x_assum `!k. k < LENGTH _ ==> ctx_pass_stage _ _ _ _ _`
       (qspec_then `3` mp_tac) >>
     qpat_x_assum `!k. k < LENGTH _ ==> o1_pre _ _ _`
       (qspec_then `3` mp_tac) >> simp[] >>
     rpt strip_tac >> qexists_tac `rpolicy` >> simp[]) >>
  `o1_run_state_ok v3` by metis_tac[raw_variant_run_state_ok] >>
  drule_at (Pos (el 4))
    (Q.INST [`m` |-> `0`, `n` |-> `3`] o1_gas_walk_all_dead_payload) >>
  simp[] >> disch_then (qspec_then `v3` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `vi` strip_assume_tac) >>
  qexists_tac `vi` >> conj_tac >- metis_tac[gas_raw_variant_trans, raw_gas_variant_trans] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  `v4.vs_initial_fmp = vo.vs_initial_fmp /\ vi.vs_initial_fmp = fmp` by
    (fs[raw_variant_def] >> imp_res_tac gas_variant_initial_fmp >> gvs[]) >>
  `fmp_variant_room NONE (stage 3) vi /\ fmp_variant_room NONE (stage 3) v4 /\
   fmp_variant_room (SOME fmp) (stage 4) v4` by
    (fs[fmp_variant_room_def] >> rpt strip_tac >> gvs[] >> decide_tac) >>
  qpat_x_assum `!D. dead_wf D ==> o1_inv D 0 _ _ /\ _ ==> _`
    (qspec_then `D` mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum `!D. dead_wf D ==> o1_inv D 3 _ _ /\ _ ==> _`
    (qspec_then `D` mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum `!D. dead_wf D ==> o1_inv D 4 _ _ /\ _ ==> _`
    (qspec_then `D` mp_tac) >> simp[] >> strip_tac >>
  conj_tac >- metis_tac[ctx_sim_trans] >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!fuel s. run_context fuel (stage 0) vi = _ ==> _` drule >>
  disch_then strip_assume_tac >>
  qpat_x_assum `!fuel s. run_context fuel (stage 3) v3 = _ ==> _` drule >>
  disch_then strip_assume_tac >>
  qpat_x_assum `!fuel s. run_context fuel (stage 4) v4 = _ ==> _` drule >>
  metis_tac[]
QED

Theorem o1_walk_all_dead_payload[local]:
  fcg = fcg_analyze unit.cu_context /\ o1_ctx_shape unit.cu_context /\
  unit.cu_context.ctx_entry = SOME entry /\
  reachable_fcg_acyclic unit.cu_context fcg /\
  ALL_DISTINCT (unit_label_namespace unit) /\
  run_callee_first rpolicy o1_fn_passes (fcg_postorder fcg entry)
    (prune_unit_fcg_unreachable unit fcg) s = SOME (unit', s') /\
  ir_supply_inst_ok s /\ EVERY (o1_fn_row 0) unit.cu_context.ctx_functions ==>
  !fmp vo. o1_run_state_ok vo ==>
    ?vi. raw_variant fmp vi vo /\
      !D. dead_wf D ==>
        o1_walk_src_inv D (prune_unit_fcg_unreachable unit fcg).cu_context vi /\
        fmp_variant_room (SOME fmp) unit'.cu_context vo ==>
        ctx_sim D (prune_unit_fcg_unreachable unit fcg).cu_context
          unit'.cu_context vi vo /\ o1_lowered_inv unit'.cu_context vo /\
        (!fuel post. run_context fuel
           (prune_unit_fcg_unreachable unit fcg).cu_context vi = Abort Revert_abort post ==>
          ?j t. run_context j unit'.cu_context vo = Abort Revert_abort t /\
                t.vs_returndata = post.vs_returndata)
Proof
  strip_tac >> drule_all o1_ctx_shape_prune >> strip_tac >>
  drule_all o1_walk_callee_first >> strip_tac >>
  fs[venomPipelineRunnerTheory.run_callee_first_def] >>
  drule_at (Pos (el 3)) (Q.INST [`R` |-> `o1_fn_row`] o1ComposeSupportTheory.o1_schedule_stages) >>
  (impl_tac >- fs[o1LabelFlowStaticContractsTheory.o1_fn_passes_steps,
                  o1FnScheduleDecompHelpersTheory.o1_step_contracts_from_rows, o1_prune_every]) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `?names. callee_first names (stage 0).ctx_functions` by
    (qexists_tac `fcg_postorder fcg entry` >> gvs[]) >>
  `(!D C vs. o1_inv D 0 C vs <=>
       o1_walk_src_inv D C vs /\ ?names. callee_first names C.ctx_functions) /\
   (!D. o1_inv D (LENGTH o1_fn_passes) = o1_lowered_inv)` by
    simp[o1_inv_def, o1_fn_passes_def] >>
  `?vi. raw_variant fmp vi vo /\
      !D. dead_wf D ==>
        o1_inv D 0 (stage 0) vi /\ fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vo ==>
        ctx_sim D (stage 0) (stage (LENGTH o1_fn_passes)) vi vo /\
        o1_inv D (LENGTH o1_fn_passes) (stage (LENGTH o1_fn_passes)) vo /\
        (!fuel post. run_context fuel (stage 0) vi = Abort Revert_abort post ==>
          ?j t. run_context j (stage (LENGTH o1_fn_passes)) vo = Abort Revert_abort t /\
                t.vs_returndata = post.vs_returndata)` by
    (irule o1_walk_stages_all_dead_payload >> simp[o1_pre_def] >>
     qexists_tac `rpolicy` >> rpt strip_tac >>
     first_x_assum drule >> simp[o1_walk_view_def]) >>
  qexists_tac `vi` >> gvs[] >> metis_tac[]
QED

Theorem o1_pre_walk_payload[local]:
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit s = SOME (unit', s') /\
  o1_ctx_shape unit.cu_context /\
  ALL_DISTINCT (unit_label_namespace unit) /\ ir_supply_inst_ok s /\
  o1_run_state_ok vs /\ o1_pre_walk_inv D unit.cu_context vs /\
  run_context fuel unit.cu_context vs = Abort Revert_abort post ==>
  ?tpost. run_context fuel unit'.cu_context vs = Abort Revert_abort tpost /\
          tpost.vs_returndata = post.vs_returndata
Proof
  strip_tac >> drule o1ComposeSupportTheory.o1_pre_walk_runs >> strip_tac >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) any_view
     unit.cu_context mid.cu_context /\
   o1_ctx_shape mid.cu_context /\ unit_labels_wf mid /\ ir_supply_inst_ok t` by
    (qpat_assum `run_mapped_functions _ (CFP_Simple VP_SimplifyCFG) _ _ = _`
       (mp_then (Pat `run_mapped_functions _ _ _ _ = _`) mp_tac o1ComposeSupportTheory.mapped_pass_stage) >>
     simp[o1ContractSimplifyCfgTheory.o1_contract_simplify_cfg_pre_walk]) >>
  `EVERY simplifyCfgDefs$simplify_cfg_fn_ok unit.cu_context.ctx_functions` by
    (gvs[o1_pre_walk_inv_def, o1_ctx_shape_def, EVERY_MEM] >>
     rpt strip_tac >> irule o1ContractSimplifyCfgTheory.simplify_cfg_fn_ok_no_phi >>
     simp[EVERY_MEM] >> metis_tac[o1_fn_shape_def]) >>
  `?m. run_context fuel mid.cu_context vs = Abort Revert_abort m /\
       m.vs_returndata = post.vs_returndata` by
    metis_tac[o1ContractSimplifyCfgTheory.simplify_cfg_stage_revert_payload] >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_DretDesugar) any_view
     mid.cu_context unit'.cu_context` by
    (qpat_assum `run_mapped_functions _ (CFP_Simple VP_DretDesugar) _ _ = _`
       (mp_then (Pat `run_mapped_functions _ _ _ _ = _`) mp_tac o1ComposeSupportTheory.mapped_pass_stage) >>
     simp[o1DretDesugarContractTheory.o1_contract_dret_desugar_pre_walk,
          o1ComposeSupportTheory.unit_labels_wf_namespace] >> metis_tac[]) >>
  drule_all o1DretDesugarContractTheory.dret_desugar_stage_revert_payload >>
  metis_tac[]
QED

Theorem run_context_revert_unique[local]:
  run_context fuel C s = Abort Revert_abort a /\
  run_context fuel' C s = Abort Revert_abort b ==> a = b
Proof
  simp[venomExecSemanticsTheory.run_context_def, venomExecSemanticsTheory.run_function_def] >>
  Cases_on `C.ctx_entry` >> simp[] >>
  rename1 `lookup_function name C.ctx_functions` >>
  Cases_on `lookup_function name C.ctx_functions` >> simp[] >>
  rename1 `fn_entry_label fn` >> Cases_on `fn_entry_label fn` >> simp[] >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `run_blocks _ _ _ init` >>
  `terminates (run_blocks fuel C fn init) /\ terminates (run_blocks fuel' C fn init)` by
    simp[passSimulationDefsTheory.terminates_def] >>
  `fuel <= fuel' \/ fuel' <= fuel` by decide_tac >>
  drule_all o1PassLiftTheory.run_blocks_terminates_mono >> simp[]
QED

Theorem o1_pipeline_stage_facts_all_dead_payload[local]:
  run_venom_pipeline mem_ok calling_ok post_ok rpolicy o1_pipeline_spec unit = SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit ==>
  !fmp vo. o1_run_state_ok vo ==>
    ?vi. raw_variant fmp vi vo /\
      !D. dead_wf D ==> o1_pre_walk_inv D unit.cu_context vi /\
        fmp_variant_room (SOME fmp) out.po_unit.cu_context vo ==>
        ctx_sim D unit.cu_context out.po_unit.cu_context vi vo /\
        o1_lowered_inv out.po_unit.cu_context vo /\
        (!fuel post. run_context fuel unit.cu_context vi = Abort Revert_abort post ==>
          ?j t. run_context j out.po_unit.cu_context vo = Abort Revert_abort t /\
                t.vs_returndata = post.vs_returndata)
Proof
  strip_tac >> drule o1ComposeSupportTheory.o1_driver_runs >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by metis_tac[o1_source_unit_ok_ctx_shape] >>
  `ir_supply_inst_ok (init_ir_supply unit)` by simp[irSupplyTheory.init_ir_supply_inst_ok] >>
  drule_all o1_pre_walk_rows >> strip_tac >>
  drule_all o1_pre_walk_sim >> strip_tac >>
  `unit.cu_context.ctx_entry = SOME entry` by metis_tac[] >>
  drule_at (Pos (el 6)) o1_walk_all_dead_payload >>
  simp[o1ComposeSupportTheory.unit_labels_wf_namespace] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!fmp vo. _` (qspecl_then [`fmp`, `vo`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `vi` strip_assume_tac) >>
  qexists_tac `vi` >> simp[] >> rpt gen_tac >> strip_tac >> strip_tac >>
  `o1_run_state_ok vi` by metis_tac[raw_variant_run_state_ok] >>
  `ctx_sim_fuel I D unit.cu_context pre.cu_context vi vi /\
   o1_walk_src_inv D pre.cu_context vi` by metis_tac[] >>
  qabbrev_tac `P = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context` >>
  `(!fuel vs. run_context fuel pre.cu_context vs = run_context fuel P vs) /\
   (!vs. mem_inv raw_mem_ok pre.cu_context vs ==> mem_inv raw_mem_ok P vs)` by
    (simp[Abbr `P`] >> irule o1_prune_sim >> metis_tac[raw_mem_ok_ctx_free]) >>
  `o1_walk_src_inv D P vi` by
    (qpat_x_assum `o1_walk_src_inv D pre.cu_context vi` mp_tac >>
     rewrite_tac[o1_walk_src_inv_def] >> strip_tac >> conj_tac
     >- (simp[Abbr `P`] >> irule o1_src_inv_prune >> metis_tac[])
     >> conj_tac >> simp[Abbr `P`] >> irule o1_prune_every >> first_assum ACCEPT_TAC) >>
  `ctx_sim_fuel I D unit.cu_context P vi vi` by
    (irule ctx_sim_run_context_eq >> qexists_tac `pre.cu_context` >> simp[]) >>
  qpat_x_assum `!D. dead_wf D ==> _` (qspec_then `D` mp_tac) >> simp[] >> strip_tac >>
  conj_tac >- metis_tac[ctx_sim_trans, ctx_sim_fuel_imp_ctx_sim] >> simp[] >>
  rpt strip_tac >>
  drule_all o1_pre_walk_payload >> strip_tac >>
  `run_context fuel P vi = Abort Revert_abort tpost` by metis_tac[] >>
  qpat_x_assum `!fuel post. run_context fuel P vi = _ ==> _` drule >>
  simp[]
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
  drule_all o1_pipeline_stage_facts_all_dead_payload >>
  disch_then (qspec_then `fmp` (qx_choose_then `vi` strip_assume_tac)) >>
  qexists_tac `vi` >> simp[] >> rpt gen_tac >> strip_tac >> strip_tac >>
  `vi.vs_fmp = vi.vs_initial_fmp` by
    gvs[raw_variant_def, gas_variant_def, venom_state_component_equality] >>
  `o1_pre_walk_inv D unit.cu_context vi` by metis_tac[] >>
  qpat_x_assum `!D. dead_wf D ==> _` (qspec_then `D` mp_tac) >>
  simp[fmp_variant_room_def] >> strip_tac >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `!fuel post. run_context fuel _ vi = _ ==> _` drule >>
  disch_then strip_assume_tac >>
  metis_tac[run_context_revert_unique]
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
