(*
 * The O1 pipeline from its per-pass contracts.
 *
 * run_venom_pipeline is two pre-walk schedules (SimplifyCFG, DretDesugar
 * over every function), the pruning of unreachable functions, and the
 * callee-first walk of o1_fn_passes.  Each schedule decomposes into stage
 * contexts (o1ScheduleDecomp); each consecutive pair is one contract
 * theorem's instance (o1PassContract); pruning is a context agreement
 * (ctxLookupAgree).  Composing them gives o1_pipeline_stage_facts: the
 * output context's shape, a forward simulation up to any well-formed set
 * of dead bytes (dead_wf) from every initial state that satisfies the raw
 * memory invariant, and the lowered memory
 * invariant of the output.  o1PipelineCorrect states S4 and S6 from it.
 *
 * The DFT gas contract chooses an input oracle for each output oracle.
 * Composition chooses these inputs backwards, then propagates invariants
 * forwards under the chosen source input's invariant guard.
 *)
Theory o1PipelineCompose
Ancestors
  o1LabelFlowStaticContracts
  o1ContractMakeSsa o1ContractLowerDloadSim concretizeStageSim
  o1ContractFmpLowering o1ContractSue o1ContractCfgNorm
  o1DftStageSsa dftContractGas
  o1ComposeSupport o1PassContract o1ContractTheorems o1ScheduleDecomp
  o1FnScheduleDecompHelpers o1DretDesugarContract o1ContractSimplifyCfg
  ctxLookupAgree ptrDiscipline ptrDisciplineAgree unitMemInv
  unitTransformDefs unitShapeDefs venomPipelineDriver venomPipelineRunner
  venomPipelineRunnerProps venomPassDispatcherProps venomFnScheduleRunner venomPassSchedule
  venomPassDispatcher venomCompilerWf venomWf venomInst venomExecSemantics
  venomState stateEquivProps fcgDefs fcgPruning fcgPostorder
  fcgAnalysisProps fcgBridge contextCodegenRel venomMemDefs list rich_list

(* Exact observable agreement supplies the same input for every mask. *)

Theorem storage_agree_except_mono:
  X SUBSET Y /\ storage_agree_except X st1 st2 ==>
  storage_agree_except Y st1 st2
Proof
  rw[storage_agree_except_def, word_agree_except_def, key_taint_def,
     pred_setTheory.SUBSET_DEF] >>
  metis_tac[]
QED

Theorem accounts_agree_from_empty[local]:
  accounts_agree_except
    <| d_stor := K (K {}); d_trans := K (K {});
       d_imm := K {}; d_ret := K {} |> a1 a2 ==>
  accounts_agree_except D a1 a2
Proof
  simp[accounts_agree_except_def] >>
  metis_tac[storage_agree_except_mono, pred_setTheory.EMPTY_SUBSET]
QED

Theorem transient_agree_except_empty[local]:
  transient_agree_except
    <| d_stor := K (K {}); d_trans := K (K {});
       d_imm := K {}; d_ret := K {} |> t1 t2 ==>
  transient_agree_except D t1 t2
Proof
  simp[transient_agree_except_def] >>
  metis_tac[storage_agree_except_mono, pred_setTheory.EMPTY_SUBSET]
QED

Theorem imms_agree_except_empty[local]:
  imms_agree_except
    <| d_stor := K (K {}); d_trans := K (K {});
       d_imm := K {}; d_ret := K {} |> i1 i2 ==>
  imms_agree_except D i1 i2
Proof
  simp[imms_agree_except_def, word_agree_except_def] >> metis_tac[]
QED

Theorem request_agree_except_empty:
  request_agree_except
    <| d_stor := K (K {}); d_trans := K (K {});
       d_imm := K {}; d_ret := K {} |> r1 r2 ==>
  request_agree_except D r1 r2
Proof
  simp[request_agree_except_def] >>
  metis_tac[accounts_agree_from_empty, transient_agree_except_empty]
QED

Theorem dead_result_rel_empty[local]:
  dead_result_rel
    <| d_stor := K (K {}); d_trans := K (K {});
       d_imm := K {}; d_ret := K {} |> r1 r2 ==>
  dead_result_rel D r1 r2
Proof
  Cases_on `r1` >> Cases_on `r2` >> simp[dead_result_rel_def] >>
  rpt strip_tac
  >- metis_tac[accounts_agree_from_empty]
  >- metis_tac[transient_agree_except_empty]
  >- metis_tac[imms_agree_except_empty] >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >>
  match_mp_tac LIST_REL_mono >> simp[request_agree_except_empty]
QED

Theorem ctx_sim_empty:
  ctx_sim
    <| d_stor := K (K {}); d_trans := K (K {});
       d_imm := K {}; d_ret := K {} |> ctx ctx' s s' ==>
  ctx_sim D ctx ctx' s s'
Proof
  simp[ctx_sim_def] >> metis_tac[dead_result_rel_empty]
QED

Theorem o1_stage_contract_gas_all_dead[local]:
  o1_stage_contract_gas rp
    <| d_stor := K (K {}); d_trans := K (K {});
       d_imm := K {}; d_ret := K {} |> fo pass view pre Inv Inv' /\
  ctx_pass_stage rp pass view C C' /\ pre C C' /\
  o1_ctx_shape C /\ o1_run_state_ok vo ==>
  ?vi. fmp_variant fo vi vo /\
    !D. dead_wf D ==>
      (Inv C vi /\ fmp_variant_room fo C' vo ==>
       ctx_sim D C C' vi vo /\ Inv' C' vo)
Proof
  rw[o1_stage_contract_gas_def, dead_wf_def] >>
  first_x_assum drule_all >> strip_tac >>
  qexists_tac `vs` >> metis_tac[ctx_sim_empty, ctx_sim_fuel_imp_ctx_sim]
QED

(* ===== Simulations compose ===== *)

Theorem ctx_sim_trans:
  dead_wf D /\ ctx_sim D C1 C2 s1 s2 /\ ctx_sim D C2 C3 s2 s3 ==>
  ctx_sim D C1 C3 s1 s3
Proof
  rw[ctx_sim_def] >> first_x_assum drule >> strip_tac >>
  `terminates (run_context fuel' C2 s2)` by
    metis_tac[dead_result_rel_terminates] >>
  first_x_assum drule >> strip_tac >>
  metis_tac[dead_result_rel_trans]
QED

Theorem guarded_ctx_sim_trans:
  dead_wf D /\
  (!b. o1_run_state_ok b ==>
    ?a. gas_variant a b /\
      (Inv A a ==> ctx_sim_fuel f D A B a b /\ Mid B b)) /\
  (!c. o1_run_state_ok c ==>
    ?b. gas_variant b c /\
      (Mid B b ==> ctx_sim_fuel g D B C b c /\ Post C c)) /\
  o1_run_state_ok c ==>
  ?a. gas_variant a c /\
    (Inv A a ==> ctx_sim_fuel (g o f) D A C a c /\ Post C c)
Proof
  strip_tac >>
  qpat_x_assum `!c. _` (qspec_then `c` mp_tac) >>
  simp[] >> strip_tac >>
  `o1_run_state_ok b` by metis_tac[gas_variant_run_state_ok] >>
  qpat_x_assum `!b. _` (qspec_then `b` mp_tac) >>
  simp[] >> strip_tac >>
  qexists_tac `a` >> conj_tac
  >- metis_tac[gas_variant_trans] >>
  strip_tac >> metis_tac[ctx_sim_fuel_trans]
QED

Theorem guarded_ctx_sim_revert_empty_trans[local]:
  dead_wf D /\
  (!b. o1_run_state_ok b ==>
    ?a. gas_variant a b /\
      (Inv A a ==> ctx_sim_fuel f D A B a b /\ Mid B b /\
        (!fuel s. run_context fuel A a = Abort Revert_abort s /\
                  s.vs_returndata = [] ==>
          ?t. run_context (f fuel) B b = Abort Revert_abort t /\
              t.vs_returndata = []))) /\
  (!c. o1_run_state_ok c ==>
    ?b. gas_variant b c /\
      (Mid B b ==> ctx_sim_fuel g D B C b c /\ Post C c /\
        (!fuel s. run_context fuel B b = Abort Revert_abort s /\
                  s.vs_returndata = [] ==>
          ?t. run_context (g fuel) C c = Abort Revert_abort t /\
              t.vs_returndata = []))) /\
  o1_run_state_ok c ==>
  ?a. gas_variant a c /\
    (Inv A a ==> ctx_sim_fuel (g o f) D A C a c /\ Post C c /\
      (!fuel s. run_context fuel A a = Abort Revert_abort s /\
                s.vs_returndata = [] ==>
        ?t. run_context ((g o f) fuel) C c = Abort Revert_abort t /\
            t.vs_returndata = []))
Proof
  strip_tac >>
  qpat_x_assum `!c. _` (qspec_then `c` mp_tac) >>
  simp[] >> strip_tac >>
  `o1_run_state_ok b` by metis_tac[gas_variant_run_state_ok] >>
  qpat_x_assum `!b. _` (qspec_then `b` mp_tac) >>
  simp[] >> strip_tac >>
  qexists_tac `a` >> conj_tac
  >- metis_tac[gas_variant_trans] >>
  strip_tac >>
  `ctx_sim_fuel f D A B a b /\ Mid B b` by metis_tac[] >>
  `ctx_sim_fuel g D B C b c /\ Post C c` by metis_tac[] >>
  conj_tac >- metis_tac[ctx_sim_fuel_trans] >>
  simp[] >> metis_tac[]
QED

Theorem ctx_sim_run_context_eq:
  ctx_sim_fuel f D C1 C2 s s /\
  (!fuel. run_context fuel C2 s = run_context fuel C3 s)
  ==> ctx_sim_fuel f D C1 C3 s s
Proof
  rw[ctx_sim_fuel_def] >> metis_tac[]
QED

(* Every pass of the walk before CFGNormalization keeps the fuel. *)
Theorem pass_fuel_walk_I:
  n < 8 ==> pass_fuel (EL n o1_fn_passes) C = I
Proof
  strip_tac >>
  `n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7` by
    decide_tac >>
  gvs[o1_fn_passes_def, pass_fuel_def]
QED

(* ===== The raw memory fact ignores the context ===== *)

(* raw_mem_ok is not range-wise (its revert-forward exemption reads the
   current block), but it does not read the context. *)
Theorem raw_mem_ok_ctx_free:
  raw_mem_ok ctx fn inst s ==> raw_mem_ok ctx' fn inst s
Proof
  simp[raw_mem_ok_def]
QED

Theorem dload_offset_ok_ctx_free:
  dload_offset_ok ctx fn inst s ==> dload_offset_ok ctx' fn inst s
Proof
  simp[lowerDloadDefsTheory.dload_offset_ok_def]
QED

(* Pruning drops functions, so it keeps the DLOAD headroom bound and
   adds no DALLOCA. *)
Theorem ctx_dload_count_prune:
  ctx_dload_count (prune_unit_fcg_unreachable unit fcg).cu_context <=
  ctx_dload_count unit.cu_context
Proof
  simp[prune_unit_fcg_unreachable_def,
       lowerDloadDefsTheory.ctx_dload_count_def] >>
  qspec_tac (`unit.cu_context.ctx_functions`, `fns`) >>
  Induct >> rw[]
QED

Theorem dload_headroom_ok_prune:
  dload_headroom_ok unit.cu_context fn inst s ==>
  dload_headroom_ok (prune_unit_fcg_unreachable unit fcg).cu_context fn inst s
Proof
  simp[lowerDloadDefsTheory.dload_headroom_ok_def] >>
  mp_tac ctx_dload_count_prune >>
  simp[prune_unit_fcg_unreachable_def, listTheory.EXISTS_MEM,
       listTheory.MEM_FILTER, PULL_EXISTS] >>
  rpt strip_tac >> res_tac >> decide_tac
QED

Theorem o1_run_contracts:
  k < LENGTH o1_fn_passes ==> o1_run_contract_gas rp D fmp k
Proof
  strip_tac >>
  Cases_on `k = 3` >- gvs[o1_contract_fmp_lowering] >>
  `o1_run_contract rp D k \/ o1_run_contract_gas rp D fmp k` suffices_by
    (rw[] >> gvs[o1_run_contract_def, o1_run_contract_gas_def] >>
     metis_tac[o1_stage_contract_imp_gas]) >>
  fs[o1_fn_passes_def] >>
  `k = 0 \/ k = 1 \/ k = 2 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/
   k = 8` by decide_tac >>
  gvs[o1_contract_make_ssa_1, o1_contract_lower_dload,
      o1_contract_concretize_mem_loc, o1_contract_make_ssa_2,
      o1_contract_simplify_cfg, o1_contract_sue,
      o1_contract_cfg_normalization] >>
  disj2_tac >> mp_tac (Q.INST [`rpolicy` |-> `rp`] o1_contract_dft) >>
  simp[]
QED

Theorem o1_run_contracts_all_dead[local]:
  k < LENGTH o1_fn_passes /\
  ctx_pass_stage rp (EL k o1_fn_passes) (o1_walk_view rp k) C C' /\
  o1_ctx_shape C /\ o1_pre k C C' /\ o1_run_state_ok vo ==>
  ?vi. fmp_variant (if k = 3 then SOME fmp else NONE) vi vo /\
    !D. dead_wf D ==>
      (o1_inv D k C vi /\
       fmp_variant_room (if k = 3 then SOME fmp else NONE) C' vo ==>
       ctx_sim D C C' vi vo /\ o1_inv D (SUC k) C' vo)
Proof
  strip_tac >>
  Cases_on `k = 3`
  >- (gvs[] >>
      qexists_tac `vo with <| vs_fmp := fmp; vs_initial_fmp := fmp |>` >>
      simp[fmp_variant_def] >> conj_tac
      >- simp[raw_variant_def, gas_variant_def,
              venom_state_component_equality] >> rpt strip_tac >>
      (mp_tac (Q.INST [`rpolicy` |-> `rp`, `vs'` |-> `vo`]
         o1ContractFmpLoweringTheory.o1_static_stage_fmp_lowering_fixed) >>
       (impl_tac >- fs[o1_run_state_ok_def, o1_fn_passes_def]) >>
       strip_tac >> fs[] >> metis_tac[ctx_sim_fuel_imp_ctx_sim])) >>
  Cases_on `k = 2`
  >- (gvs[] >> qexists_tac `vo` >>
      simp[fmp_variant_def, gas_variant_refl] >> rpt strip_tac >>
      (mp_tac (Q.INST [`rpolicy` |-> `rp`]
         (Q.SPECL [`C`, `C'`, `vo`]
           o1ContractConcretizeTheory.o1_static_stage_concretize_mem_loc_headroom)) >>
       (impl_tac >- fs[o1_run_state_ok_def]) >>
       strip_tac >> fs[] >> metis_tac[ctx_sim_fuel_imp_ctx_sim])) >>
  Cases_on `k = 7`
  >- (gvs[o1_inv_def, fmp_variant_def] >>
      irule (SIMP_RULE (srw_ss()) [fmp_variant_def]
        (Q.INST [`fo` |-> `NONE`] o1_stage_contract_gas_all_dead)) >>
      mp_tac (Q.INST [`rpolicy` |-> `rp`,
        `D` |-> `<| d_stor := K (K {}); d_trans := K (K {});
                    d_imm := K {}; d_ret := K {} |>`] o1_contract_dft) >>
      simp[o1_run_contract_gas_def, o1_inv_def] >> metis_tac[]) >>
  qexists_tac `vo` >> simp[fmp_variant_def, gas_variant_refl] >>
  `!D. o1_run_contract rp D k` by
    (gen_tac >> fs[o1_fn_passes_def] >>
     `k = 0 \/ k = 1 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 8`
       by decide_tac >>
     gvs[o1_contract_make_ssa_1, o1_contract_lower_dload,
         o1_contract_make_ssa_2, o1_contract_simplify_cfg, o1_contract_sue,
         o1_contract_cfg_normalization]) >>
  gvs[o1_run_contract_def, o1_stage_contract_def] >>
  metis_tac[ctx_sim_fuel_imp_ctx_sim]
QED

(* ===== Source shape ===== *)

Theorem raw_opcode_ok_not_raw_fmp[local]:
  raw_opcode_ok op /\ op <> DALLOCA ==> ~is_raw_fmp_opcode op
Proof
  Cases_on `op` >> simp[raw_opcode_ok_def, is_raw_fmp_opcode_def]
QED

(* The source's only FMP operations are its DALLOCAs. *)
Theorem source_no_raw_fmp_ops:
  o1_source_unit_ok u /\ ~ctx_has_dalloca u.cu_context /\
  MEM fn u.cu_context.ctx_functions ==>
  no_raw_fmp_ops fn
Proof
  rw[o1_source_unit_ok_def, ctx_has_dalloca_def, no_raw_fmp_ops_def,
     EVERY_MEM, EXISTS_MEM] >>
  metis_tac[raw_opcode_ok_not_raw_fmp]
QED

Theorem source_pre_fmp_ops:
  o1_source_unit_ok u /\ MEM fn u.cu_context.ctx_functions ==>
  pre_fmp_ops fn
Proof
  rw[o1_source_unit_ok_def, pre_fmp_ops_def, EVERY_MEM] >>
  `raw_opcode_ok inst.inst_opcode` by metis_tac[] >>
  Cases_on `inst.inst_opcode` >> fs[raw_opcode_ok_def, pre_fmp_opcode_def]
QED

Theorem source_fmp_free:
  o1_source_unit_ok unit /\ unit_fmp_unsealed unit ==>
  fmp_free_ctx unit.cu_context
Proof
  rw[fmp_free_ctx_def, unit_fmp_unsealed_def, EVERY_MEM] >>
  metis_tac[source_pre_fmp_ops]
QED

Theorem fmp_free_ctx_prune:
  fmp_free_ctx unit.cu_context ==>
  fmp_free_ctx (prune_unit_fcg_unreachable unit fcg).cu_context
Proof
  rw[fmp_free_ctx_def, prune_unit_fcg_unreachable_def] >>
  irule EVERY_FILTER_IMP >> simp[]
QED

Theorem o1_source_unit_ok_ctx_shape:
  unit_wf unit /\ o1_source_unit_ok unit /\ unit_entry_no_params unit ==>
  o1_ctx_shape unit.cu_context
Proof
  strip_tac >>
  drule_all o1_source_unit_label_refs_no_phi >> strip_tac >>
  simp[o1_ctx_shape_def] >> conj_tac
  >- gvs[unit_wf_def, venom_wf_def] >>
  conj_tac
  >- gvs[unit_wf_def, venom_wf_def] >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all source_member_shape >> strip_tac >>
  simp[o1_fn_shape_def] >> rpt conj_tac
  >- gvs[unit_label_refs_ok_def, EVERY_MEM]
  >- (rpt gen_tac >> strip_tac >>
      gvs[o1_source_unit_ok_def, EVERY_MEM] >> metis_tac[])
  >- metis_tac[source_entry_shape]
  >> strip_tac >> drule_all source_internal_shape >> simp[]
QED

(* The pre-walk's input invariant: the source has no PHI. *)
Theorem o1_source_pre_walk_inv:
  o1_source_unit_ok unit /\ unit_defs_reach_uses unit /\
  o1_src_inv D unit.cu_context vs ==>
  o1_pre_walk_inv D unit.cu_context vs
Proof
  rw[o1_pre_walk_inv_def, o1_source_unit_ok_def, unit_defs_reach_uses_def,
     raw_opcode_ok_def] >>
  gvs[EVERY_MEM] >> metis_tac[]
QED

(* ===== One pre-walk schedule ===== *)

(* A pass mapped over every function, taking one invariant to another. *)
Theorem o1_mapped_pass_sim:
  o1_step_contract rpolicy pass /\
  (!view. o1_stage_contract rpolicy D pass view no_pre stage_inv stage_inv') /\
  run_mapped_functions rpolicy pass unit s = SOME (unit', s') /\
  o1_ctx_shape unit.cu_context /\
  ALL_DISTINCT (unit_label_namespace unit) /\ ir_supply_inst_ok s ==>
  o1_ctx_shape unit'.cu_context /\ unit_labels_wf unit' /\
  ir_supply_inst_ok s' /\
  unit'.cu_context.ctx_entry = unit.cu_context.ctx_entry /\
  unit'.cu_context.ctx_global_reserved = unit.cu_context.ctx_global_reserved /\
  ctx_fn_names unit'.cu_context = ctx_fn_names unit.cu_context /\
  !vs. dead_wf D /\ o1_run_state_ok vs /\ stage_inv unit.cu_context vs ==>
       ctx_sim_fuel (pass_fuel pass unit'.cu_context) D
         unit.cu_context unit'.cu_context vs vs /\
       stage_inv' unit'.cu_context vs
Proof
  strip_tac >> drule_all mapped_pass_stage >> strip_tac >>
  simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `any_view` mp_tac) >>
  simp[o1_stage_contract_def, no_pre_def] >>
  disch_then drule_all >> simp[]
QED

Theorem o1_pre_walk_sim:
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit s =
    SOME (unit', s') /\
  o1_ctx_shape unit.cu_context /\
  ALL_DISTINCT (unit_label_namespace unit) /\ ir_supply_inst_ok s ==>
  o1_ctx_shape unit'.cu_context /\ unit_labels_wf unit' /\
  ir_supply_inst_ok s' /\
  unit'.cu_context.ctx_entry = unit.cu_context.ctx_entry /\
  unit'.cu_context.ctx_global_reserved = unit.cu_context.ctx_global_reserved /\
  ctx_fn_names unit'.cu_context = ctx_fn_names unit.cu_context /\
  !D vs. dead_wf D /\ o1_run_state_ok vs /\ o1_pre_walk_inv D unit.cu_context vs ==>
         ctx_sim_fuel I D unit.cu_context unit'.cu_context vs vs /\
         o1_walk_src_inv D unit'.cu_context vs
Proof
  strip_tac >> drule o1_pre_walk_runs >> strip_tac >>
  `!D. o1_ctx_shape mid.cu_context /\ unit_labels_wf mid /\
       ir_supply_inst_ok t /\
       mid.cu_context.ctx_entry = unit.cu_context.ctx_entry /\
       mid.cu_context.ctx_global_reserved =
         unit.cu_context.ctx_global_reserved /\
       ctx_fn_names mid.cu_context = ctx_fn_names unit.cu_context /\
       !vs. dead_wf D /\ o1_run_state_ok vs /\
            o1_pre_walk_inv D unit.cu_context vs ==>
         ctx_sim_fuel (pass_fuel (CFP_Simple VP_SimplifyCFG) mid.cu_context) D
           unit.cu_context mid.cu_context vs vs /\
         o1_walk_src_inv D mid.cu_context vs` by
    (gen_tac >> irule o1_mapped_pass_sim >>
     metis_tac[o1_contract_simplify_cfg_pre_walk]) >>
  first_assum (strip_assume_tac o Q.SPEC `ARB`) >>
  drule unit_labels_wf_namespace >> strip_tac >>
  `!D. o1_ctx_shape unit'.cu_context /\ unit_labels_wf unit' /\
       ir_supply_inst_ok s' /\
       unit'.cu_context.ctx_entry = mid.cu_context.ctx_entry /\
       unit'.cu_context.ctx_global_reserved =
         mid.cu_context.ctx_global_reserved /\
       ctx_fn_names unit'.cu_context = ctx_fn_names mid.cu_context /\
       !vs. dead_wf D /\ o1_run_state_ok vs /\
            o1_walk_src_inv D mid.cu_context vs ==>
         ctx_sim_fuel (pass_fuel (CFP_Simple VP_DretDesugar) unit'.cu_context) D
           mid.cu_context unit'.cu_context vs vs /\
         o1_walk_src_inv D unit'.cu_context vs` by
    (gen_tac >> irule o1_mapped_pass_sim >>
     metis_tac[o1_contract_dret_desugar_pre_walk]) >>
  first_assum (strip_assume_tac o Q.SPEC `ARB`) >>
  fs[pass_fuel_def] >> rpt gen_tac >> strip_tac >>
  `ctx_sim_fuel I D unit.cu_context mid.cu_context vs vs /\
   o1_walk_src_inv D mid.cu_context vs` by metis_tac[] >>
  `ctx_sim_fuel I D mid.cu_context unit'.cu_context vs vs /\
   o1_walk_src_inv D unit'.cu_context vs` by metis_tac[] >>
  `ctx_sim_fuel (I o I) D unit.cu_context unit'.cu_context vs vs` by
    (irule ctx_sim_fuel_trans >> metis_tac[]) >>
  fs[combinTheory.I_o_ID]
QED

(* A per-function fact that a pass's runs keep holds of every function
   after a stage of it. *)
Theorem ctx_pass_stage_every:
  ctx_pass_stage rpolicy pass view C C' /\
  (!observed s f out.
     fn_pass_step rpolicy pass observed s f out /\ P f ==>
     P out.fpo_function) /\
  EVERY P C.ctx_functions ==>
  EVERY P C'.ctx_functions
Proof
  rw[ctx_pass_stage_def, EVERY_EL, LIST_REL_EL_EQN] >>
  `n < LENGTH C.ctx_functions` by gvs[] >>
  qpat_x_assum `!n. n < _ ==> ?observed s out. _`
    (qspec_then `n` strip_assume_tac) >>
  gvs[] >> metis_tac[]
QED

(* The walk's input is at row 0: SimplifyCFG's pre-walk run makes every
   function a MakeSSA input (the source has no PHI and definite
   assignment), both pre-walk runs keep the source's unset FMP conventions
   and, when it has no DALLOCA, its freedom from raw FMP operations, and
   DretDesugar is the identity. *)
Theorem o1_pre_walk_rows:
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit s =
    SOME (unit', s') /\
  o1_ctx_shape unit.cu_context /\
  ALL_DISTINCT (unit_label_namespace unit) /\ ir_supply_inst_ok s /\
  o1_source_unit_ok unit /\ unit_defs_reach_uses unit /\
  unit_fmp_unsealed unit ==>
  EVERY (o1_fn_row 0) unit'.cu_context.ctx_functions /\
  (~ctx_has_dalloca unit.cu_context ==>
   EVERY no_raw_fmp_ops unit'.cu_context.ctx_functions) /\
  EVERY fmp_sig_no_param unit'.cu_context.ctx_functions
Proof
  strip_tac >> drule o1_pre_walk_runs >> strip_tac >>
  mp_tac (Q.INST [`rp` |-> `rpolicy`, `pass` |-> `CFP_Simple VP_SimplifyCFG`,
                  `u` |-> `unit`, `u'` |-> `mid`, `s'` |-> `t`]
            mapped_pass_stage) >>
  impl_tac >- simp[o1_contract_simplify_cfg_pre_walk] >> strip_tac >>
  mp_tac (Q.INST [`rp` |-> `rpolicy`, `pass` |-> `CFP_Simple VP_DretDesugar`,
                  `u` |-> `mid`, `s` |-> `t`, `u'` |-> `unit'`]
            mapped_pass_stage) >>
  impl_tac
  >- simp[o1_contract_dret_desugar_pre_walk, unit_labels_wf_namespace] >>
  strip_tac >>
  `unit'.cu_context = mid.cu_context` by metis_tac[dret_desugar_stage_identity] >>
  `EVERY make_ssa_input_ok mid.cu_context.ctx_functions` by
    (`mid.cu_context.ctx_functions =
        MAP simplify_cfg_fn unit.cu_context.ctx_functions` by
       metis_tac[simplify_cfg_stage_functions] >>
     asm_rewrite_tac[EVERY_MAP] >> simp[EVERY_MEM] >> rpt strip_tac >>
     irule simplify_cfg_pre_walk_make_ssa_input_ok >>
     rpt conj_tac
     >- fs[unit_defs_reach_uses_def, EVERY_MEM]
     >- (fs[o1_source_unit_ok_def, EVERY_MEM] >> rpt strip_tac >>
         res_tac >> gvs[raw_opcode_ok_def]) >>
     qexists_tac `unit.cu_context` >> fs[o1_ctx_shape_def, EVERY_MEM]) >>
  `~ctx_has_dalloca unit.cu_context ==>
   EVERY no_raw_fmp_ops mid.cu_context.ctx_functions` by
    (strip_tac >> mp_tac (Q.INST [`C` |-> `unit.cu_context`, `C'` |-> `mid.cu_context`,
                     `pass` |-> `CFP_Simple VP_SimplifyCFG`,
                     `view` |-> `any_view`, `P` |-> `no_raw_fmp_ops`]
               ctx_pass_stage_every) >>
     impl_tac >- (
     rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- (rpt strip_tac >>
         qpat_x_assum `fn_pass_step _ _ _ _ _ _`
           (strip_assume_tac o REWRITE_RULE [fn_pass_step_def]) >>
         drule_at (Pos last) execute_configured_fn_pass_o1_suffix_no_raw_fmp_ops >>
         simp[] >> metis_tac[]) >>
     simp[EVERY_MEM] >> metis_tac[source_no_raw_fmp_ops]) >>
     simp[]) >>
  `EVERY pre_fmp_ops mid.cu_context.ctx_functions` by
    (`mid.cu_context.ctx_functions =
        MAP simplify_cfg_fn unit.cu_context.ctx_functions` by
       metis_tac[simplify_cfg_stage_functions] >>
     asm_rewrite_tac[EVERY_MAP] >> simp[EVERY_MEM] >> rpt strip_tac >>
     drule_all source_pre_fmp_ops >>
     simp[pre_fmp_ops_def, simplifyCfgDefsTheory.simplify_cfg_fn_def] >> strip_tac >>
     irule simplifyCfgInvariantTheory.simplify_cfg_fn_with_labels_opcodes >>
     fs[pre_fmp_opcode_def]) >>
  `EVERY fmp_sig_no_param mid.cu_context.ctx_functions` by
    (mp_tac (Q.INST [`C` |-> `unit.cu_context`, `C'` |-> `mid.cu_context`,
                     `pass` |-> `CFP_Simple VP_SimplifyCFG`,
                     `view` |-> `any_view`, `P` |-> `fmp_sig_no_param`]
               ctx_pass_stage_every) >>
     impl_tac >- (
     rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- (rpt strip_tac >> drule fn_pass_step_fmp_sig_no_param >>
         simp[fn_pass_tag_def] >> metis_tac[]) >>
     fs[unit_fmp_unsealed_def, EVERY_MEM, fmp_sig_no_param_def]) >>
     simp[]) >>
  fs[EVERY_MEM, o1_fn_row_def]
QED

(* ===== Pruning ===== *)

Theorem o1_ctx_shape_prune:
  fcg = fcg_analyze unit.cu_context /\ o1_ctx_shape unit.cu_context ==>
  o1_ctx_shape (prune_unit_fcg_unreachable unit fcg).cu_context /\
  (ALL_DISTINCT (unit_label_namespace unit) ==>
   ALL_DISTINCT (unit_label_namespace (prune_unit_fcg_unreachable unit fcg)))
Proof
  strip_tac >> conj_tac
  >- (simp[o1_ctx_shape_def] >> conj_tac
      >- metis_tac[ctx_wf_prune_unit_fcg_unreachable, o1_ctx_shape_wf] >>
      conj_tac
      >- (fs[o1_ctx_shape_def, ctx_inst_ids_distinct_ir_ids,
             prune_unit_fcg_unreachable_def] >>
          metis_tac[namespace_filter_distinct]) >>
      simp[EVERY_MEM] >> metis_tac[pruned_member_shape]) >>
  simp[unit_label_namespace_def, prune_unit_fcg_unreachable_def] >>
  metis_tac[namespace_filter_distinct]

QED

Theorem o1_prune_sim:
  fcg = fcg_analyze unit.cu_context /\ o1_ctx_shape unit.cu_context /\
  unit.cu_context.ctx_entry = SOME entry /\
  (!fn inst s. M unit.cu_context fn inst s ==>
               M (prune_unit_fcg_unreachable unit fcg).cu_context fn inst s) ==>
  (!fuel vs. run_context fuel unit.cu_context vs =
             run_context fuel (prune_unit_fcg_unreachable unit fcg).cu_context vs) /\
  !vs. mem_inv M unit.cu_context vs ==>
       mem_inv M (prune_unit_fcg_unreachable unit fcg).cu_context vs
Proof
  strip_tac >>
  `ctx_wf unit.cu_context /\ wf_invoke_targets unit.cu_context` by
    metis_tac[o1_ctx_shape_wf] >>
  drule_all prune_unit_ctx_agree >> strip_tac >>
  `fcg_is_reachable fcg entry` by metis_tac[fcg_analyze_entry_reachable] >>
  conj_tac
  >- (rpt gen_tac >> irule run_context_ctx_agree >>
      simp[prune_unit_fcg_unreachable_fields] >>
      qexists_tac `fcg_is_reachable fcg` >> gvs[]) >>
  rpt gen_tac >> strip_tac >> irule mem_inv_ctx_agree >>
  simp[prune_unit_fcg_unreachable_fields] >>
  qexists_tac `fcg_is_reachable fcg` >>
  qexists_tac `unit.cu_context` >>
  gvs[] >> metis_tac[]
QED

(* Pruning keeps the source invariant: the pruned context's functions
   are among the source's, and its reachable frames are the source's. *)
Theorem o1_src_inv_prune:
  fcg = fcg_analyze unit.cu_context /\ o1_ctx_shape unit.cu_context /\
  unit.cu_context.ctx_entry = SOME entry /\ o1_src_inv D unit.cu_context vs ==>
  o1_src_inv D (prune_unit_fcg_unreachable unit fcg).cu_context vs
Proof
  strip_tac >>
  `ctx_wf unit.cu_context /\ wf_invoke_targets unit.cu_context` by
    metis_tac[o1_ctx_shape_wf] >>
  drule_all prune_unit_ctx_agree >> strip_tac >>
  `fcg_is_reachable fcg entry` by metis_tac[fcg_analyze_entry_reachable] >>
  `!fn. MEM fn (prune_unit_fcg_unreachable unit fcg).cu_context.ctx_functions ==>
        MEM fn unit.cu_context.ctx_functions` by
    simp[MEM_prune_unit_fcg_unreachable_functions] >>
  `mem_inv raw_mem_ok (prune_unit_fcg_unreachable unit fcg).cu_context vs` by
    (mp_tac (Q.INST [`M` |-> `raw_mem_ok`] o1_prune_sim) >>
     impl_tac >- (fs[] >> metis_tac[raw_mem_ok_ctx_free]) >>
     strip_tac >> pop_assum irule >> fs[o1_src_inv_def]) >>
  `mem_inv dload_offset_ok (prune_unit_fcg_unreachable unit fcg).cu_context vs` by
    (mp_tac (Q.INST [`M` |-> `dload_offset_ok`] o1_prune_sim) >>
     impl_tac >- (fs[] >> metis_tac[dload_offset_ok_ctx_free]) >>
     strip_tac >> pop_assum irule >> fs[o1_src_inv_def]) >>
  `mem_inv dload_headroom_ok (prune_unit_fcg_unreachable unit fcg).cu_context vs` by
    (mp_tac (Q.INST [`M` |-> `dload_headroom_ok`] o1_prune_sim) >>
     impl_tac >- (fs[] >> metis_tac[dload_headroom_ok_prune]) >>
     strip_tac >> pop_assum irule >> fs[o1_src_inv_def]) >>
  qpat_x_assum `fcg = _` kall_tac >>
  fs[o1_src_inv_def] >> rpt conj_tac
  >- fs[prune_unit_fcg_unreachable_fields]
  >- fs[EVERY_MEM]
  >- (qexists_tac `lo` >>
      simp[fixed_region_reserved_def, prune_unit_fcg_unreachable_fields] >>
      conj_tac >- fs[fixed_region_reserved_def] >>
      irule ptr_discipline_ctx_agree >>
      simp[prune_unit_fcg_unreachable_fields] >>
      qexistsl_tac [`fcg_is_reachable fcg`, `unit.cu_context`] >> gvs[])
  >- (irule taint_within_ctx_agree >>
      simp[prune_unit_fcg_unreachable_fields] >>
      qexistsl_tac [`fcg_is_reachable fcg`, `unit.cu_context`] >> gvs[])
  >> irule fmp_free_ctx_prune >> fs[]
QED

(* ===== The walk ===== *)

(* Pruning keeps a fact of every function. *)
Theorem o1_prune_every:
  EVERY P unit.cu_context.ctx_functions ==>
  EVERY P (prune_unit_fcg_unreachable unit fcg).cu_context.ctx_functions
Proof
  simp[prune_unit_fcg_unreachable_def, EVERY_FILTER_IMP]
QED

Theorem o1_walk_callee_first:
  fcg = fcg_analyze unit.cu_context /\ o1_ctx_shape unit.cu_context /\
  unit.cu_context.ctx_entry = SOME entry /\
  reachable_fcg_acyclic unit.cu_context fcg ==>
  ALL_DISTINCT (fcg_postorder fcg entry) /\
  (!n. MEM n (fcg_postorder fcg entry) <=>
       MEM n (ctx_fn_names (prune_unit_fcg_unreachable unit fcg).cu_context)) /\
  callee_first (fcg_postorder fcg entry)
    (prune_unit_fcg_unreachable unit fcg).cu_context.ctx_functions
Proof
  strip_tac >>
  `ctx_wf unit.cu_context /\ wf_invoke_targets unit.cu_context` by
    metis_tac[o1_ctx_shape_wf] >>
  conj_tac >- simp[fcg_postorder_all_distinct] >>
  conj_tac >- metis_tac[postorder_pruned_names] >>
  simp[callee_first_def, MEM_prune_unit_fcg_unreachable_functions] >>
  rpt gen_tac >> strip_tac >>
  drule_all member_invoke_direct_call >> strip_tac >>
  gvs[] >> simp[list_precedes_iff] >>
  metis_tac[fcg_postorder_callee_before_caller]
QED

Theorem o1_deterministic_row_revert_empty[local]:
  k < LENGTH o1_fn_passes /\ k <> 3 /\ k <> 7 /\
  ctx_pass_stage rp (EL k o1_fn_passes) (o1_walk_view rp k) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row k) C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\ o1_inv D k C vs /\
  (k = 2 ==> fmp_variant_room NONE C' vs) /\
  run_context fuel C vs = Abort Revert_abort s /\ s.vs_returndata = [] ==>
  ?t. run_context (pass_fuel (EL k o1_fn_passes) C' fuel) C' vs =
        Abort Revert_abort t /\ t.vs_returndata = []
Proof
  strip_tac >>
  `k = 0 \/ k = 1 \/ k = 2 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 8` by
    (fs[o1_fn_passes_def] >> decide_tac) >>
  gvs[o1_fn_passes_def, pass_fuel_def]
  >- (irule make_ssa_stage_revert_empty >>
      gvs[o1_inv_def, o1_walk_src_inv_def, o1_run_state_ok_def,
          o1_initial_state_ok_def] >> metis_tac[])
  >- (irule lower_dload_stage_revert_empty >>
      gvs[o1_inv_def] >> metis_tac[])
  >- (gvs[o1_inv_def, o1_src_inv_def] >>
      `ctx_inst_ids_distinct C` by fs[o1_ctx_shape_def] >>
      `EVERY all_reachable C.ctx_functions /\
       EVERY fn_defs_reach_uses C.ctx_functions` by
        fs[EVERY_MEM, make_ssa_input_ok_def] >>
      drule_all concretizeStageShapeTheory.concretize_stage_shape >> strip_tac >>
      fs[fmp_variant_room_def] >>
      metis_tac[concretize_stage_revert_empty])
  >- (irule make_ssa_stage_revert_empty >>
      gvs[o1_inv_def, o1_run_state_ok_def, o1_initial_state_ok_def] >> metis_tac[])
  >- (`EVERY simplify_cfg_fn_ok C.ctx_functions` by
        (gvs[o1_inv_def, o1_ctx_shape_def, o1_ssa_inv_def, EVERY_MEM] >>
         rpt strip_tac >> irule simplify_cfg_fn_ok_ssa >>
         metis_tac[o1_fn_shape_def]) >>
      metis_tac[simplify_cfg_stage_revert_empty])
  >- (irule sue_stage_revert_empty >>
      gvs[o1_inv_def, o1_ssa_inv_def, o1_run_state_ok_def,
          o1_initial_state_ok_def] >> metis_tac[])
  >> irule cfg_norm_stage_revert_empty >>
     gvs[o1_inv_def, o1_ssa_inv_def, o1_run_state_ok_def,
         o1_initial_state_ok_def] >> metis_tac[]
QED

Theorem o1_row_sim_revert_empty[local]:
  k < LENGTH o1_fn_passes /\
  ctx_pass_stage rp (EL k o1_fn_passes) (o1_walk_view rp k) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row k) C.ctx_functions /\
  EVERY (o1_fn_row (SUC k)) C'.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vo ==>
  ?vi. fmp_variant (if k = 3 then SOME fmp else NONE) vi vo /\
    (o1_inv D k C vi /\
     fmp_variant_room (if k = 3 then SOME fmp else NONE) C' vo ==>
      ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) C') D C C' vi vo /\
      o1_inv D (SUC k) C' vo /\
      (!fuel s. run_context fuel C vi = Abort Revert_abort s /\
                s.vs_returndata = [] ==>
        ?t. run_context (pass_fuel (EL k o1_fn_passes) C' fuel) C' vo =
              Abort Revert_abort t /\ t.vs_returndata = []))
Proof
  strip_tac >> Cases_on `k = 3`
  >- (gvs[] >>
      qexists_tac `vo with <| vs_fmp := fmp; vs_initial_fmp := fmp |>` >>
      simp[fmp_variant_def] >> conj_tac
      >- simp[raw_variant_def, gas_variant_def,
              venom_state_component_equality] >> strip_tac >>
      mp_tac (Q.INST [`rpolicy` |-> `rp`, `vs'` |-> `vo`]
        o1_static_stage_fmp_lowering_fixed) >>
      (impl_tac >- fs[o1_run_state_ok_def, o1_pre_def, o1_fn_passes_def]) >>
      strip_tac >> fs[o1_fn_passes_def, pass_fuel_def] >>
      rpt strip_tac >> irule fmp_lowering_stage_revert_empty >>
      fs[o1_run_state_ok_def, o1_pre_def, o1_fn_passes_def] >> metis_tac[]) >>
  Cases_on `k = 7`
  >- (gvs[o1_fn_passes_def, pass_fuel_def] >>
      Cases_on `EVERY wf_ssa C.ctx_functions`
      >- (`o1_pre 7 C C'` by simp[o1_pre_def] >>
          drule_all dft_stage_fn_rel >> strip_tac >>
          drule ctx_pass_stage_dft >> strip_tac >>
          `ctx_labels_bound C vo.vs_labels` by
            (irule dft_ctx_labels_bound >> gvs[o1_run_state_ok_def]) >>
          drule_all dft_ctx_sim_gas_revert_empty >>
          disch_then (qspec_then `D` strip_assume_tac) >>
          `EVERY wf_ssa C'.ctx_functions` by metis_tac[dft_stage_wf_ssa] >>
          qexists_tac `vs` >>
          simp[fmp_variant_def, o1_inv_def, o1_ssa_inv_def]) >>
      qexists_tac `vo` >>
      simp[fmp_variant_def, gas_variant_refl, o1_inv_def, o1_ssa_inv_def]) >>
  qexists_tac `vo` >> simp[fmp_variant_def, gas_variant_refl] >> strip_tac >>
  Cases_on `k = 2`
  >- (gvs[] >>
      mp_tac (Q.INST [`rpolicy` |-> `rp`]
        (Q.SPECL [`C`, `C'`, `vo`]
          o1ContractConcretizeTheory.o1_static_stage_concretize_mem_loc_headroom)) >>
      (impl_tac >- fs[o1_run_state_ok_def, o1_pre_def]) >>
      strip_tac >> fs[] >> rpt strip_tac >>
      irule (Q.INST [`D` |-> `D`, `rp` |-> `rp`]
        o1_deterministic_row_revert_empty) >>
      fs[o1_fn_passes_def] >> metis_tac[]) >>
  `o1_run_contract rp D k` by
    (`k = 0 \/ k = 1 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 8` by
       (fs[o1_fn_passes_def] >> decide_tac) >>
     gvs[o1_contract_make_ssa_1, o1_contract_lower_dload,
         o1_contract_make_ssa_2, o1_contract_simplify_cfg, o1_contract_sue,
         o1_contract_cfg_normalization]) >>
  `ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) C') D C C' vo vo /\
   o1_inv D (SUC k) C' vo` by
    (gvs[o1_run_contract_def, o1_stage_contract_def, o1_pre_def] >> metis_tac[]) >>
  simp[] >> rpt strip_tac >> irule o1_deterministic_row_revert_empty >>
  metis_tac[]
QED

(* The nine stage contexts of the walk, composed. *)


(* The nine stage contexts of the walk, composed. *)
Theorem gas_raw_variant_trans:
  gas_variant s1 s2 /\ raw_variant fmp s2 s3 ==> raw_variant fmp s1 s3
Proof
  rw[raw_variant_def] >> metis_tac[gas_variant_trans]
QED

Theorem raw_gas_variant_trans:
  raw_variant fmp s1 s2 /\ gas_variant s2 s3 ==> raw_variant fmp s1 s3
Proof
  rw[raw_variant_def, gas_variant_def] >>
  gvs[venomStateTheory.venom_state_component_equality]
QED

Theorem raw_variant_run_state_ok:
  raw_variant fmp vs_in vs_out /\ o1_run_state_ok vs_out ==>
  o1_run_state_ok vs_in
Proof
  rw[raw_variant_def] >> drule gas_variant_run_state_ok >>
  disch_then irule >>
  gvs[o1_run_state_ok_def, o1_initial_state_ok_def, lowerDloadDefsTheory.code_layout_valid_def]
QED

Theorem gas_variant_initial_fmp:
  gas_variant s s' ==> s'.vs_initial_fmp = s.vs_initial_fmp
Proof
  rw[gas_variant_def] >> pop_assum SUBST1_TAC >> simp[]
QED

(* Consecutive gas-form stage contracts compose. *)
Theorem gas_stages_compose[local]:
  !n. dead_wf D /\ m < n /\ n <= LENGTH o1_fn_passes /\
  (!k vo. m <= k /\ k < n /\ o1_run_state_ok vo ==>
     ?vi. gas_variant vi vo /\
       (Inv k (stage k) vi ==>
        ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) (stage (SUC k))) D
          (stage k) (stage (SUC k)) vi vo /\
        Inv (SUC k) (stage (SUC k)) vo)) ==>
  !vo. o1_run_state_ok vo ==>
    ?vi. gas_variant vi vo /\
      (Inv m (stage m) vi ==>
       ctx_sim_fuel (pass_fuel (EL (PRE n) o1_fn_passes) (stage n)) D
         (stage m) (stage n) vi vo /\ Inv n (stage n) vo)
Proof
  Induct >> rpt strip_tac >- fs[] >>
  Cases_on `m = n` >- (gvs[] >> first_x_assum irule >> simp[]) >>
  qpat_x_assum `dead_wf D /\ m < n /\ _ ==> _` mp_tac >> impl_tac
  >- (simp[] >> rpt strip_tac >> first_x_assum irule >> simp[]) >>
  strip_tac >>
  `pass_fuel (EL (PRE n) o1_fn_passes) (stage n) = I` by
    (irule pass_fuel_walk_I >> fs[o1_fn_passes_def] >> Cases_on `n` >> fs[]) >>
  REWRITE_TAC [prim_recTheory.PRE] >>
  `pass_fuel (EL n o1_fn_passes) (stage (SUC n)) =
   pass_fuel (EL n o1_fn_passes) (stage (SUC n)) o I` by
    simp[combinTheory.I_o_ID] >>
  pop_assum SUBST1_TAC >>
  irule guarded_ctx_sim_trans >> simp[] >>
  qexistsl_tac [`stage n`, `Inv n`] >> simp[] >>
  rpt strip_tac >> fs[] >> first_x_assum irule >> simp[]
QED

Theorem gas_stages_compose_revert_empty[local]:
  !n. dead_wf D /\ m < n /\ n <= LENGTH o1_fn_passes /\
  (!k vo. m <= k /\ k < n /\ o1_run_state_ok vo ==>
     ?vi. gas_variant vi vo /\
       (Inv k (stage k) vi ==>
        ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) (stage (SUC k))) D
          (stage k) (stage (SUC k)) vi vo /\
        Inv (SUC k) (stage (SUC k)) vo /\
        (!fuel s. run_context fuel (stage k) vi = Abort Revert_abort s /\
                  s.vs_returndata = [] ==>
          ?t. run_context (pass_fuel (EL k o1_fn_passes) (stage (SUC k)) fuel)
                (stage (SUC k)) vo = Abort Revert_abort t /\
              t.vs_returndata = []))) ==>
  !vo. o1_run_state_ok vo ==>
    ?vi. gas_variant vi vo /\
      (Inv m (stage m) vi ==>
       ctx_sim_fuel (pass_fuel (EL (PRE n) o1_fn_passes) (stage n)) D
         (stage m) (stage n) vi vo /\ Inv n (stage n) vo /\
       (!fuel s. run_context fuel (stage m) vi = Abort Revert_abort s /\
                 s.vs_returndata = [] ==>
         ?t. run_context (pass_fuel (EL (PRE n) o1_fn_passes) (stage n) fuel)
               (stage n) vo = Abort Revert_abort t /\ t.vs_returndata = []))
Proof
  Induct >> rpt strip_tac >- fs[] >>
  Cases_on `m = n` >- (gvs[] >> first_x_assum irule >> simp[]) >>
  qpat_x_assum `dead_wf D /\ m < n /\ _ ==> _` mp_tac >> impl_tac
  >- (simp[] >> rpt strip_tac >> first_x_assum irule >> simp[]) >>
  strip_tac >>
  `pass_fuel (EL (PRE n) o1_fn_passes) (stage n) = I` by
    (irule pass_fuel_walk_I >> fs[o1_fn_passes_def] >> Cases_on `n` >> fs[]) >>
  REWRITE_TAC [prim_recTheory.PRE] >>
  `pass_fuel (EL n o1_fn_passes) (stage (SUC n)) =
   pass_fuel (EL n o1_fn_passes) (stage (SUC n)) o I` by
    simp[combinTheory.I_o_ID] >>
  pop_assum SUBST1_TAC >>
  irule guarded_ctx_sim_revert_empty_trans >> simp[] >>
  qexistsl_tac [`stage n`, `Inv n`] >> simp[] >>
  rpt strip_tac >> fs[] >> first_x_assum irule >> simp[]
QED

(* The walk passes from FmpLowering on keep the static layout. *)
Theorem o1_walk_stages_max_live_eom:
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) ==>
  !j. 3 + j <= LENGTH o1_fn_passes ==>
      max_live_eom (stage (3 + j)) = max_live_eom (stage 3)
Proof
  strip_tac >> Induct >> rw[] >>
  `3 + j < LENGTH o1_fn_passes` by simp[] >>
  first_x_assum drule >> strip_tac >>
  drule ctx_pass_stage_max_live_eom >> impl_tac
  >- (fs[o1_fn_passes_def] >>
      `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5` by decide_tac >>
      gvs[fn_pass_tag_def, fn_pass_static_layout_effect_def]) >>
  gvs[arithmeticTheory.ADD_CLAUSES]
QED

(* The nine stage contexts of the walk, composed.  FmpLowering's run
   (stage 3) runs its input at fmp; the others vary only the GAS oracle. *)
Theorem o1_walk_stages_sim:
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  dead_wf D /\ o1_run_state_ok vs_out ==>
  ?vs_in. raw_variant fmp vs_in vs_out /\
    (o1_inv D 0 (stage 0) vs_in /\
     fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs_out ==>
     ctx_sim_fuel (cfg_norm_fuel (stage (LENGTH o1_fn_passes))) D (stage 0) (stage (LENGTH o1_fn_passes)) vs_in vs_out /\
     o1_inv D (LENGTH o1_fn_passes) (stage (LENGTH o1_fn_passes)) vs_out)
Proof
  strip_tac >>
  drule o1_walk_stages_max_live_eom >> strip_tac >>
  `!k vs. k < LENGTH o1_fn_passes /\ o1_run_state_ok vs ==>
    ?vi. fmp_variant (if k = 3 then SOME fmp else NONE) vi vs /\
      (o1_inv D k (stage k) vi /\
       fmp_variant_room (if k = 3 then SOME fmp else NONE)
         (stage (SUC k)) vs ==>
       ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) (stage (SUC k))) D (stage k) (stage (SUC k)) vi vs /\
       o1_inv D (SUC k) (stage (SUC k)) vs)` by
    (rpt gen_tac >> strip_tac >>
     `o1_run_contract_gas rpolicy D fmp k` by simp[o1_run_contracts] >>
     fs[o1_run_contract_gas_def, o1_stage_contract_gas_def, o1_pre_def] >>
     `k <= LENGTH o1_fn_passes /\ SUC k <= LENGTH o1_fn_passes` by simp[] >>
     `EVERY (o1_fn_row k) (stage k).ctx_functions /\
      EVERY (o1_fn_row (SUC k)) (stage (SUC k)).ctx_functions` by simp[] >>
     first_x_assum (qspecl_then [`stage k`, `stage (SUC k)`, `vs`] mp_tac) >>
     simp[]) >>
  (* MakeSSA's and LowerDload's runs (k < 2) keep their input state: their
     plain contracts need no headroom. *)
  `!k vs. k < 2 /\ o1_run_state_ok vs /\ o1_inv D k (stage k) vs ==>
     ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) (stage (SUC k))) D (stage k) (stage (SUC k)) vs vs /\
     o1_inv D (SUC k) (stage (SUC k)) vs` by
    (rpt gen_tac >> strip_tac >>
     `o1_run_contract rpolicy D k` by
       (`k = 0 \/ k = 1` by decide_tac >> pop_assum strip_assume_tac >>
        gvs[o1_contract_make_ssa_1, o1_contract_lower_dload]) >>
     fs[o1_run_contract_def, o1_stage_contract_def, o1_pre_def] >>
     `k < LENGTH o1_fn_passes /\ SUC k <= LENGTH o1_fn_passes` by
       simp[o1_fn_passes_def] >>
     `EVERY (o1_fn_row k) (stage k).ctx_functions /\
      EVERY (o1_fn_row (SUC k)) (stage (SUC k)).ctx_functions` by simp[] >>
     first_x_assum (qspecl_then [`stage k`, `stage (SUC k)`, `vs`] mp_tac) >>
     simp[]) >>
  `LENGTH o1_fn_passes = 9` by simp[o1_fn_passes_def] >>
  gvs[] >>
  `max_live_eom (stage 3) = max_live_eom (stage 9) /\
   max_live_eom (stage 4) = max_live_eom (stage 9) /\
   max_live_eom (stage 5) = max_live_eom (stage 9) /\
   max_live_eom (stage 6) = max_live_eom (stage 9) /\
   max_live_eom (stage 7) = max_live_eom (stage 9) /\
   max_live_eom (stage 8) = max_live_eom (stage 9)` by
    (qpat_x_assum `!j. j + 3 <= _ ==> _`
       (fn th => map_every (fn n => mp_tac (Q.SPEC n th))
                   [`0`, `1`, `2`, `3`, `4`, `5`, `6`]) >>
     simp[]) >>
  (* Every run but FmpLowering's, with the headroom of the last stage's
     layout end carried along the GAS variants. *)
  `!k vs. k < 9 /\ k <> 3 /\ o1_run_state_ok vs ==>
    ?vi. gas_variant vi vs /\
      (o1_inv D k (stage k) vi /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vi.vs_initial_fmp) ==>
       ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) (stage (SUC k))) D (stage k) (stage (SUC k)) vi vs /\
       o1_inv D (SUC k) (stage (SUC k)) vs /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vs.vs_initial_fmp))` by
    (rpt strip_tac >> Cases_on `k < 2`
     >- (qexists_tac `vs` >> simp[gas_variant_refl] >> strip_tac >>
         qpat_x_assum `!k vs. k < 2 /\ _ ==> _`
           (qspecl_then [`k`, `vs`] mp_tac) >> simp[]) >>
     qpat_x_assum `!k vs. k < 9 /\ o1_run_state_ok vs ==> _`
       (qspecl_then [`k`, `vs`] mp_tac) >>
     simp[fmp_variant_def] >> strip_tac >>
     qexists_tac `vi` >> simp[] >> strip_tac >>
     `vs.vs_initial_fmp = vi.vs_initial_fmp` by
       metis_tac[gas_variant_initial_fmp] >>
     `max_live_eom (stage (SUC k)) = max_live_eom (stage 9)` by
       (`k = 2 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8` by decide_tac >>
        pop_assum strip_assume_tac >> gvs[]) >>
     `fmp_variant_room NONE (stage (SUC k)) vs` by gvs[fmp_variant_room_def] >>
     `ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) (stage (SUC k))) D (stage k) (stage (SUC k)) vi vs /\
      o1_inv D (SUC k) (stage (SUC k)) vs` by (first_x_assum irule >> simp[]) >>
     simp[]) >>
  `!vo. o1_run_state_ok vo ==>
     ?vi. gas_variant vi vo /\
       (o1_inv D 0 (stage 0) vi /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vi.vs_initial_fmp) ==>
        ctx_sim_fuel I D (stage 0) (stage 3) vi vo /\ o1_inv D 3 (stage 3) vo /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vo.vs_initial_fmp))` by
    (rpt strip_tac >>
     irule (SIMP_RULE (srw_ss()) [o1_fn_passes_def, pass_fuel_def]
              (Q.INST [`Inv` |-> `\k C v. o1_inv D k C v /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n v.vs_initial_fmp)`]
                 (Q.SPEC `3` gas_stages_compose))) >>
     simp[] >> rpt strip_tac >>
     qpat_x_assum `!k vs. k < 9 /\ k <> 3 /\ _ ==> _`
       (qspecl_then [`k`, `vo'`] mp_tac) >>
     impl_tac >- fs[] >>
     simp[pass_fuel_def, o1_fn_passes_def]) >>
  `!vo. o1_run_state_ok vo ==>
     ?vi. gas_variant vi vo /\
       (o1_inv D 4 (stage 4) vi /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vi.vs_initial_fmp) ==>
        ctx_sim_fuel (cfg_norm_fuel (stage 9)) D (stage 4) (stage 9) vi vo /\ o1_inv D 9 (stage 9) vo /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vo.vs_initial_fmp))` by
    (rpt strip_tac >>
     irule (SIMP_RULE (srw_ss()) [o1_fn_passes_def, pass_fuel_def]
              (Q.INST [`Inv` |-> `\k C v. o1_inv D k C v /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n v.vs_initial_fmp)`]
                 (Q.SPEC `9` gas_stages_compose))) >>
     simp[] >> rpt strip_tac >>
     qpat_x_assum `!k vs. k < 9 /\ k <> 3 /\ _ ==> _`
       (qspecl_then [`k`, `vo'`] mp_tac) >>
     impl_tac >- fs[] >>
     simp[pass_fuel_def, o1_fn_passes_def]) >>
  qpat_x_assum `!vo. o1_run_state_ok vo ==> ?vi. gas_variant vi vo /\ (o1_inv D 4 _ _ /\ _ ==> _)`
    (qspec_then `vs_out` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `v4` strip_assume_tac) >>
  `o1_run_state_ok v4` by metis_tac[gas_variant_run_state_ok] >>
  qpat_x_assum `!k vs. k < 9 /\ o1_run_state_ok vs ==> _`
    (qspecl_then [`3`, `v4`] mp_tac) >>
  simp[fmp_variant_def] >>
  disch_then (qx_choose_then `v3` strip_assume_tac) >>
  `o1_run_state_ok v3` by metis_tac[raw_variant_run_state_ok] >>
  qpat_x_assum `!vo. o1_run_state_ok vo ==> ?vi. gas_variant vi vo /\ (o1_inv D 0 _ _ /\ _ ==> _)`
    (qspec_then `v3` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `vi` strip_assume_tac) >>
  qexists_tac `vi` >> conj_tac
  >- metis_tac[gas_raw_variant_trans, raw_gas_variant_trans] >>
  strip_tac >>
  `v4.vs_initial_fmp = vs_out.vs_initial_fmp /\
   vi.vs_initial_fmp = v3.vs_initial_fmp` by
    metis_tac[gas_variant_initial_fmp] >>
  `v3.vs_initial_fmp = fmp` by
    (fs[raw_variant_def] >> imp_res_tac gas_variant_initial_fmp >> fs[]) >>
  `!eom. max_live_eom (stage 9) = SOME eom ==>
     eom <= w2n vs_out.vs_initial_fmp /\ w2n vs_out.vs_initial_fmp <= w2n fmp` by
    fs[fmp_variant_room_def] >>
  `(!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vi.vs_initial_fmp)` by (rpt strip_tac >> first_x_assum drule >> gvs[]) >>
  `(!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n v4.vs_initial_fmp)` by (rpt strip_tac >> first_x_assum drule >> gvs[]) >>
  `fmp_variant_room (SOME fmp) (stage 4) v4` by
    (gvs[fmp_variant_room_def] >> metis_tac[]) >>
  gvs[pass_fuel_def] >>
  `ctx_sim_fuel I D (stage 3) (stage 4) v3 v4` by fs[o1_fn_passes_def] >>
  `ctx_sim_fuel (I o I) D (stage 0) (stage 4) vi v4` by
    (irule ctx_sim_fuel_trans >> metis_tac[]) >>
  `ctx_sim_fuel (cfg_norm_fuel (stage 9) o (I o I)) D (stage 0) (stage 9)
     vi vs_out` by
    (irule ctx_sim_fuel_trans >> metis_tac[]) >>
  fs[combinTheory.I_o_ID]
QED

Theorem gas_stages_compose_all_dead[local]:
  !n. m < n /\ n <= LENGTH o1_fn_passes /\
  (!k vo. m <= k /\ k < n /\ o1_run_state_ok vo ==>
     ?vi. gas_variant vi vo /\
       !D. dead_wf D ==> (Inv D k (stage k) vi ==>
        ctx_sim D (stage k) (stage (SUC k)) vi vo /\
        Inv D (SUC k) (stage (SUC k)) vo)) ==>
  !vo. o1_run_state_ok vo ==>
    ?vi. gas_variant vi vo /\
      !D. dead_wf D ==> (Inv D m (stage m) vi ==>
       ctx_sim D (stage m) (stage n) vi vo /\ Inv D n (stage n) vo)
Proof
  Induct >> rpt strip_tac >- fs[] >>
  Cases_on `m = n` >- (gvs[] >> first_x_assum irule >> simp[]) >>
  qpat_x_assum `m < n /\ _ ==> _` mp_tac >> impl_tac
  >- (simp[] >> rpt strip_tac >> first_x_assum irule >> simp[]) >>
  strip_tac >>
  qpat_x_assum `!k vo. m <= k /\ k < SUC n /\ _ ==> _`
    (qspecl_then [`n`, `vo`] mp_tac) >>
  impl_tac >- fs[] >>
  disch_then (qx_choose_then `b` strip_assume_tac) >>
  `o1_run_state_ok b` by metis_tac[gas_variant_run_state_ok] >>
  qpat_x_assum `!vo. o1_run_state_ok vo ==> _`
    (qspec_then `b` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `vi` strip_assume_tac) >>
  qexists_tac `vi` >> conj_tac
  >- metis_tac[gas_variant_trans] >>
  rpt strip_tac >> metis_tac[ctx_sim_trans]
QED

(* The chosen raw input precedes the choice of dead bytes. *)
Theorem o1_walk_stages_sim_all_dead:
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  o1_run_state_ok vs_out ==>
  ?vs_in. raw_variant fmp vs_in vs_out /\
    !D. dead_wf D ==> (o1_inv D 0 (stage 0) vs_in /\
     fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs_out ==>
     ctx_sim D (stage 0) (stage (LENGTH o1_fn_passes)) vs_in vs_out /\
     o1_inv D (LENGTH o1_fn_passes) (stage (LENGTH o1_fn_passes)) vs_out)
Proof
  strip_tac >>
  drule o1_walk_stages_max_live_eom >> strip_tac >>
  `!k vs. k < LENGTH o1_fn_passes /\ o1_run_state_ok vs ==>
    ?vi. fmp_variant (if k = 3 then SOME fmp else NONE) vi vs /\
      !D. dead_wf D ==> (o1_inv D k (stage k) vi /\
       fmp_variant_room (if k = 3 then SOME fmp else NONE)
         (stage (SUC k)) vs ==>
       ctx_sim D (stage k) (stage (SUC k)) vi vs /\
       o1_inv D (SUC k) (stage (SUC k)) vs)` by
    (rpt gen_tac >> strip_tac >> irule o1_run_contracts_all_dead >>
     simp[o1_pre_def] >> qexists_tac `rpolicy` >> simp[]) >>
  `!k vs D. k < 2 /\ o1_run_state_ok vs /\ dead_wf D /\
     o1_inv D k (stage k) vs ==>
     ctx_sim D (stage k) (stage (SUC k)) vs vs /\
     o1_inv D (SUC k) (stage (SUC k)) vs` by
    (rpt gen_tac >> strip_tac >>
     `o1_run_contract rpolicy D k` by
       (`k = 0 \/ k = 1` by decide_tac >> pop_assum strip_assume_tac >>
        gvs[o1_contract_make_ssa_1, o1_contract_lower_dload]) >>
     fs[o1_run_contract_def, o1_stage_contract_def, o1_pre_def] >>
     `k < LENGTH o1_fn_passes /\ SUC k <= LENGTH o1_fn_passes` by
       simp[o1_fn_passes_def] >>
     `EVERY (o1_fn_row k) (stage k).ctx_functions /\
      EVERY (o1_fn_row (SUC k)) (stage (SUC k)).ctx_functions` by simp[] >>
     first_x_assum (qspecl_then [`stage k`, `stage (SUC k)`, `vs`] mp_tac) >>
     simp[] >> metis_tac[ctx_sim_fuel_imp_ctx_sim]) >>
  `LENGTH o1_fn_passes = 9` by simp[o1_fn_passes_def] >> gvs[] >>
  `max_live_eom (stage 3) = max_live_eom (stage 9) /\
   max_live_eom (stage 4) = max_live_eom (stage 9) /\
   max_live_eom (stage 5) = max_live_eom (stage 9) /\
   max_live_eom (stage 6) = max_live_eom (stage 9) /\
   max_live_eom (stage 7) = max_live_eom (stage 9) /\
   max_live_eom (stage 8) = max_live_eom (stage 9)` by
    (qpat_x_assum `!j. j + 3 <= _ ==> _`
       (fn th => map_every (fn n => mp_tac (Q.SPEC n th))
                   [`0`, `1`, `2`, `3`, `4`, `5`, `6`]) >> simp[]) >>
  `!k vs. k < 9 /\ k <> 3 /\ o1_run_state_ok vs ==>
    ?vi. gas_variant vi vs /\
      !D. dead_wf D ==> (o1_inv D k (stage k) vi /\
       (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vi.vs_initial_fmp) ==>
       ctx_sim D (stage k) (stage (SUC k)) vi vs /\
       o1_inv D (SUC k) (stage (SUC k)) vs /\
       (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vs.vs_initial_fmp))` by
    (rpt strip_tac >> Cases_on `k < 2`
     >- (qexists_tac `vs` >> simp[gas_variant_refl] >> rpt strip_tac >>
         qpat_x_assum `!k vs D. k < 2 /\ _ ==> _`
           (qspecl_then [`k`, `vs`, `D`] mp_tac) >> simp[]) >>
     qpat_x_assum `!k vs. k < 9 /\ o1_run_state_ok vs ==> _`
       (qspecl_then [`k`, `vs`] mp_tac) >>
     simp[fmp_variant_def] >> strip_tac >>
     qexists_tac `vi` >> simp[] >> rpt strip_tac >>
     `vs.vs_initial_fmp = vi.vs_initial_fmp` by
       metis_tac[gas_variant_initial_fmp] >>
     `max_live_eom (stage (SUC k)) = max_live_eom (stage 9)` by
       (`k = 2 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8` by decide_tac >>
        pop_assum strip_assume_tac >> gvs[]) >>
     `fmp_variant_room NONE (stage (SUC k)) vs` by gvs[fmp_variant_room_def] >>
     `ctx_sim D (stage k) (stage (SUC k)) vi vs /\
      o1_inv D (SUC k) (stage (SUC k)) vs` by metis_tac[] >> simp[]) >>
  `!vo. o1_run_state_ok vo ==>
     ?vi. gas_variant vi vo /\
       !D. dead_wf D ==> (o1_inv D 0 (stage 0) vi /\
        (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vi.vs_initial_fmp) ==>
        ctx_sim D (stage 0) (stage 3) vi vo /\ o1_inv D 3 (stage 3) vo /\
        (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vo.vs_initial_fmp))` by
    (rpt strip_tac >>
     irule (SIMP_RULE (srw_ss()) []
       (Q.INST [`Inv` |-> `\D k C v. o1_inv D k C v /\
       (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n v.vs_initial_fmp)`]
       (Q.SPEC `3` gas_stages_compose_all_dead))) >>
     simp[] >> rpt strip_tac >>
     qpat_x_assum `!k vs. k < 9 /\ k <> 3 /\ _ ==> _`
       (qspecl_then [`k`, `vo'`] mp_tac) >>
     (impl_tac >- fs[]) >> simp[]) >>
  `!vo. o1_run_state_ok vo ==>
     ?vi. gas_variant vi vo /\
       !D. dead_wf D ==> (o1_inv D 4 (stage 4) vi /\
        (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vi.vs_initial_fmp) ==>
        ctx_sim D (stage 4) (stage 9) vi vo /\ o1_inv D 9 (stage 9) vo /\
        (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vo.vs_initial_fmp))` by
    (rpt strip_tac >>
     irule (SIMP_RULE (srw_ss()) []
       (Q.INST [`Inv` |-> `\D k C v. o1_inv D k C v /\
       (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n v.vs_initial_fmp)`]
       (Q.SPEC `9` gas_stages_compose_all_dead))) >>
     simp[] >> rpt strip_tac >>
     qpat_x_assum `!k vs. k < 9 /\ k <> 3 /\ _ ==> _`
       (qspecl_then [`k`, `vo'`] mp_tac) >>
     (impl_tac >- fs[]) >> simp[]) >>
  qpat_x_assum `!vo. o1_run_state_ok vo ==> ?vi. gas_variant vi vo /\
     !D. dead_wf D ==> (o1_inv D 4 _ _ /\ _ ==> _)`
    (qspec_then `vs_out` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `v4` strip_assume_tac) >>
  `o1_run_state_ok v4` by metis_tac[gas_variant_run_state_ok] >>
  qpat_x_assum `!k vs. k < 9 /\ o1_run_state_ok vs ==> _`
    (qspecl_then [`3`, `v4`] mp_tac) >> simp[fmp_variant_def] >>
  disch_then (qx_choose_then `v3` strip_assume_tac) >>
  `o1_run_state_ok v3` by metis_tac[raw_variant_run_state_ok] >>
  qpat_x_assum `!vo. o1_run_state_ok vo ==> ?vi. gas_variant vi vo /\
     !D. dead_wf D ==> (o1_inv D 0 _ _ /\ _ ==> _)`
    (qspec_then `v3` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `vi` strip_assume_tac) >>
  qexists_tac `vi` >> conj_tac
  >- metis_tac[gas_raw_variant_trans, raw_gas_variant_trans] >>
  rpt strip_tac >>
  `v4.vs_initial_fmp = vs_out.vs_initial_fmp /\
   vi.vs_initial_fmp = v3.vs_initial_fmp` by metis_tac[gas_variant_initial_fmp] >>
  `v3.vs_initial_fmp = fmp` by
    (fs[raw_variant_def] >> imp_res_tac gas_variant_initial_fmp >> fs[]) >>
  `!eom. max_live_eom (stage 9) = SOME eom ==>
     eom <= w2n vs_out.vs_initial_fmp /\ w2n vs_out.vs_initial_fmp <= w2n fmp` by
    fs[fmp_variant_room_def] >>
  `(!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vi.vs_initial_fmp)` by
    (rpt strip_tac >> first_x_assum drule >> gvs[]) >>
  `(!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n v4.vs_initial_fmp)` by
    (rpt strip_tac >> first_x_assum drule >> gvs[]) >>
  `fmp_variant_room (SOME fmp) (stage 4) v4` by
    (gvs[fmp_variant_room_def] >> metis_tac[]) >>
  `ctx_sim D (stage 0) (stage 3) vi v3 /\ o1_inv D 3 (stage 3) v3` by metis_tac[] >>
  `ctx_sim D (stage 3) (stage 4) v3 v4 /\ o1_inv D 4 (stage 4) v4` by metis_tac[] >>
  `ctx_sim D (stage 4) (stage 9) v4 vs_out /\ o1_inv D 9 (stage 9) vs_out` by
    metis_tac[] >>
  metis_tac[ctx_sim_trans]
QED

Theorem o1_walk_sim_all_dead:
  fcg = fcg_analyze unit.cu_context /\ o1_ctx_shape unit.cu_context /\
  unit.cu_context.ctx_entry = SOME entry /\
  reachable_fcg_acyclic unit.cu_context fcg /\
  ALL_DISTINCT (unit_label_namespace unit) /\
  run_callee_first rpolicy o1_fn_passes (fcg_postorder fcg entry)
    (prune_unit_fcg_unreachable unit fcg) s = SOME (unit', s') /\
  ir_supply_inst_ok s /\ EVERY (o1_fn_row 0) unit.cu_context.ctx_functions ==>
  o1_ctx_shape unit'.cu_context /\
  unit'.cu_context.ctx_entry = SOME entry /\
  ctx_fn_names unit'.cu_context =
    ctx_fn_names (prune_unit_fcg_unreachable unit fcg).cu_context /\
  !fmp vs_out. o1_run_state_ok vs_out ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      !D. dead_wf D ==> (o1_walk_src_inv D (prune_unit_fcg_unreachable unit fcg).cu_context vs_in /\
       fmp_variant_room (SOME fmp) unit'.cu_context vs_out ==>
       ctx_sim D (prune_unit_fcg_unreachable unit fcg).cu_context
               unit'.cu_context vs_in vs_out /\
       o1_lowered_inv unit'.cu_context vs_out)
Proof
  strip_tac >> drule_all o1_ctx_shape_prune >> strip_tac >>
  drule_all o1_walk_callee_first >> strip_tac >>
  fs[run_callee_first_def] >>
  drule_at (Pos (el 3)) (Q.INST [`R` |-> `o1_fn_row`] o1_schedule_stages) >>
  impl_tac
  >- fs[o1_fn_passes_steps, o1_step_contracts_from_rows, o1_prune_every] >>
  strip_tac >>
  `o1_ctx_shape unit'.cu_context /\
   unit'.cu_context.ctx_entry = SOME entry /\
   ctx_fn_names unit'.cu_context =
     ctx_fn_names (prune_unit_fcg_unreachable unit fcg).cu_context` by
    (qpat_x_assum `!k. k <= _ ==> _` (qspec_then `LENGTH o1_fn_passes` mp_tac) >>
     gvs[prune_unit_fcg_unreachable_fields]) >>
  `?names. callee_first names (stage 0).ctx_functions` by
    (qexists_tac `fcg_postorder fcg entry` >> gvs[]) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  `(!D C vs. o1_inv D 0 C vs <=>
           o1_walk_src_inv D C vs /\ ?names. callee_first names C.ctx_functions) /\
   (!D. o1_inv D (LENGTH o1_fn_passes) = o1_lowered_inv)` by
    simp[o1_inv_def, o1_fn_passes_def] >>
  `?vi. raw_variant fmp vi vs_out /\
    !D. dead_wf D ==> (o1_inv D 0 (stage 0) vi /\
     fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs_out ==>
     ctx_sim D (stage 0) (stage (LENGTH o1_fn_passes)) vi vs_out /\
     o1_inv D (LENGTH o1_fn_passes) (stage (LENGTH o1_fn_passes)) vs_out)` by
    (irule o1_walk_stages_sim_all_dead >> fs[] >> qexists_tac `rpolicy` >>
     rpt strip_tac >> first_x_assum drule >> simp[o1_walk_view_def]) >>
  qexists_tac `vi` >> gvs[] >> metis_tac[]
QED

Theorem o1_walk_stages_sim_revert_empty:
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  dead_wf D /\ o1_run_state_ok vs_out ==>
  ?vs_in. raw_variant fmp vs_in vs_out /\
    (o1_inv D 0 (stage 0) vs_in /\
     fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs_out ==>
     ctx_sim_fuel (cfg_norm_fuel (stage (LENGTH o1_fn_passes))) D (stage 0) (stage (LENGTH o1_fn_passes)) vs_in vs_out /\
     o1_inv D (LENGTH o1_fn_passes) (stage (LENGTH o1_fn_passes)) vs_out /\
     (!fuel s. run_context fuel (stage 0) vs_in = Abort Revert_abort s /\
                 s.vs_returndata = [] ==>
         ?t. run_context (cfg_norm_fuel (stage (LENGTH o1_fn_passes)) fuel) (stage (LENGTH o1_fn_passes)) vs_out = Abort Revert_abort t /\
             t.vs_returndata = []))
Proof
  strip_tac >>
  drule o1_walk_stages_max_live_eom >> strip_tac >>
  `!k vs. k < LENGTH o1_fn_passes /\ o1_run_state_ok vs ==>
    ?vi. fmp_variant (if k = 3 then SOME fmp else NONE) vi vs /\
      (o1_inv D k (stage k) vi /\
       fmp_variant_room (if k = 3 then SOME fmp else NONE)
         (stage (SUC k)) vs ==>
       ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) (stage (SUC k))) D (stage k) (stage (SUC k)) vi vs /\
       o1_inv D (SUC k) (stage (SUC k)) vs /\
       (!fuel s. run_context fuel (stage k) vi = Abort Revert_abort s /\
                 s.vs_returndata = [] ==>
         ?t. run_context (pass_fuel (EL k o1_fn_passes) (stage (SUC k)) fuel) (stage (SUC k)) vs = Abort Revert_abort t /\
             t.vs_returndata = []))` by
    (rpt strip_tac >> irule o1_row_sim_revert_empty >>
     simp[] >> qexists_tac `rpolicy` >> simp[]) >>
  (* MakeSSA's and LowerDload's runs (k < 2) keep their input state: their
     plain contracts need no headroom. *)
  `!k vs. k < 2 /\ o1_run_state_ok vs /\ o1_inv D k (stage k) vs ==>
     ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) (stage (SUC k))) D (stage k) (stage (SUC k)) vs vs /\
     o1_inv D (SUC k) (stage (SUC k)) vs /\
     (!fuel s. run_context fuel (stage k) vs = Abort Revert_abort s /\
                 s.vs_returndata = [] ==>
         ?t. run_context (pass_fuel (EL k o1_fn_passes) (stage (SUC k)) fuel) (stage (SUC k)) vs = Abort Revert_abort t /\
             t.vs_returndata = [])` by
    (rpt gen_tac >> strip_tac >>
     `o1_run_contract rpolicy D k` by
       (`k = 0 \/ k = 1` by decide_tac >> pop_assum strip_assume_tac >>
        gvs[o1_contract_make_ssa_1, o1_contract_lower_dload]) >>
     fs[o1_run_contract_def, o1_stage_contract_def, o1_pre_def] >>
     `k < LENGTH o1_fn_passes /\ SUC k <= LENGTH o1_fn_passes` by
       simp[o1_fn_passes_def] >>
     `EVERY (o1_fn_row k) (stage k).ctx_functions /\
      EVERY (o1_fn_row (SUC k)) (stage (SUC k)).ctx_functions` by simp[] >>
     first_x_assum (qspecl_then [`stage k`, `stage (SUC k)`, `vs`] mp_tac) >>
     simp[] >> strip_tac >> simp[] >> rpt strip_tac >>
     irule (Q.INST [`D` |-> `D`, `rp` |-> `rpolicy`]
       o1_deterministic_row_revert_empty) >>
     fs[o1_fn_passes_def] >>
     qexistsl_tac [`stage k`, `D`, `rpolicy`, `s`] >> simp[]) >>
  `LENGTH o1_fn_passes = 9` by simp[o1_fn_passes_def] >>
  gvs[] >>
  `max_live_eom (stage 3) = max_live_eom (stage 9) /\
   max_live_eom (stage 4) = max_live_eom (stage 9) /\
   max_live_eom (stage 5) = max_live_eom (stage 9) /\
   max_live_eom (stage 6) = max_live_eom (stage 9) /\
   max_live_eom (stage 7) = max_live_eom (stage 9) /\
   max_live_eom (stage 8) = max_live_eom (stage 9)` by
    (qpat_x_assum `!j. j + 3 <= _ ==> _`
       (fn th => map_every (fn n => mp_tac (Q.SPEC n th))
                   [`0`, `1`, `2`, `3`, `4`, `5`, `6`]) >>
     simp[]) >>
  (* Every run but FmpLowering's, with the headroom of the last stage's
     layout end carried along the GAS variants. *)
  `!k vs. k < 9 /\ k <> 3 /\ o1_run_state_ok vs ==>
    ?vi. gas_variant vi vs /\
      (o1_inv D k (stage k) vi /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vi.vs_initial_fmp) ==>
       ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) (stage (SUC k))) D (stage k) (stage (SUC k)) vi vs /\
       o1_inv D (SUC k) (stage (SUC k)) vs /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vs.vs_initial_fmp) /\
       (!fuel s. run_context fuel (stage k) vi = Abort Revert_abort s /\
                 s.vs_returndata = [] ==>
         ?t. run_context (pass_fuel (EL k o1_fn_passes) (stage (SUC k)) fuel) (stage (SUC k)) vs = Abort Revert_abort t /\
             t.vs_returndata = []))` by
    (rpt strip_tac >> Cases_on `k < 2`
     >- (qexists_tac `vs` >> simp[gas_variant_refl] >> strip_tac >>
         qpat_x_assum `!k vs. k < 2 /\ _ ==> _`
           (qspecl_then [`k`, `vs`] mp_tac) >> simp[]) >>
     qpat_x_assum `!k vs. k < 9 /\ o1_run_state_ok vs ==> _`
       (qspecl_then [`k`, `vs`] mp_tac) >>
     simp[fmp_variant_def] >> strip_tac >>
     qexists_tac `vi` >> simp[] >> strip_tac >>
     `vs.vs_initial_fmp = vi.vs_initial_fmp` by
       metis_tac[gas_variant_initial_fmp] >>
     `max_live_eom (stage (SUC k)) = max_live_eom (stage 9)` by
       (`k = 2 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8` by decide_tac >>
        pop_assum strip_assume_tac >> gvs[]) >>
     `fmp_variant_room NONE (stage (SUC k)) vs` by gvs[fmp_variant_room_def] >>
     `ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) (stage (SUC k))) D (stage k) (stage (SUC k)) vi vs /\
      o1_inv D (SUC k) (stage (SUC k)) vs /\
      (!fuel s. run_context fuel (stage k) vi = Abort Revert_abort s /\
                 s.vs_returndata = [] ==>
         ?t. run_context (pass_fuel (EL k o1_fn_passes) (stage (SUC k)) fuel) (stage (SUC k)) vs = Abort Revert_abort t /\
             t.vs_returndata = [])` by (first_x_assum irule >> simp[]) >>
     simp[]) >>
  `!vo. o1_run_state_ok vo ==>
     ?vi. gas_variant vi vo /\
       (o1_inv D 0 (stage 0) vi /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vi.vs_initial_fmp) ==>
        ctx_sim_fuel I D (stage 0) (stage 3) vi vo /\ o1_inv D 3 (stage 3) vo /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vo.vs_initial_fmp) /\
        (!fuel s. run_context fuel (stage 0) vi = Abort Revert_abort s /\
                 s.vs_returndata = [] ==>
         ?t. run_context (I fuel) (stage 3) vo = Abort Revert_abort t /\
             t.vs_returndata = []))` by
    (rpt strip_tac >> simp[CONJ_ASSOC] >>
     irule (SIMP_RULE (srw_ss()) [o1_fn_passes_def, pass_fuel_def, CONJ_ASSOC]
              (Q.INST [`Inv` |-> `\k C v. o1_inv D k C v /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n v.vs_initial_fmp)`]
                 (Q.SPEC `3` gas_stages_compose_revert_empty))) >>
     simp[] >> rpt strip_tac >>
     qpat_x_assum `!k vs. k < 9 /\ k <> 3 /\ _ ==> _`
       (qspecl_then [`k`, `vo'`] mp_tac) >>
     impl_tac >- fs[] >>
     simp[pass_fuel_def, o1_fn_passes_def, CONJ_ASSOC]) >>
  `!vo. o1_run_state_ok vo ==>
     ?vi. gas_variant vi vo /\
       (o1_inv D 4 (stage 4) vi /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vi.vs_initial_fmp) ==>
        ctx_sim_fuel (cfg_norm_fuel (stage 9)) D (stage 4) (stage 9) vi vo /\ o1_inv D 9 (stage 9) vo /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vo.vs_initial_fmp) /\
        (!fuel s. run_context fuel (stage 4) vi = Abort Revert_abort s /\
                 s.vs_returndata = [] ==>
         ?t. run_context (cfg_norm_fuel (stage 9) fuel) (stage 9) vo = Abort Revert_abort t /\
             t.vs_returndata = []))` by
    (rpt strip_tac >> simp[CONJ_ASSOC] >>
     irule (SIMP_RULE (srw_ss()) [o1_fn_passes_def, pass_fuel_def, CONJ_ASSOC]
              (Q.INST [`Inv` |-> `\k C v. o1_inv D k C v /\ (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n v.vs_initial_fmp)`]
                 (Q.SPEC `9` gas_stages_compose_revert_empty))) >>
     simp[] >> rpt strip_tac >>
     qpat_x_assum `!k vs. k < 9 /\ k <> 3 /\ _ ==> _`
       (qspecl_then [`k`, `vo'`] mp_tac) >>
     impl_tac >- fs[] >>
     simp[pass_fuel_def, o1_fn_passes_def, CONJ_ASSOC]) >>
  qpat_x_assum `!vo. o1_run_state_ok vo ==> ?vi. gas_variant vi vo /\ (o1_inv D 4 _ _ /\ _ ==> _)`
    (qspec_then `vs_out` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `v4` strip_assume_tac) >>
  `o1_run_state_ok v4` by metis_tac[gas_variant_run_state_ok] >>
  qpat_x_assum `!k vs. k < 9 /\ o1_run_state_ok vs ==> _`
    (qspecl_then [`3`, `v4`] mp_tac) >>
  simp[fmp_variant_def] >>
  disch_then (qx_choose_then `v3` strip_assume_tac) >>
  `o1_run_state_ok v3` by metis_tac[raw_variant_run_state_ok] >>
  qpat_x_assum `!vo. o1_run_state_ok vo ==> ?vi. gas_variant vi vo /\ (o1_inv D 0 _ _ /\ _ ==> _)`
    (qspec_then `v3` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `vi` strip_assume_tac) >>
  qexists_tac `vi` >> conj_tac
  >- metis_tac[gas_raw_variant_trans, raw_gas_variant_trans] >>
  strip_tac >>
  `v4.vs_initial_fmp = vs_out.vs_initial_fmp /\
   vi.vs_initial_fmp = v3.vs_initial_fmp` by
    metis_tac[gas_variant_initial_fmp] >>
  `v3.vs_initial_fmp = fmp` by
    (fs[raw_variant_def] >> imp_res_tac gas_variant_initial_fmp >> fs[]) >>
  `!eom. max_live_eom (stage 9) = SOME eom ==>
     eom <= w2n vs_out.vs_initial_fmp /\ w2n vs_out.vs_initial_fmp <= w2n fmp` by
    fs[fmp_variant_room_def] >>
  `(!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n vi.vs_initial_fmp)` by (rpt strip_tac >> first_x_assum drule >> gvs[]) >>
  `(!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n v4.vs_initial_fmp)` by (rpt strip_tac >> first_x_assum drule >> gvs[]) >>
  `fmp_variant_room (SOME fmp) (stage 4) v4` by
    (gvs[fmp_variant_room_def] >> metis_tac[]) >>
  gvs[pass_fuel_def] >>
  `ctx_sim_fuel I D (stage 3) (stage 4) v3 v4` by fs[o1_fn_passes_def] >>
  `ctx_sim_fuel (I o I) D (stage 0) (stage 4) vi v4` by
    (irule ctx_sim_fuel_trans >> metis_tac[]) >>
  `ctx_sim_fuel (cfg_norm_fuel (stage 9) o (I o I)) D (stage 0) (stage 9)
     vi vs_out` by
    (irule ctx_sim_fuel_trans >> metis_tac[]) >>
  fs[combinTheory.I_o_ID, o1_fn_passes_def] >> rpt strip_tac >>
  qpat_x_assum `!fuel s. run_context fuel (stage 0) vi = _ /\ _ ==> _`
    drule_all >> strip_tac >>
  qpat_x_assum `!fuel s. run_context fuel (stage 3) v3 = _ /\ _ ==> _`
    drule_all >> strip_tac >>
  qpat_x_assum `!fuel s. run_context fuel (stage 4) v4 = _ /\ _ ==> _`
    drule_all >> simp[]
QED


(* Carry exact revert payloads on the same witnesses as the simulation. *)
Theorem o1_deterministic_row_revert_payload:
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
  >- (irule make_ssa_stage_revert_payload >>
      gvs[o1_inv_def, o1_walk_src_inv_def, o1_run_state_ok_def,
          o1_initial_state_ok_def] >> metis_tac[])
  >- (irule lower_dload_stage_revert_payload >>
      gvs[o1_inv_def, o1_run_state_ok_def] >> metis_tac[])
  >- (gvs[o1_inv_def, o1_src_inv_def] >>
      `ctx_inst_ids_distinct C` by fs[o1_ctx_shape_def] >>
      `EVERY all_reachable C.ctx_functions /\
       EVERY fn_defs_reach_uses C.ctx_functions` by
        fs[EVERY_MEM, make_ssa_input_ok_def] >>
      drule_all concretizeStageShapeTheory.concretize_stage_shape >> strip_tac >>
      fs[fmp_variant_room_def, o1_run_state_ok_def] >>
      metis_tac[concretize_stage_revert_payload])
  >- (irule make_ssa_stage_revert_payload >>
      gvs[o1_inv_def, o1_run_state_ok_def, o1_initial_state_ok_def] >> metis_tac[])
  >- (`EVERY simplify_cfg_fn_ok C.ctx_functions` by
        (gvs[o1_inv_def, o1_ctx_shape_def, o1_ssa_inv_def, EVERY_MEM] >>
         rpt strip_tac >> irule simplify_cfg_fn_ok_ssa >>
         metis_tac[o1_fn_shape_def]) >>
      gvs[o1_run_state_ok_def] >> metis_tac[simplify_cfg_stage_revert_payload])
  >- (irule sue_stage_revert_payload >>
      gvs[o1_inv_def, o1_ssa_inv_def, o1_run_state_ok_def,
          o1_initial_state_ok_def] >> metis_tac[])
  >> irule cfg_norm_stage_revert_payload >>
     gvs[o1_inv_def, o1_ssa_inv_def, o1_run_state_ok_def,
         o1_initial_state_ok_def] >> metis_tac[]
QED

Theorem o1_row_sim_revert_payload[local]:
  k < LENGTH o1_fn_passes /\
  ctx_pass_stage rp (EL k o1_fn_passes) (o1_walk_view rp k) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row k) C.ctx_functions /\
  EVERY (o1_fn_row (SUC k)) C'.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vo ==>
  ?vi. fmp_variant (if k = 3 then SOME fmp else NONE) vi vo /\
    (o1_inv D k C vi /\
     (k = 2 \/ k = 3 ==>
      fmp_variant_room (if k = 3 then SOME fmp else NONE) C' vo) ==>
      ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) C') D C C' vi vo /\
      o1_inv D (SUC k) C' vo /\
      (!fuel s. run_context fuel C vi = Abort Revert_abort s ==>
        ?t. run_context (pass_fuel (EL k o1_fn_passes) C' fuel) C' vo =
              Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata))
Proof
  strip_tac >> Cases_on `k = 3`
  >- (gvs[] >>
      qexists_tac `vo with <| vs_fmp := fmp; vs_initial_fmp := fmp |>` >>
      simp[fmp_variant_def] >> conj_tac
      >- simp[raw_variant_def, gas_variant_def,
              venom_state_component_equality] >> strip_tac >>
      mp_tac (Q.INST [`rpolicy` |-> `rp`, `vs'` |-> `vo`]
        o1_static_stage_fmp_lowering_fixed) >>
      (impl_tac >- fs[o1_run_state_ok_def, o1_pre_def, o1_fn_passes_def]) >>
      strip_tac >> fs[o1_fn_passes_def, pass_fuel_def] >>
      rpt strip_tac >> irule fmp_lowering_stage_revert_payload >>
      fs[o1_run_state_ok_def, o1_pre_def, o1_fn_passes_def] >> metis_tac[]) >>
  Cases_on `k = 7`
  >- (gvs[o1_fn_passes_def, pass_fuel_def] >>
      Cases_on `EVERY wf_ssa C.ctx_functions`
      >- (`o1_pre 7 C C'` by simp[o1_pre_def] >>
          drule_all dft_stage_fn_rel >> strip_tac >>
          drule ctx_pass_stage_dft >> strip_tac >>
          `ctx_labels_bound C vo.vs_labels` by
            (irule dft_ctx_labels_bound >> gvs[o1_run_state_ok_def]) >>
          drule_all dft_ctx_sim_gas_revert_payload >>
          disch_then (qspec_then `D` strip_assume_tac) >>
          `EVERY wf_ssa C'.ctx_functions` by metis_tac[dft_stage_wf_ssa] >>
          qexists_tac `vs` >>
          simp[fmp_variant_def, o1_inv_def, o1_ssa_inv_def]) >>
      qexists_tac `vo` >>
      simp[fmp_variant_def, gas_variant_refl, o1_inv_def, o1_ssa_inv_def]) >>
  qexists_tac `vo` >> simp[fmp_variant_def, gas_variant_refl] >> strip_tac >>
  Cases_on `k = 2`
  >- (gvs[] >>
      mp_tac (Q.INST [`rpolicy` |-> `rp`]
        (Q.SPECL [`C`, `C'`, `vo`]
          o1ContractConcretizeTheory.o1_static_stage_concretize_mem_loc_headroom)) >>
      (impl_tac >- fs[o1_run_state_ok_def, o1_pre_def]) >>
      strip_tac >> fs[] >> rpt strip_tac >>
      irule (Q.INST [`D` |-> `D`, `rp` |-> `rp`]
        o1_deterministic_row_revert_payload) >>
      fs[o1_fn_passes_def] >> metis_tac[]) >>
  `o1_run_contract rp D k` by
    (`k = 0 \/ k = 1 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 8` by
       (fs[o1_fn_passes_def] >> decide_tac) >>
     gvs[o1_contract_make_ssa_1, o1_contract_lower_dload,
         o1_contract_make_ssa_2, o1_contract_simplify_cfg, o1_contract_sue,
         o1_contract_cfg_normalization]) >>
  `ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) C') D C C' vo vo /\
   o1_inv D (SUC k) C' vo` by
    (gvs[o1_run_contract_def, o1_stage_contract_def, o1_pre_def] >> metis_tac[]) >>
  simp[] >> rpt strip_tac >> irule o1_deterministic_row_revert_payload >>
  metis_tac[]
QED

Theorem guarded_ctx_sim_revert_payload_trans[local]:
  dead_wf D /\
  (!b. o1_run_state_ok b ==>
    ?a. gas_variant a b /\
      (Inv A a ==> ctx_sim_fuel f D A B a b /\ Mid B b /\
        (!fuel s. run_context fuel A a = Abort Revert_abort s ==>
          ?t. run_context (f fuel) B b = Abort Revert_abort t /\
              t.vs_returndata = s.vs_returndata))) /\
  (!c. o1_run_state_ok c ==>
    ?b. gas_variant b c /\
      (Mid B b ==> ctx_sim_fuel g D B C b c /\ Post C c /\
        (!fuel s. run_context fuel B b = Abort Revert_abort s ==>
          ?t. run_context (g fuel) C c = Abort Revert_abort t /\
              t.vs_returndata = s.vs_returndata))) /\
  o1_run_state_ok c ==>
  ?a. gas_variant a c /\
    (Inv A a ==> ctx_sim_fuel (g o f) D A C a c /\ Post C c /\
      (!fuel s. run_context fuel A a = Abort Revert_abort s ==>
        ?t. run_context ((g o f) fuel) C c = Abort Revert_abort t /\
            t.vs_returndata = s.vs_returndata))
Proof
  strip_tac >>
  qpat_x_assum `!c. _` (qspec_then `c` mp_tac) >>
  simp[] >> strip_tac >>
  `o1_run_state_ok b` by metis_tac[gas_variant_run_state_ok] >>
  qpat_x_assum `!b. _` (qspec_then `b` mp_tac) >>
  simp[] >> strip_tac >>
  qexists_tac `a` >> conj_tac
  >- metis_tac[gas_variant_trans] >>
  strip_tac >>
  qpat_x_assum `Inv A a ==> _` (drule_then strip_assume_tac) >>
  qpat_x_assum `Mid B b ==> _` (drule_then strip_assume_tac) >>
  conj_tac >- metis_tac[ctx_sim_fuel_trans] >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `!fuel s. run_context fuel A a = _ ==> _`
    (drule_then strip_assume_tac) >>
  qpat_x_assum `!fuel s. run_context fuel B b = _ ==> _`
    (drule_then strip_assume_tac) >>
  metis_tac[]
QED

Theorem gas_stages_compose_revert_payload[local]:
  !n. dead_wf D /\ m < n /\ n <= LENGTH o1_fn_passes /\
  (!k vo. m <= k /\ k < n /\ o1_run_state_ok vo ==>
     ?vi. gas_variant vi vo /\
       (Inv k (stage k) vi ==>
        ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) (stage (SUC k))) D
          (stage k) (stage (SUC k)) vi vo /\
        Inv (SUC k) (stage (SUC k)) vo /\
        (!fuel s. run_context fuel (stage k) vi = Abort Revert_abort s ==>
          ?t. run_context (pass_fuel (EL k o1_fn_passes) (stage (SUC k)) fuel)
                (stage (SUC k)) vo = Abort Revert_abort t /\
              t.vs_returndata = s.vs_returndata))) ==>
  !vo. o1_run_state_ok vo ==>
    ?vi. gas_variant vi vo /\
      (Inv m (stage m) vi ==>
       ctx_sim_fuel (pass_fuel (EL (PRE n) o1_fn_passes) (stage n)) D
         (stage m) (stage n) vi vo /\ Inv n (stage n) vo /\
       (!fuel s. run_context fuel (stage m) vi = Abort Revert_abort s ==>
         ?t. run_context (pass_fuel (EL (PRE n) o1_fn_passes) (stage n) fuel)
               (stage n) vo = Abort Revert_abort t /\
             t.vs_returndata = s.vs_returndata))
Proof
  Induct >> rpt strip_tac >- fs[] >>
  Cases_on `m = n` >- (gvs[] >> first_x_assum irule >> simp[]) >>
  qpat_x_assum `dead_wf D /\ m < n /\ _ ==> _` mp_tac >> impl_tac
  >- (simp[] >> rpt strip_tac >> first_x_assum irule >> simp[]) >>
  strip_tac >>
  `pass_fuel (EL (PRE n) o1_fn_passes) (stage n) = I` by
    (irule pass_fuel_walk_I >> fs[o1_fn_passes_def] >> Cases_on `n` >> fs[]) >>
  REWRITE_TAC [prim_recTheory.PRE] >>
  `pass_fuel (EL n o1_fn_passes) (stage (SUC n)) =
   pass_fuel (EL n o1_fn_passes) (stage (SUC n)) o I` by
    simp[combinTheory.I_o_ID] >>
  pop_assum SUBST1_TAC >>
  irule guarded_ctx_sim_revert_payload_trans >> simp[] >>
  qexistsl_tac [`stage n`, `Inv n`] >> simp[] >>
  rpt strip_tac >> fs[] >> first_x_assum irule >> simp[]
QED

Theorem o1_walk_stages_sim_revert_payload:
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  dead_wf D /\ o1_run_state_ok vs_out ==>
  ?vs_in. raw_variant fmp vs_in vs_out /\
    (o1_inv D 0 (stage 0) vs_in /\
     fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs_out ==>
     ctx_sim_fuel (cfg_norm_fuel (stage (LENGTH o1_fn_passes))) D (stage 0) (stage (LENGTH o1_fn_passes)) vs_in vs_out /\
     o1_inv D (LENGTH o1_fn_passes) (stage (LENGTH o1_fn_passes)) vs_out /\
     (!fuel s. run_context fuel (stage 0) vs_in = Abort Revert_abort s ==>
         ?t. run_context (cfg_norm_fuel (stage (LENGTH o1_fn_passes)) fuel) (stage (LENGTH o1_fn_passes)) vs_out = Abort Revert_abort t /\
             t.vs_returndata = s.vs_returndata))
Proof
  strip_tac >>
  drule o1_walk_stages_max_live_eom >> strip_tac >>
  `!k vo. k < LENGTH o1_fn_passes /\ o1_run_state_ok vo ==>
    ?vi. fmp_variant (if k = 3 then SOME fmp else NONE) vi vo /\
      (o1_inv D k (stage k) vi /\
       (k = 2 \/ k = 3 ==> fmp_variant_room (if k = 3 then SOME fmp else NONE)
         (stage (SUC k)) vo) ==>
       ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) (stage (SUC k))) D
         (stage k) (stage (SUC k)) vi vo /\
       o1_inv D (SUC k) (stage (SUC k)) vo /\
       (!fuel s. run_context fuel (stage k) vi = Abort Revert_abort s ==>
         ?t. run_context (pass_fuel (EL k o1_fn_passes) (stage (SUC k)) fuel)
               (stage (SUC k)) vo = Abort Revert_abort t /\
             t.vs_returndata = s.vs_returndata))` by
    (rpt strip_tac >> irule o1_row_sim_revert_payload >>
     simp[] >> qexists_tac `rpolicy` >> simp[]) >>
  `LENGTH o1_fn_passes = 9` by simp[o1_fn_passes_def] >>
  gvs[] >>
  `max_live_eom (stage 3) = max_live_eom (stage 9) /\
   max_live_eom (stage 4) = max_live_eom (stage 9)` by
    (qpat_x_assum `!j. j + 3 <= _ ==> _`
       (fn th => map_every (fn n => mp_tac (Q.SPEC n th)) [`1`, `6`]) >> simp[]) >>
  qabbrev_tac `H = \k C v. o1_inv D k C v /\
    (!eom. max_live_eom (stage 9) = SOME eom ==> eom <= w2n v.vs_initial_fmp)` >>
  (* Carry headroom with the invariant on the gas-only segments. *)
  `!k vo. k < 9 /\ k <> 3 /\ o1_run_state_ok vo ==>
    ?vi. gas_variant vi vo /\
      (H k (stage k) vi ==>
       ctx_sim_fuel (pass_fuel (EL k o1_fn_passes) (stage (SUC k))) D
         (stage k) (stage (SUC k)) vi vo /\ H (SUC k) (stage (SUC k)) vo /\
       (!fuel s. run_context fuel (stage k) vi = Abort Revert_abort s ==>
         ?t. run_context (pass_fuel (EL k o1_fn_passes) (stage (SUC k)) fuel)
               (stage (SUC k)) vo = Abort Revert_abort t /\
             t.vs_returndata = s.vs_returndata))` by
    (rpt strip_tac >>
     qpat_x_assum `!k vo. k < 9 /\ o1_run_state_ok vo ==> _`
       (qspecl_then [`k`, `vo`] mp_tac) >>
     simp[fmp_variant_def, Abbr `H`] >> strip_tac >>
     qexists_tac `vi` >> simp[] >> strip_tac >>
     `vo.vs_initial_fmp = vi.vs_initial_fmp` by metis_tac[gas_variant_initial_fmp] >>
     `k = 2 ==> fmp_variant_room NONE (stage 3) vo` by
       (strip_tac >> simp[fmp_variant_room_def]) >>
     simp[] >> first_x_assum irule >> simp[]) >>
  `!m n vo. m < n /\ n <= 9 /\ (n <= 3 \/ 4 <= m) /\ o1_run_state_ok vo ==>
    ?vi. gas_variant vi vo /\
      (H m (stage m) vi ==>
       ctx_sim_fuel (pass_fuel (EL (PRE n) o1_fn_passes) (stage n)) D
         (stage m) (stage n) vi vo /\ H n (stage n) vo /\
       (!fuel s. run_context fuel (stage m) vi = Abort Revert_abort s ==>
         ?t. run_context (pass_fuel (EL (PRE n) o1_fn_passes) (stage n) fuel)
               (stage n) vo = Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata))` by
    (rpt strip_tac >> irule gas_stages_compose_revert_payload >>
     simp[] >> rpt strip_tac >> first_x_assum irule >> simp[]) >>
  (* Choose the simulation and payload witnesses together, backwards. *)
  qpat_assum `!m n vo. _`
    (qspecl_then [`4`, `9`, `vs_out`]
      (mp_tac o SIMP_RULE (srw_ss()) [o1_fn_passes_def, pass_fuel_def])) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `v4` strip_assume_tac) >>
  `o1_run_state_ok v4` by metis_tac[gas_variant_run_state_ok] >>
  qpat_x_assum `!k vo. k < 9 /\ o1_run_state_ok vo ==> _`
    (qspecl_then [`3`, `v4`] mp_tac) >>
  simp[fmp_variant_def, o1_fn_passes_def, pass_fuel_def] >>
  disch_then (qx_choose_then `v3` strip_assume_tac) >>
  `o1_run_state_ok v3` by metis_tac[raw_variant_run_state_ok] >>
  qpat_x_assum `!m n vo. _` (qspecl_then [`0`, `3`, `v3`] mp_tac) >>
  simp[o1_fn_passes_def, pass_fuel_def] >>
  disch_then (qx_choose_then `vi` strip_assume_tac) >>
  qexists_tac `vi` >> conj_tac
  >- metis_tac[gas_raw_variant_trans, raw_gas_variant_trans] >>
  strip_tac >>
  `v4.vs_initial_fmp = vs_out.vs_initial_fmp /\ vi.vs_initial_fmp = fmp` by
    (conj_tac >- metis_tac[gas_variant_initial_fmp] >>
     `v3.vs_initial_fmp = fmp` by
       (fs[raw_variant_def] >> imp_res_tac gas_variant_initial_fmp >> fs[]) >>
     metis_tac[gas_variant_initial_fmp]) >>
  `H 0 (stage 0) vi` by
    (fs[Abbr `H`, fmp_variant_room_def] >> rpt strip_tac >> first_x_assum drule >> decide_tac) >>
  qpat_x_assum `H 0 _ _ ==> _` (drule_then strip_assume_tac) >>
  `o1_inv D 3 (stage 3) v3 /\ fmp_variant_room (SOME fmp) (stage 4) v4` by
    fs[Abbr `H`, fmp_variant_room_def] >>
  qpat_x_assum `o1_inv D 3 _ _ /\ _ ==> _` (drule_all_then strip_assume_tac) >>
  `H 4 (stage 4) v4` by fs[Abbr `H`, fmp_variant_room_def] >>
  qpat_x_assum `H 4 _ _ ==> _` (drule_then strip_assume_tac) >>
  `ctx_sim_fuel (I o I) D (stage 0) (stage 4) vi v4` by
    (irule ctx_sim_fuel_trans >> metis_tac[]) >>
  `ctx_sim_fuel (cfg_norm_fuel (stage 9) o (I o I)) D (stage 0) (stage 9)
     vi vs_out` by
    (irule ctx_sim_fuel_trans >> metis_tac[]) >>
  fs[combinTheory.I_o_ID, Abbr `H`] >>
  (* Propagate the actual intermediate REVERT states and their bytes. *)
  rpt strip_tac >>
  qpat_x_assum `!fuel s. run_context fuel (stage 0) vi = _ ==> _`
    (drule_then strip_assume_tac) >>
  qpat_x_assum `!fuel s. run_context fuel (stage 3) v3 = _ ==> _`
    (drule_then strip_assume_tac) >>
  qpat_x_assum `!fuel s. run_context fuel (stage 4) v4 = _ ==> _`
    (drule_then strip_assume_tac) >>
  metis_tac[]
QED

Theorem o1_walk_sim:
  fcg = fcg_analyze unit.cu_context /\ o1_ctx_shape unit.cu_context /\
  unit.cu_context.ctx_entry = SOME entry /\
  reachable_fcg_acyclic unit.cu_context fcg /\
  ALL_DISTINCT (unit_label_namespace unit) /\
  run_callee_first rpolicy o1_fn_passes (fcg_postorder fcg entry)
    (prune_unit_fcg_unreachable unit fcg) s = SOME (unit', s') /\
  ir_supply_inst_ok s /\ EVERY (o1_fn_row 0) unit.cu_context.ctx_functions ==>
  o1_ctx_shape unit'.cu_context /\
  unit'.cu_context.ctx_entry = SOME entry /\
  ctx_fn_names unit'.cu_context =
    ctx_fn_names (prune_unit_fcg_unreachable unit fcg).cu_context /\
  !D fmp vs_out. dead_wf D /\ o1_run_state_ok vs_out ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      (o1_walk_src_inv D (prune_unit_fcg_unreachable unit fcg).cu_context vs_in /\
       fmp_variant_room (SOME fmp) unit'.cu_context vs_out ==>
       ctx_sim_fuel (cfg_norm_fuel unit'.cu_context) D (prune_unit_fcg_unreachable unit fcg).cu_context
               unit'.cu_context vs_in vs_out /\
       o1_lowered_inv unit'.cu_context vs_out)
Proof
  strip_tac >> drule_all o1_ctx_shape_prune >> strip_tac >>
  drule_all o1_walk_callee_first >> strip_tac >>
  fs[run_callee_first_def] >>
  drule_at (Pos (el 3)) (Q.INST [`R` |-> `o1_fn_row`] o1_schedule_stages) >>
  impl_tac
  >- fs[o1_fn_passes_steps, o1_step_contracts_from_rows, o1_prune_every] >>
  strip_tac >>
  `o1_ctx_shape unit'.cu_context /\
   unit'.cu_context.ctx_entry = SOME entry /\
   ctx_fn_names unit'.cu_context =
     ctx_fn_names (prune_unit_fcg_unreachable unit fcg).cu_context` by
    (qpat_x_assum `!k. k <= _ ==> _` (qspec_then `LENGTH o1_fn_passes` mp_tac) >>
     gvs[prune_unit_fcg_unreachable_fields]) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  `?names. callee_first names (stage 0).ctx_functions` by
    (qexists_tac `fcg_postorder fcg entry` >> gvs[]) >>
  `(!C vs. o1_inv D 0 C vs <=>
           o1_walk_src_inv D C vs /\ ?names. callee_first names C.ctx_functions) /\
   o1_inv D (LENGTH o1_fn_passes) = o1_lowered_inv` by
    simp[o1_inv_def, o1_fn_passes_def] >>
  `?vi. raw_variant fmp vi vs_out /\
    (o1_inv D 0 (stage 0) vi /\
     fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs_out ==>
     ctx_sim_fuel (cfg_norm_fuel (stage (LENGTH o1_fn_passes))) D (stage 0) (stage (LENGTH o1_fn_passes)) vi vs_out /\
     o1_inv D (LENGTH o1_fn_passes) (stage (LENGTH o1_fn_passes)) vs_out)` by
    (irule o1_walk_stages_sim >> fs[] >> qexists_tac `rpolicy` >>
     rpt strip_tac >> first_x_assum drule >> simp[o1_walk_view_def]) >>
  gvs[] >> metis_tac[]
QED

Theorem o1_walk_sim_revert_empty[local]:
  fcg = fcg_analyze unit.cu_context /\ o1_ctx_shape unit.cu_context /\
  unit.cu_context.ctx_entry = SOME entry /\
  reachable_fcg_acyclic unit.cu_context fcg /\
  ALL_DISTINCT (unit_label_namespace unit) /\
  run_callee_first rpolicy o1_fn_passes (fcg_postorder fcg entry)
    (prune_unit_fcg_unreachable unit fcg) s = SOME (unit', s') /\
  ir_supply_inst_ok s /\ EVERY (o1_fn_row 0) unit.cu_context.ctx_functions ==>
  !D fmp vs_out. dead_wf D /\ o1_run_state_ok vs_out ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      (o1_walk_src_inv D (prune_unit_fcg_unreachable unit fcg).cu_context vs_in /\
       fmp_variant_room (SOME fmp) unit'.cu_context vs_out ==>
       ctx_sim_fuel (cfg_norm_fuel unit'.cu_context) D
         (prune_unit_fcg_unreachable unit fcg).cu_context
         unit'.cu_context vs_in vs_out /\
       o1_lowered_inv unit'.cu_context vs_out /\
       (!fuel post. run_context fuel
           (prune_unit_fcg_unreachable unit fcg).cu_context vs_in =
             Abort Revert_abort post /\ post.vs_returndata = [] ==>
         ?tpost. run_context (cfg_norm_fuel unit'.cu_context fuel)
                   unit'.cu_context vs_out = Abort Revert_abort tpost /\
                 tpost.vs_returndata = []))
Proof
  strip_tac >> drule_all o1_ctx_shape_prune >> strip_tac >>
  drule_all o1_walk_callee_first >> strip_tac >>
  fs[run_callee_first_def] >>
  drule_at (Pos (el 3)) (Q.INST [`R` |-> `o1_fn_row`] o1_schedule_stages) >>
  (impl_tac
   >- fs[o1_fn_passes_steps, o1_step_contracts_from_rows, o1_prune_every]) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `?names. callee_first names (stage 0).ctx_functions` by
    (qexists_tac `fcg_postorder fcg entry` >> gvs[]) >>
  `?vi. raw_variant fmp vi vs_out /\
    (o1_inv D 0 (stage 0) vi /\
     fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs_out ==>
     ctx_sim_fuel (cfg_norm_fuel (stage (LENGTH o1_fn_passes))) D
       (stage 0) (stage (LENGTH o1_fn_passes)) vi vs_out /\
     o1_inv D (LENGTH o1_fn_passes) (stage (LENGTH o1_fn_passes)) vs_out /\
     (!fuel post. run_context fuel (stage 0) vi = Abort Revert_abort post /\
                  post.vs_returndata = [] ==>
       ?tpost. run_context (cfg_norm_fuel (stage (LENGTH o1_fn_passes)) fuel)
          (stage (LENGTH o1_fn_passes)) vs_out = Abort Revert_abort tpost /\
          tpost.vs_returndata = []))` by
    (irule o1_walk_stages_sim_revert_empty >> fs[] >> qexists_tac `rpolicy` >>
     rpt strip_tac >> first_x_assum drule >> simp[o1_walk_view_def]) >>
  qexists_tac `vi` >> gvs[o1_inv_def, o1_fn_passes_def] >> metis_tac[]
QED

Theorem o1_pre_walk_revert_empty[local]:
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit s =
    SOME (unit', s') /\
  o1_ctx_shape unit.cu_context /\
  ALL_DISTINCT (unit_label_namespace unit) /\ ir_supply_inst_ok s /\
  dead_wf D /\ o1_run_state_ok vs /\ o1_pre_walk_inv D unit.cu_context vs /\
  run_context fuel unit.cu_context vs = Abort Revert_abort post /\
  post.vs_returndata = [] ==>
  ?tpost. run_context fuel unit'.cu_context vs = Abort Revert_abort tpost /\
          tpost.vs_returndata = []
Proof
  strip_tac >> drule o1_pre_walk_runs >> strip_tac >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) any_view
     unit.cu_context mid.cu_context /\
   o1_ctx_shape mid.cu_context /\ unit_labels_wf mid /\ ir_supply_inst_ok t` by
    (qpat_assum `run_mapped_functions _ (CFP_Simple VP_SimplifyCFG) _ _ = _`
       (mp_then (Pat `run_mapped_functions _ _ _ _ = _`) mp_tac mapped_pass_stage) >>
     simp[o1_contract_simplify_cfg_pre_walk]) >>
  `EVERY simplify_cfg_fn_ok unit.cu_context.ctx_functions` by
    (gvs[o1_pre_walk_inv_def, o1_ctx_shape_def, EVERY_MEM] >>
     rpt strip_tac >> irule simplify_cfg_fn_ok_no_phi >>
     simp[EVERY_MEM] >> metis_tac[o1_fn_shape_def]) >>
  `?m. run_context fuel mid.cu_context vs = Abort Revert_abort m /\
       m.vs_returndata = []` by metis_tac[simplify_cfg_stage_revert_empty] >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_DretDesugar) any_view
     mid.cu_context unit'.cu_context` by
    (drule_at (Pat `run_mapped_functions _ _ _ _ = _`) mapped_pass_stage >>
     simp[o1_contract_dret_desugar_pre_walk, unit_labels_wf_namespace] >>
     metis_tac[]) >>
  metis_tac[dret_desugar_stage_revert_empty]
QED

(* ===== The pipeline ===== *)

Theorem o1_pipeline_stage_facts_all_dead:
  run_venom_pipeline mem_ok calling_ok post_ok rpolicy o1_pipeline_spec unit =
    SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit ==>
  o1_ctx_shape out.po_unit.cu_context /\
  entry_fn_first out.po_unit.cu_context /\
  !fmp vs_out. o1_run_state_ok vs_out ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      !D. dead_wf D ==> (o1_pre_walk_inv D unit.cu_context vs_in /\
       fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out ==>
       ctx_sim D unit.cu_context out.po_unit.cu_context vs_in vs_out /\
       o1_lowered_inv out.po_unit.cu_context vs_out)
Proof
  strip_tac >> drule o1_driver_runs >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by metis_tac[o1_source_unit_ok_ctx_shape] >>
  `ir_supply_inst_ok (init_ir_supply unit)`
    by simp[irSupplyTheory.init_ir_supply_inst_ok] >>
  drule_all o1_pre_walk_rows >> strip_tac >>
  drule_all o1_pre_walk_sim >> strip_tac >>
  drule_at (Pos (el 6)) o1_walk_sim_all_dead >> impl_tac
  >- (gvs[] >> metis_tac[unit_labels_wf_namespace]) >> strip_tac >>
  simp[] >> conj_tac
  >- (`entry_fn_first pre.cu_context` by
        metis_tac[source_entry_first, entry_fn_first_names] >>
      `entry_fn_first
         (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context` by
        (simp[prune_unit_fcg_unreachable_def] >>
         irule entry_fn_first_filter >> simp[] >>
         metis_tac[fcg_analyze_entry_reachable, o1_ctx_shape_wf]) >>
      irule entry_fn_first_names >>
      qexists_tac `(prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context` >>
      gvs[prune_unit_fcg_unreachable_fields]) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!fmp vs_out. _` (qspecl_then [`fmp`, `vs_out`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `vs` strip_assume_tac) >>
  qexists_tac `vs` >> simp[] >> rpt strip_tac >>
  `o1_run_state_ok vs` by metis_tac[raw_variant_run_state_ok] >>
  `ctx_sim_fuel I D unit.cu_context pre.cu_context vs vs /\
   o1_walk_src_inv D pre.cu_context vs` by metis_tac[] >>
  `(!fuel vs. run_context fuel pre.cu_context vs =
      run_context fuel (prune_unit_fcg_unreachable pre
        (fcg_analyze pre.cu_context)).cu_context vs) /\
   !vs. mem_inv raw_mem_ok pre.cu_context vs ==>
     mem_inv raw_mem_ok (prune_unit_fcg_unreachable pre
       (fcg_analyze pre.cu_context)).cu_context vs` by
    (irule o1_prune_sim >> metis_tac[raw_mem_ok_ctx_free]) >>
  `o1_walk_src_inv D (prune_unit_fcg_unreachable pre
                        (fcg_analyze pre.cu_context)).cu_context vs` by
    (qpat_x_assum `o1_walk_src_inv D pre.cu_context vs` mp_tac >>
     rewrite_tac[o1_walk_src_inv_def] >> strip_tac >> conj_tac
     >- (irule o1_src_inv_prune >> metis_tac[])
     >> conj_tac >> irule o1_prune_every >> first_assum ACCEPT_TAC) >>
  `ctx_sim_fuel I D unit.cu_context
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context vs vs` by
    (irule ctx_sim_run_context_eq >> qexists_tac `pre.cu_context` >> simp[]) >>
  metis_tac[ctx_sim_trans, ctx_sim_fuel_imp_ctx_sim]
QED

(* ===== The pipeline ===== *)

Theorem o1_pipeline_stage_facts:
  run_venom_pipeline mem_ok calling_ok post_ok rpolicy o1_pipeline_spec unit =
    SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit ==>
  o1_ctx_shape out.po_unit.cu_context /\
  entry_fn_first out.po_unit.cu_context /\
  !D fmp vs_out. dead_wf D /\ o1_run_state_ok vs_out ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      (o1_pre_walk_inv D unit.cu_context vs_in /\
       fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out ==>
       ctx_sim_fuel (cfg_norm_fuel out.po_unit.cu_context) D unit.cu_context out.po_unit.cu_context vs_in vs_out /\
       o1_lowered_inv out.po_unit.cu_context vs_out)
Proof
  strip_tac >> drule o1_driver_runs >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by metis_tac[o1_source_unit_ok_ctx_shape] >>
  `ir_supply_inst_ok (init_ir_supply unit)`
    by simp[irSupplyTheory.init_ir_supply_inst_ok] >>
  drule_all o1_pre_walk_rows >> strip_tac >>
  drule_all o1_pre_walk_sim >> strip_tac >>
  drule_at (Pos (el 6)) o1_walk_sim >> impl_tac
  >- (gvs[] >> metis_tac[unit_labels_wf_namespace]) >> strip_tac >>
  simp[] >> conj_tac
  >- (`entry_fn_first pre.cu_context` by
        metis_tac[source_entry_first, entry_fn_first_names] >>
      `entry_fn_first
         (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context` by
        (simp[prune_unit_fcg_unreachable_def] >>
         irule entry_fn_first_filter >> simp[] >>
         metis_tac[fcg_analyze_entry_reachable, o1_ctx_shape_wf]) >>
      irule entry_fn_first_names >>
      qexists_tac `(prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context` >>
      gvs[prune_unit_fcg_unreachable_fields]) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!D fmp vs_out. _` (qspecl_then [`D`, `fmp`, `vs_out`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `vs` strip_assume_tac) >>
  qexists_tac `vs` >> simp[] >> strip_tac >>
  `o1_run_state_ok vs` by metis_tac[raw_variant_run_state_ok] >>
  `ctx_sim_fuel I D unit.cu_context pre.cu_context vs vs /\
   o1_walk_src_inv D pre.cu_context vs` by metis_tac[] >>
  `(!fuel vs. run_context fuel pre.cu_context vs =
      run_context fuel (prune_unit_fcg_unreachable pre
        (fcg_analyze pre.cu_context)).cu_context vs) /\
   !vs. mem_inv raw_mem_ok pre.cu_context vs ==>
     mem_inv raw_mem_ok (prune_unit_fcg_unreachable pre
       (fcg_analyze pre.cu_context)).cu_context vs` by
    (irule o1_prune_sim >> metis_tac[raw_mem_ok_ctx_free]) >>
  `o1_walk_src_inv D (prune_unit_fcg_unreachable pre
                        (fcg_analyze pre.cu_context)).cu_context vs` by
    (qpat_x_assum `o1_walk_src_inv D pre.cu_context vs` mp_tac >>
     rewrite_tac[o1_walk_src_inv_def] >> strip_tac >> conj_tac
     >- (irule o1_src_inv_prune >> metis_tac[])
     >> conj_tac >> irule o1_prune_every >> first_assum ACCEPT_TAC) >>
  `ctx_sim_fuel I D unit.cu_context
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context vs vs` by
    (irule ctx_sim_run_context_eq >> qexists_tac `pre.cu_context` >> simp[]) >>
  `ctx_sim_fuel (cfg_norm_fuel out.po_unit.cu_context o I) D unit.cu_context
     out.po_unit.cu_context vs vs_out` by
    (irule ctx_sim_fuel_trans >> metis_tac[]) >>
  fs[combinTheory.I_o_ID]
QED

Theorem o1_pipeline_sim_revert_empty:
  run_venom_pipeline mem_ok calling_ok post_ok rpolicy o1_pipeline_spec unit =
    SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit ==>
  o1_ctx_shape out.po_unit.cu_context /\
  entry_fn_first out.po_unit.cu_context /\
  !D fmp vs_out. dead_wf D /\ o1_run_state_ok vs_out ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      (o1_pre_walk_inv D unit.cu_context vs_in /\
       fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out ==>
       ctx_sim_fuel (cfg_norm_fuel out.po_unit.cu_context) D
         unit.cu_context out.po_unit.cu_context vs_in vs_out /\
       o1_lowered_inv out.po_unit.cu_context vs_out /\
       (!fuel post. run_context fuel unit.cu_context vs_in = Abort Revert_abort post /\
                    post.vs_returndata = [] ==>
         ?tpost. run_context (cfg_norm_fuel out.po_unit.cu_context fuel)
                   out.po_unit.cu_context vs_out = Abort Revert_abort tpost /\
                 tpost.vs_returndata = []))
Proof
  strip_tac >>
  `o1_ctx_shape out.po_unit.cu_context /\ entry_fn_first out.po_unit.cu_context` by
    metis_tac[o1_pipeline_stage_facts] >> simp[] >>
  drule o1_driver_runs >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by metis_tac[o1_source_unit_ok_ctx_shape] >>
  `ir_supply_inst_ok (init_ir_supply unit)`
    by simp[irSupplyTheory.init_ir_supply_inst_ok] >>
  drule_all o1_pre_walk_rows >> strip_tac >>
  drule_all o1_pre_walk_sim >> strip_tac >>
  `unit.cu_context.ctx_entry = SOME entry` by metis_tac[] >>
  drule_at (Pos (el 6)) o1_walk_sim_revert_empty >>
  simp[unit_labels_wf_namespace] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!D fmp vs_out. _` (qspecl_then [`D`, `fmp`, `vs_out`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `vs` strip_assume_tac) >>
  qexists_tac `vs` >> simp[] >> strip_tac >>
  `o1_run_state_ok vs` by metis_tac[raw_variant_run_state_ok] >>
  `ctx_sim_fuel I D unit.cu_context pre.cu_context vs vs /\
   o1_walk_src_inv D pre.cu_context vs` by metis_tac[] >>
  `(!fuel vs. run_context fuel pre.cu_context vs =
      run_context fuel (prune_unit_fcg_unreachable pre
        (fcg_analyze pre.cu_context)).cu_context vs) /\
   !vs. mem_inv raw_mem_ok pre.cu_context vs ==>
     mem_inv raw_mem_ok (prune_unit_fcg_unreachable pre
       (fcg_analyze pre.cu_context)).cu_context vs` by
    (irule o1_prune_sim >> metis_tac[raw_mem_ok_ctx_free]) >>
  `o1_walk_src_inv D (prune_unit_fcg_unreachable pre
                        (fcg_analyze pre.cu_context)).cu_context vs` by
    (qpat_x_assum `o1_walk_src_inv D pre.cu_context vs` mp_tac >>
     rewrite_tac[o1_walk_src_inv_def] >> strip_tac >> conj_tac
     >- (irule o1_src_inv_prune >> metis_tac[])
     >> conj_tac >> irule o1_prune_every >> first_assum ACCEPT_TAC) >>
  `ctx_sim_fuel I D unit.cu_context
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context vs vs` by
    (irule ctx_sim_run_context_eq >> qexists_tac `pre.cu_context` >> simp[]) >>
  `ctx_sim_fuel (cfg_norm_fuel out.po_unit.cu_context o I) D unit.cu_context
     out.po_unit.cu_context vs vs_out` by
    (irule ctx_sim_fuel_trans >> metis_tac[]) >>
  fs[combinTheory.I_o_ID] >> rpt strip_tac >>
  `?m. run_context fuel pre.cu_context vs = Abort Revert_abort m /\
       m.vs_returndata = []` by
    (irule o1_pre_walk_revert_empty >> metis_tac[]) >>
  metis_tac[]
QED


(* TEMPORARILY CHEATED - new statement for exact revert bytes; proof to do *)

Theorem o1_walk_sim_revert_payload[local]:
  fcg = fcg_analyze unit.cu_context /\ o1_ctx_shape unit.cu_context /\
  unit.cu_context.ctx_entry = SOME entry /\
  reachable_fcg_acyclic unit.cu_context fcg /\
  ALL_DISTINCT (unit_label_namespace unit) /\
  run_callee_first rpolicy o1_fn_passes (fcg_postorder fcg entry)
    (prune_unit_fcg_unreachable unit fcg) s = SOME (unit', s') /\
  ir_supply_inst_ok s /\ EVERY (o1_fn_row 0) unit.cu_context.ctx_functions ==>
  !D fmp vs_out. dead_wf D /\ o1_run_state_ok vs_out ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      (o1_walk_src_inv D (prune_unit_fcg_unreachable unit fcg).cu_context vs_in /\
       fmp_variant_room (SOME fmp) unit'.cu_context vs_out ==>
       ctx_sim_fuel (cfg_norm_fuel unit'.cu_context) D
         (prune_unit_fcg_unreachable unit fcg).cu_context
         unit'.cu_context vs_in vs_out /\
       o1_lowered_inv unit'.cu_context vs_out /\
       (!fuel post. run_context fuel
           (prune_unit_fcg_unreachable unit fcg).cu_context vs_in =
             Abort Revert_abort post ==>
         ?tpost. run_context (cfg_norm_fuel unit'.cu_context fuel)
                   unit'.cu_context vs_out = Abort Revert_abort tpost /\
                 tpost.vs_returndata = post.vs_returndata))
Proof
  strip_tac >> drule_all o1_ctx_shape_prune >> strip_tac >>
  drule_all o1_walk_callee_first >> strip_tac >>
  fs[run_callee_first_def] >>
  drule_at (Pos (el 3)) (Q.INST [`R` |-> `o1_fn_row`] o1_schedule_stages) >>
  (impl_tac
   >- fs[o1_fn_passes_steps, o1_step_contracts_from_rows, o1_prune_every]) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `?names. callee_first names (stage 0).ctx_functions` by
    (qexists_tac `fcg_postorder fcg entry` >> gvs[]) >>
  `?vi. raw_variant fmp vi vs_out /\
    (o1_inv D 0 (stage 0) vi /\
     fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs_out ==>
     ctx_sim_fuel (cfg_norm_fuel (stage (LENGTH o1_fn_passes))) D
       (stage 0) (stage (LENGTH o1_fn_passes)) vi vs_out /\
     o1_inv D (LENGTH o1_fn_passes) (stage (LENGTH o1_fn_passes)) vs_out /\
     (!fuel post. run_context fuel (stage 0) vi = Abort Revert_abort post ==>
       ?tpost. run_context (cfg_norm_fuel (stage (LENGTH o1_fn_passes)) fuel)
          (stage (LENGTH o1_fn_passes)) vs_out = Abort Revert_abort tpost /\
          tpost.vs_returndata = post.vs_returndata))` by
    (irule o1_walk_stages_sim_revert_payload >> fs[] >> qexists_tac `rpolicy` >>
     rpt strip_tac >> first_x_assum drule >> simp[o1_walk_view_def]) >>
  qexists_tac `vi` >> gvs[o1_inv_def, o1_fn_passes_def] >> metis_tac[]
QED

Theorem o1_pre_walk_revert_payload:
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit s =
    SOME (pre, s') /\
  o1_ctx_shape unit.cu_context /\
  ALL_DISTINCT (unit_label_namespace unit) /\ ir_supply_inst_ok s /\
  o1_initial_state_ok vs /\ o1_pre_walk_inv D unit.cu_context vs /\
  run_context fuel unit.cu_context vs = Abort Revert_abort post ==>
  ?tpost. run_context fuel pre.cu_context vs = Abort Revert_abort tpost /\
          tpost.vs_returndata = post.vs_returndata
Proof
  strip_tac >> drule o1_pre_walk_runs >> strip_tac >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) any_view
     unit.cu_context mid.cu_context /\
   o1_ctx_shape mid.cu_context /\ unit_labels_wf mid /\ ir_supply_inst_ok t` by
    (qpat_assum `run_mapped_functions _ (CFP_Simple VP_SimplifyCFG) _ _ = _`
       (mp_then (Pat `run_mapped_functions _ _ _ _ = _`) mp_tac mapped_pass_stage) >>
     simp[o1_contract_simplify_cfg_pre_walk]) >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_DretDesugar) any_view
     mid.cu_context pre.cu_context` by
    (qpat_assum `run_mapped_functions _ (CFP_Simple VP_DretDesugar) _ _ = _`
       (mp_then (Pat `run_mapped_functions _ _ _ _ = _`) mp_tac mapped_pass_stage) >>
     simp[o1_contract_dret_desugar_pre_walk, unit_labels_wf_namespace]) >>
  `pre.cu_context = mid.cu_context` by metis_tac[dret_desugar_stage_identity] >>
  `EVERY simplify_cfg_fn_ok unit.cu_context.ctx_functions` by
    (gvs[o1_ctx_shape_def, o1_pre_walk_inv_def, EVERY_MEM] >>
     rpt strip_tac >> irule simplify_cfg_fn_ok_no_phi >>
     simp[EVERY_MEM] >> metis_tac[o1_fn_shape_def]) >>
  fs[] >> irule simplify_cfg_stage_revert_payload >>
  metis_tac[]
QED

Theorem o1_pipeline_sim_revert_payload:
  run_venom_pipeline mem_ok calling_ok post_ok rpolicy o1_pipeline_spec unit =
    SOME out /\
  o1_source_unit_ok unit /\ unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit ==>
  o1_ctx_shape out.po_unit.cu_context /\
  entry_fn_first out.po_unit.cu_context /\
  !D fmp vs_out. dead_wf D /\ o1_run_state_ok vs_out ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      (o1_pre_walk_inv D unit.cu_context vs_in /\
       fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out ==>
       ctx_sim_fuel (cfg_norm_fuel out.po_unit.cu_context) D
         unit.cu_context out.po_unit.cu_context vs_in vs_out /\
       o1_lowered_inv out.po_unit.cu_context vs_out /\
       (!fuel post. run_context fuel unit.cu_context vs_in = Abort Revert_abort post ==>
         ?tpost. run_context (cfg_norm_fuel out.po_unit.cu_context fuel)
                   out.po_unit.cu_context vs_out = Abort Revert_abort tpost /\
                 tpost.vs_returndata = post.vs_returndata))
Proof
  strip_tac >>
  `o1_ctx_shape out.po_unit.cu_context /\ entry_fn_first out.po_unit.cu_context` by
    metis_tac[o1_pipeline_stage_facts] >> simp[] >>
  drule o1_driver_runs >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by metis_tac[o1_source_unit_ok_ctx_shape] >>
  `ir_supply_inst_ok (init_ir_supply unit)`
    by simp[irSupplyTheory.init_ir_supply_inst_ok] >>
  drule_all o1_pre_walk_rows >> strip_tac >>
  drule_all o1_pre_walk_sim >> strip_tac >>
  `unit.cu_context.ctx_entry = SOME entry` by metis_tac[] >>
  drule_at (Pos (el 6)) o1_walk_sim_revert_payload >>
  simp[unit_labels_wf_namespace] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!D fmp vs_out. _` (qspecl_then [`D`, `fmp`, `vs_out`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `vs` strip_assume_tac) >>
  qexists_tac `vs` >> simp[] >> strip_tac >>
  `o1_run_state_ok vs` by metis_tac[raw_variant_run_state_ok] >>
  `ctx_sim_fuel I D unit.cu_context pre.cu_context vs vs /\
   o1_walk_src_inv D pre.cu_context vs` by metis_tac[] >>
  `(!fuel vs. run_context fuel pre.cu_context vs =
      run_context fuel (prune_unit_fcg_unreachable pre
        (fcg_analyze pre.cu_context)).cu_context vs) /\
   !vs. mem_inv raw_mem_ok pre.cu_context vs ==>
     mem_inv raw_mem_ok (prune_unit_fcg_unreachable pre
       (fcg_analyze pre.cu_context)).cu_context vs` by
    (irule o1_prune_sim >> metis_tac[raw_mem_ok_ctx_free]) >>
  `o1_walk_src_inv D (prune_unit_fcg_unreachable pre
                        (fcg_analyze pre.cu_context)).cu_context vs` by
    (qpat_x_assum `o1_walk_src_inv D pre.cu_context vs` mp_tac >>
     rewrite_tac[o1_walk_src_inv_def] >> strip_tac >> conj_tac
     >- (irule o1_src_inv_prune >> metis_tac[])
     >> conj_tac >> irule o1_prune_every >> first_assum ACCEPT_TAC) >>
  `ctx_sim_fuel I D unit.cu_context
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context vs vs` by
    (irule ctx_sim_run_context_eq >> qexists_tac `pre.cu_context` >> simp[]) >>
  `ctx_sim_fuel (cfg_norm_fuel out.po_unit.cu_context o I) D unit.cu_context
     out.po_unit.cu_context vs vs_out` by
    (irule ctx_sim_fuel_trans >> metis_tac[]) >>
  fs[combinTheory.I_o_ID] >> rpt strip_tac >>
  `o1_initial_state_ok vs` by fs[o1_run_state_ok_def] >>
  drule_all o1_pre_walk_revert_payload >> strip_tac >>
  `run_context fuel (prune_unit_fcg_unreachable pre
     (fcg_analyze pre.cu_context)).cu_context vs = Abort Revert_abort tpost` by
    metis_tac[] >>
  first_x_assum drule >> simp[]
QED

Theorem o1_ctx_shape_unit_shape_ok:
  o1_ctx_shape unit.cu_context /\ entry_fn_first unit.cu_context ==>
  unit_shape_ok unit
Proof
  strip_tac >>
  `EVERY (o1_fn_shape unit.cu_context) unit.cu_context.ctx_functions` by
    gvs[o1_ctx_shape_def] >>
  drule_all entry_shape_from_members >>
  simp[unit_shape_ok_def] >>
  gvs[EVERY_MEM, o1_fn_shape_def]
QED
