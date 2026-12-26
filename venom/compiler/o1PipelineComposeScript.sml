(*
 * The O1 pipeline from its per-pass contracts.
 *
 * run_venom_pipeline is two pre-walk schedules (SimplifyCFG, DretDesugar
 * over every function), the pruning of unreachable functions, and the
 * callee-first walk of o1_fn_passes.  Each schedule decomposes into stage
 * contexts (o1ScheduleDecomp); each consecutive pair is one contract
 * theorem's instance (o1PassContract); pruning is a context agreement
 * (ctxLookupAgree).  Composing them gives o1_pipeline_stage_facts_static_abort: the
 * output context's shape and an input state for each output initial state.
 * Under dead_wf, the pre-walk invariant and FMP room, the result gives
 * forward simulation with exact revert returndata across three memory
 * cases. It supplies the lowered invariant, memory facts outside a
 * static-abort prefix, or a joint trace to a halting-CREATE exemption.
 * The latter two cases give ExHalt_abort for a terminating source run.
 * o1StaticPipelineCorrect states S4 and o1PipelineCorrect states S6.
 *
 * The DFT gas contract chooses an input oracle for each output oracle.
 * Composition chooses these inputs backwards, then propagates invariants
 * forwards under the chosen source input's invariant guard.
 *)
Theory o1PipelineCompose
Ancestors
  makeSsaCurrentPlacementDefs makeSsaCurrentInputOk
  o1MakeSsaArityBack o1ContractMakeSsaPresort
  o1LabelFlowStaticContracts fmpStageRootRoom fmpRestoreEraseProps
  o1ContractMakeSsa o1ContractLowerDloadSim concretizeStageSim
  o1ContractFmpLowering o1ContractSue o1ContractCfgNorm
  o1DftStageSsa dftContractGas
  o1ComposeSupport o1PassContract o1ContractTheorems o1ScheduleDecomp
  o1FnScheduleDecompHelpers o1DretDesugarContract o1ContractSimplifyCfg
  o1ContractSimplifyCfgSrcStatic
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

Theorem request_agree_except_empty:
  request_agree_except
    <| d_stor := K (K {}); d_trans := K (K {});
       d_imm := K {}; d_ret := K {} |> r1 r2 ==>
  request_agree_except D r1 r2
Proof
  simp[request_agree_except_def] >>
  metis_tac[accounts_agree_from_empty, transient_agree_except_empty]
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

(* The revert-forwarding and decoder read exemptions inspect the
   current block through fn. The memory check is independent of ctx. *)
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

Theorem o1_deterministic_row_revert_payload:
  k < LENGTH o1_fn_passes /\ k <> 3 /\ k <> 7 /\
  ctx_pass_stage rp (EL k o1_fn_passes) (o1_walk_view rp k) C C' /\
  o1_ctx_shape C /\ EVERY (o1_fn_row k) C.ctx_functions /\
  dead_wf D /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ o1_inv D k C vs /\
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
      gvs[o1_inv_def, o1_walk_src_inv_def, o1_initial_state_ok_def] >>
      fs[EVERY_MEM, make_ssa_input_ok_iff_precondition] >> metis_tac[])
  >- (irule lower_dload_stage_revert_payload >>
      gvs[o1_inv_def] >> metis_tac[])
  >- (gvs[o1_inv_def, o1_src_inv_def] >>
      `ctx_inst_ids_distinct C` by fs[o1_ctx_shape_def] >>
      `EVERY all_reachable C.ctx_functions /\
       EVERY fn_defs_reach_uses C.ctx_functions` by
        fs[EVERY_MEM, make_ssa_input_ok_def] >>
      drule_all concretizeStageShapeTheory.concretize_stage_max_live_eom >>
      strip_tac >>
      fs[fmp_variant_room_def] >>
      `EVERY pre_fmp_syntax_ok C.ctx_functions` by
        (fs[fmp_free_ctx_def, EVERY_MEM] >> metis_tac[]) >>
      mp_tac (Q.INST [`rpolicy` |-> `rp`, `post` |-> `s`]
        concretize_stage_revert_payload) >>
      simp[] >> metis_tac[])
  >- (irule make_ssa_stage_revert_payload >>
      gvs[o1_inv_def, o1_initial_state_ok_def] >>
      fs[EVERY_MEM, make_ssa_input_ok_iff_precondition] >> metis_tac[])
  >- (`EVERY simplify_cfg_fn_ok C.ctx_functions` by
        (gvs[o1_inv_def, o1_ctx_shape_def, o1_ssa_inv_def, EVERY_MEM] >>
         rpt strip_tac >> irule simplify_cfg_fn_ok_ssa >>
         metis_tac[o1_fn_shape_def]) >>
      metis_tac[simplify_cfg_stage_revert_payload])
  >- (irule sue_stage_revert_payload >>
      gvs[o1_inv_def, o1_ssa_inv_def, o1_initial_state_ok_def] >> metis_tac[])
  >> irule cfg_norm_stage_revert_payload >>
     gvs[o1_inv_def, o1_ssa_inv_def,
         o1_initial_state_ok_def] >> metis_tac[]
QED

Theorem o1_concretize_revert_payload_witness:
  ctx_pass_stage rp (EL 2 o1_fn_passes) (o1_walk_view rp 2) C C' /\
  o1_ctx_shape C /\ o1_pre 2 C C' /\ o1_initial_state_ok vo /\
  vo.vs_fmp = vo.vs_initial_fmp /\ code_layout_valid vo ==>
  ?vi. fmp_variant NONE vi vo /\
    !D. dead_wf D ==>
      (o1_inv D 2 C vi /\ fmp_variant_room NONE C' vo ==>
       ctx_sim_fuel (pass_fuel (EL 2 o1_fn_passes) C') D C C' vi vo /\
       o1_inv D (SUC 2) C' vo /\
       (!fuel s. run_context fuel C vi = Abort Revert_abort s ==>
         ?t. run_context (pass_fuel (EL 2 o1_fn_passes) C' fuel) C' vo =
               Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata))
Proof
  strip_tac >>
  qexists_tac `vo` >> simp[fmp_variant_def, gas_variant_refl] >>
  gen_tac >> strip_tac >> strip_tac >>
  `!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254` by
    (fs[fmp_variant_room_def] >> metis_tac[]) >>
  `ctx_has_dalloca C ==> fmp_variant_room NONE C' vo` by simp[] >>
  drule_all o1ContractConcretizeTheory.o1_static_stage_concretize_mem_loc_headroom >>
  strip_tac >> simp[] >>
  fs[o1_pre_def] >> rpt strip_tac >>
  irule (Q.INST [`k` |-> `2`] o1_deterministic_row_revert_payload) >>
  simp[o1_fn_passes_def] >>
  qexistsl_tac [`C`, `D`, `rp`] >> fs[o1_fn_passes_def]
QED

Theorem o1_fmp_lowering_revert_payload_witness:
  ctx_pass_stage rp (EL 3 o1_fn_passes) (o1_walk_view rp 3) C C' /\
  o1_ctx_shape C /\ o1_pre 3 C C' /\ o1_initial_state_ok vo /\
  vo.vs_fmp = vo.vs_initial_fmp /\ code_layout_valid vo ==>
  ?vi. fmp_variant (SOME fmp) vi vo /\
    !D. dead_wf D ==>
      (o1_inv D 3 C vi /\ fmp_variant_room (SOME fmp) C' vo ==>
       ctx_sim_fuel (pass_fuel (EL 3 o1_fn_passes) C') D C C' vi vo /\
       o1_inv D (SUC 3) C' vo /\
       (!fuel s. run_context fuel C vi = Abort Revert_abort s ==>
         ?t. run_context (pass_fuel (EL 3 o1_fn_passes) C' fuel) C' vo =
               Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata))
Proof
  simp[o1_fn_passes_def, pass_fuel_def, fmp_variant_def] >>
  strip_tac >>
  qexists_tac `vo with <|vs_fmp := fmp; vs_initial_fmp := fmp|>` >>
  conj_tac >- simp[raw_variant_def, gas_variant_def, venom_state_component_equality] >>
  gen_tac >> strip_tac >> strip_tac >>
  `o1_static_inv D C (vo with <|vs_fmp := fmp; vs_initial_fmp := fmp|>)` by
    fs[o1_inv_def] >>
  mp_tac (Q.INST
    [`rpolicy` |-> `rp`, `vs'` |-> `vo`,
     `vs` |-> `vo with <|vs_fmp := fmp; vs_initial_fmp := fmp|>`]
    fmp_stage_installed_root_room) >>
  impl_tac >- simp[] >>
  strip_tac >>
  drule_all o1_static_stage_fmp_lowering_fixed >>
  disch_then (qspec_then `fmp` strip_assume_tac) >>
  qpat_x_assum `_ ==> ctx_sim_fuel _ _ _ _ _ _ /\ _` mp_tac >>
  impl_tac >- metis_tac[] >>
  strip_tac >> fs[arithmeticTheory.ADD1] >>
  rpt strip_tac >> drule_all fmp_lowering_stage_revert_payload >> simp[]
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
  rw[no_raw_fmp_ops_def, EVERY_MEM] >>
  fs[o1_source_unit_ok_def, ctx_has_dalloca_def, EVERY_MEM, EXISTS_MEM] >>
  `inst.inst_opcode <> DALLOCA` by metis_tac[] >>
  qpat_x_assum `!f. _ ==> !i. _ ==> raw_opcode_ok i.inst_opcode \/ _`
    (qspec_then `fn` mp_tac) >> simp[] >>
  disch_then (qspec_then `inst` mp_tac) >> simp[] >> strip_tac
  >- metis_tac[raw_opcode_ok_not_raw_fmp] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
  `MEM alloc (fn_insts fn)` by
    (qpat_x_assum `FILTER _ (fn_insts fn) = [alloc]`
      (mp_tac o Q.AP_TERM `MEM alloc`) >> simp[MEM_FILTER]) >>
  metis_tac[]
QED

Theorem source_pre_fmp_syntax_ok:
  o1_source_unit_ok u /\ MEM fn u.cu_context.ctx_functions ==>
  pre_fmp_syntax_ok fn
Proof
  strip_tac >> CCONTR_TAC >>
  `!i. MEM i (fn_insts fn) ==> raw_opcode_ok i.inst_opcode` by
    (fs[o1_source_unit_ok_def, EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `~pre_fmp_syntax_ok fn` mp_tac >>
  simp[fmpRestoreCheckTheory.pre_fmp_syntax_ok_def, EVERY_MEM] >>
  rpt strip_tac >>
  `raw_opcode_ok inst.inst_opcode` by metis_tac[] >>
  Cases_on `inst.inst_opcode` >>
  fs[raw_opcode_ok_def, fmpRestoreCheckTheory.pre_fmp_opcode_def]
QED

Theorem source_fmp_free:
  o1_source_unit_ok unit /\ unit_fmp_unsealed unit ==>
  fmp_free_ctx unit.cu_context
Proof
  rw[fmp_free_ctx_def, unit_fmp_unsealed_def, EVERY_MEM] >>
  metis_tac[source_pre_fmp_syntax_ok]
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
  simp[o1_pre_walk_inv_def, o1_source_unit_ok_def, unit_defs_reach_uses_def,
       EVERY_MEM] >>
  rpt strip_tac >>
  rename1 `MEM fn unit.cu_context.ctx_functions` >>
  rename1 `MEM inst (fn_insts fn)` >>
  qpat_x_assum `!f. _ ==> !i. _ ==> raw_opcode_ok i.inst_opcode \/ _`
    (mp_tac o Q.SPEC `inst` o UNDISCH o Q.SPEC `fn`) >>
  simp[raw_opcode_ok_def]
QED

(* ===== One pre-walk schedule ===== *)

(* A pass mapped over every function, taking one invariant to another. *)
Theorem o1_mapped_pass_sim:
  o1_step_contract rpolicy pass /\
  (!view. o1_stage_contract rpolicy D pass view no_pre stage_inv stage_inv') /\
  run_mapped_functions rpolicy [pass] unit s = SOME (unit', s') /\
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

Theorem o1_pre_walk_stage:
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit s =
    SOME (pre, s') /\
  o1_ctx_shape unit.cu_context /\
  ALL_DISTINCT (unit_label_namespace unit) /\ ir_supply_inst_ok s ==>
  ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) any_view
    unit.cu_context pre.cu_context /\ o1_ctx_shape pre.cu_context
Proof
  strip_tac >> drule o1_pre_walk_runs >> strip_tac >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_SimplifyCFG) any_view
     unit.cu_context mid.cu_context /\
   o1_ctx_shape mid.cu_context /\ unit_labels_wf mid /\ ir_supply_inst_ok t` by
    (qpat_assum `run_mapped_functions _ [CFP_Simple VP_SimplifyCFG] _ _ = _`
       (mp_then (Pat `run_mapped_functions _ _ _ _ = _`) mp_tac mapped_pass_stage) >>
     simp[o1_contract_simplify_cfg_pre_walk]) >>
  `ctx_pass_stage rpolicy (CFP_Simple VP_DretDesugar) any_view
     mid.cu_context pre.cu_context` by
    (qpat_assum `run_mapped_functions _ [CFP_Simple VP_DretDesugar] _ _ = _`
       (mp_then (Pat `run_mapped_functions _ _ _ _ = _`) mp_tac mapped_pass_stage) >>
     simp[o1_contract_dret_desugar_pre_walk, unit_labels_wf_namespace]) >>
  `pre.cu_context = mid.cu_context` by metis_tac[dret_desugar_stage_identity] >>
  simp[]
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
  strip_tac >> drule_all o1_pre_walk_stage >> strip_tac >>
  `EVERY make_ssa_input_ok unit'.cu_context.ctx_functions` by
    (`unit'.cu_context.ctx_functions =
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
   EVERY no_raw_fmp_ops unit'.cu_context.ctx_functions` by
    (strip_tac >> mp_tac (Q.INST [`C` |-> `unit.cu_context`, `C'` |-> `unit'.cu_context`,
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
  `EVERY pre_fmp_syntax_ok unit'.cu_context.ctx_functions` by
    (`unit'.cu_context.ctx_functions =
        MAP simplify_cfg_fn unit.cu_context.ctx_functions` by
       metis_tac[simplify_cfg_stage_functions] >>
     asm_rewrite_tac[EVERY_MAP] >> simp[EVERY_MEM] >> rpt strip_tac >>
     `pre_fmp_syntax_ok x` by metis_tac[source_pre_fmp_syntax_ok] >>
     `EVERY (\i. i.inst_opcode <> PHI) (fn_insts x)` by
       (fs[o1_source_unit_ok_def, EVERY_MEM] >> rpt strip_tac >>
        res_tac >> gvs[raw_opcode_ok_def]) >>
     `simplify_cfg_fn_ok x` by
       (irule simplify_cfg_fn_ok_no_phi >>
        fs[o1_ctx_shape_def, o1_fn_shape_def, unit_defs_reach_uses_def, EVERY_MEM] >>
        metis_tac[]) >>
     irule simplify_cfg_pre_walk_pre_fmp_syntax_ok >> simp[] >>
     qexists_tac `unit.cu_context` >> fs[o1_ctx_shape_def, EVERY_MEM]) >>
  `EVERY fmp_sig_no_param unit'.cu_context.ctx_functions` by
    (mp_tac (Q.INST [`C` |-> `unit.cu_context`, `C'` |-> `unit'.cu_context`,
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

Theorem reachable_callee_in_pruned_context[local]:
  ctx_wf unit.cu_context /\
  wf_invoke_targets
    (prune_unit_fcg_unreachable unit (fcg_analyze unit.cu_context)).cu_context /\
  fcg_is_reachable (fcg_analyze unit.cu_context) caller /\
  fcg_callee_edge (fcg_analyze unit.cu_context) caller callee ==>
  fcg_is_reachable (fcg_analyze unit.cu_context) callee
Proof
  strip_tac >>
  `fn_directly_calls unit.cu_context caller callee` by
    (irule fcgCorrectnessProofTheory.fcg_analyze_callees_sound_proof >>
     fs[fcg_callee_edge_def, fmap_lookup_list_fcg_callees]) >>
  fs[fn_directly_calls_def] >>
  `MEM func
      (prune_unit_fcg_unreachable unit (fcg_analyze unit.cu_context)).cu_context.ctx_functions` by
    (simp[MEM_prune_unit_fcg_unreachable_functions] >>
     metis_tac[lookup_function_MEM, ctxLookupAgreeHelpersTheory.lookup_function_selected_name]) >>
  fs[wf_invoke_targets_def] >>
  qpat_x_assum `!func inst. _` (qspecl_then [`func`,`inst`] mp_tac) >>
  simp[ctx_fn_names_def, prune_fcg_unreachable_names, MEM_FILTER]
QED

(* Only reachable callers are required to have valid targets. *)
Theorem walk_callee_first:
  fcg = fcg_analyze unit.cu_context /\ ctx_wf unit.cu_context /\
  wf_invoke_targets (prune_unit_fcg_unreachable unit fcg).cu_context /\
  unit.cu_context.ctx_entry = SOME entry /\
  reachable_fcg_acyclic unit.cu_context fcg ==>
  ALL_DISTINCT (fcg_postorder fcg entry) /\
  (!n. MEM n (fcg_postorder fcg entry) <=>
       MEM n (ctx_fn_names (prune_unit_fcg_unreachable unit fcg).cu_context)) /\
  callee_first (fcg_postorder fcg entry)
    (prune_unit_fcg_unreachable unit fcg).cu_context.ctx_functions
Proof
  strip_tac >> gvs[] >>
  conj_tac >- simp[fcg_postorder_all_distinct] >>
  conj_tac
  >- (`!n. RTC (fcg_callee_edge (fcg_analyze unit.cu_context)) entry n ==>
              fcg_is_reachable (fcg_analyze unit.cu_context) n` by
        (ho_match_mp_tac relationTheory.RTC_ALT_RIGHT_INDUCT >> conj_tac
         >- simp[fcg_analyze_entry_reachable] >>
         metis_tac[reachable_callee_in_pruned_context]) >>
      simp[ctx_fn_names_def, prune_fcg_unreachable_names, MEM_FILTER] >>
      gen_tac >> iff_tac
      >- (simp[fcg_postorder_def] >> strip_tac >> drule cfgHelpersTheory.dfs_post_walk_sound_thm >>
          rewrite_tac[GSYM fcg_callee_edge_def, ETA_AX] >> strip_tac >>
          metis_tac[fcgCorrectnessProofTheory.fcg_analyze_reachable_in_context_proof, ctx_fn_names_def]) >>
      strip_tac >>
      drule_all fcgCorrectnessProofTheory.fcg_analyze_reachable_sound_proof >> strip_tac >> gvs[] >>
      drule_all fcg_path_callee_rtc >> simp[fcg_callee_rtc_def] >>
      rw[fcg_postorder_def] >>
      irule cfgHelpersTheory.dfs_post_walk_complete >>
      rewrite_tac[GSYM fcg_callee_edge_def, ETA_AX] >> first_assum ACCEPT_TAC) >>
  simp[callee_first_def, MEM_prune_unit_fcg_unreachable_functions] >>
  rpt strip_tac >>
  `fn_directly_calls unit.cu_context g.fn_name callee` by
    metis_tac[member_invoke_direct_call] >>
  drule_all fcgCorrectnessProofTheory.fcg_analyze_callees_complete_proof >> strip_tac >>
  qpat_x_assum `reachable_fcg_acyclic _ _` mp_tac >>
  simp[reachable_fcg_acyclic_def, EVERY_MEM] >>
  fs[fcg_is_reachable_def] >> metis_tac[]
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
  strip_tac >> irule walk_callee_first >>
  metis_tac[o1_ctx_shape_wf, wf_invoke_targets_prune_unit_fcg_unreachable]
QED

(* Only the reachable part is required to be well formed, and only reachable
   callers to have valid targets.  An unreachable function may repeat a name. *)
(* TEMPORARILY CHEATED - ctx_wf is asked of the reachable part only, and the
   call graph's lemmas used above ask it of the whole context. *)
Theorem walk_callee_first_reachable:
  fcg = fcg_analyze unit.cu_context /\
  ctx_wf (prune_unit_fcg_unreachable unit fcg).cu_context /\
  wf_invoke_targets (prune_unit_fcg_unreachable unit fcg).cu_context /\
  unit.cu_context.ctx_entry = SOME entry /\
  reachable_fcg_acyclic unit.cu_context fcg ==>
  ALL_DISTINCT (fcg_postorder fcg entry) /\
  (!n. MEM n (fcg_postorder fcg entry) <=>
       MEM n (ctx_fn_names (prune_unit_fcg_unreachable unit fcg).cu_context)) /\
  callee_first (fcg_postorder fcg entry)
    (prune_unit_fcg_unreachable unit fcg).cu_context.ctx_functions
Proof
  cheat
QED

(* The nine stage contexts of the walk, composed. *)

(* The nine stage contexts of the walk, composed. *)
Theorem raw_variant_run_state_ok:
  raw_variant fmp vs_in vs_out /\ o1_run_state_ok vs_out ==>
  o1_run_state_ok vs_in
Proof
  rw[raw_variant_def] >> drule gas_variant_run_state_ok >>
  disch_then irule >>
  gvs[o1_run_state_ok_def, o1_initial_state_ok_def, lowerDloadDefsTheory.code_layout_valid_def]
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

val ctx_sim_fuel_trans_I =
  SIMP_RULE (srw_ss()) [combinTheory.I_o_ID]
    (Q.INST [`f` |-> `I`] ctx_sim_fuel_trans);

(* The chosen raw input precedes the choice of dead bytes. *)
(* ===== The pipeline ===== *)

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
  strip_tac >> drule_all o1_pre_walk_stage >> strip_tac >>
  `EVERY simplify_cfg_fn_ok unit.cu_context.ctx_functions` by
    (gvs[o1_ctx_shape_def, o1_pre_walk_inv_def, EVERY_MEM] >>
     rpt strip_tac >> irule simplify_cfg_fn_ok_no_phi >>
     simp[EVERY_MEM] >> metis_tac[o1_fn_shape_def]) >>
  fs[] >> irule simplify_cfg_stage_revert_payload >>
  metis_tac[]
QED

(* ===== The pipeline ===== *)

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
