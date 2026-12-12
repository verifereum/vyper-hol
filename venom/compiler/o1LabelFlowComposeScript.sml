Theory o1LabelFlowCompose
Ancestors
  o1LabelFlowMiddle o1LabelFlowLateContracts
  o1PipelineCorrect o1PipelineCompose o1ScheduleDecomp
  o1PartialSchedule o1FnScheduleDecompHelpers o1ComposeSupport
  venomPassSchedule list irSupply venomPipelineRunner fcgPruning
  codegenSymRel o1LabelFlowSourceBoundary o1LabelFlowSourceSsaStep
  o1LabelFlowLowerDload o1LabelFlowMiddleConcretize o1LabelFlowMiddleFmp venomInst
  concretizeMemLocDefs venomPassDispatcher o1PassContract lowerDloadMakeSsaInput
  o1ContractMakeSsaReplay o1LabelFlowMiddleSsaAssembly unitShapeDefs
  o1LabelFlowSourcePreWalk
  venomFnScheduleRunnerProps o1LabelFlowStaticContracts
  venomPassDispatcherProps concretizeStageShape
  fmpStepBridge fmpStepContract o1ContractLowerDload lowerDloadDefs

(* A named runner invariant avoids repeating the three phase boundaries in
   every contract. It adds no assumptions to the source or pass contracts. *)
Definition label_flow_row_extra_def:
  label_flow_row_extra ctx k f <=>
    fmp_sig_no_param f /\ (k <= 3 ==> no_raw_fmp_ops f) /\
    label_flow_ok (ctx with ctx_functions := [f]) /\
    (k <= 1 ==> !i. MEM i (fn_insts f) ==>
      ~MEM (Label "code_end") i.inst_operands) /\
    (2 <= k /\ k <= 4 ==> middle_code_end_lifetime f)
End

Theorem label_flow_singleton_context:
  label_flow_ok (C with ctx_functions := [f]) <=>
  label_flow_ok (D with ctx_functions := [f])
Proof
  simp[label_flow_ok_def]
QED

Theorem compose_first_ssa[local]:
  fn_pass_step rp (CFP_Simple VP_MakeSSA) observed s f out /\
  o1_ctx_shape observed.cu_context /\ ir_supply_inst_ok s /\
  o1_fn_row 0 f /\ label_flow_row_extra ctx 0 f ==>
  label_flow_row_extra ctx 1 out.fpo_function
Proof
  strip_tac >>
  `fmp_sig_no_param out.fpo_function` by
    (drule fn_pass_step_fmp_sig_no_param >>
     fs[label_flow_row_extra_def, fn_pass_tag_def] >> metis_tac[]) >>
  `no_raw_fmp_ops out.fpo_function` by
    (irule (Q.INST [`tag` |-> `VP_MakeSSA`, `rpolicy` |-> `rp`,
                     `fn` |-> `f`, `unit` |-> `observed`, `s` |-> `s`]
       execute_configured_fn_pass_o1_suffix_no_raw_fmp_ops) >>
     fs[label_flow_row_extra_def, fn_pass_step_def] >> metis_tac[]) >>
  fs[label_flow_row_extra_def] >>
  `!i. MEM i (fn_insts f) ==> i.inst_opcode <> CODESIZE /\
    (i.inst_opcode = CODECOPY ==>
      ?dst sz. i.inst_operands = [dst; Label "runtime_begin"; sz])` by
    metis_tac[label_flow_ok_seed_free_function] >>
  drule_all first_make_ssa_step_seed_free_flow >> strip_tac >>
  metis_tac[label_flow_ok_seed_free_function]
QED

Theorem compose_lower_dload[local]:
  fn_pass_step rp (CFP_Simple VP_LowerDload) observed s f out /\
  label_flow_row_extra ctx 1 f ==>
  label_flow_row_extra ctx 2 out.fpo_function
Proof
  strip_tac >>
  `fmp_sig_no_param out.fpo_function` by
    (drule fn_pass_step_fmp_sig_no_param >>
     fs[label_flow_row_extra_def, fn_pass_tag_def] >> metis_tac[]) >>
  `no_raw_fmp_ops out.fpo_function` by
    (drule lower_dload_step_supply >> strip_tac >>
     fs[label_flow_row_extra_def, no_raw_fmp_ops_def] >> rpt strip_tac >>
     drule_all lower_dload_function_supply_member >> strip_tac >>
     rename1 `lower_dload_inst_supply u oldi = (ys,v)` >>
     Cases_on `oldi.inst_opcode = DLOAD` >>
     Cases_on `oldi.inst_opcode = DLOADBYTES` >>
     gvs[lower_dload_inst_supply_def, AllCaseEqs(), is_raw_fmp_opcode_def] >>
     metis_tac[]) >>
  fs[label_flow_row_extra_def] >>
  drule lower_dload_step_supply >> strip_tac >> conj_tac
  >- (irule lower_dload_function_label_flow_ok >> metis_tac[]) >>
  rewrite_tac[middle_code_end_lifetime_def] >> rpt strip_tac >>
  irule lower_dload_function_code_end_lifetime >> metis_tac[]
QED

Theorem compose_concretize[local]:
  fn_pass_step rp (CFP_Simple VP_ConcretizeMemLoc) observed s f out /\
  label_flow_row_extra ctx 2 f ==>
  label_flow_row_extra ctx 3 out.fpo_function
Proof
  strip_tac >>
  `fmp_sig_no_param out.fpo_function` by
    (drule fn_pass_step_fmp_sig_no_param >>
     fs[label_flow_row_extra_def, fn_pass_tag_def] >> metis_tac[]) >>
  `no_raw_fmp_ops out.fpo_function` by
    (irule concretize_step_no_raw_fmp >>
     fs[label_flow_row_extra_def] >> metis_tac[]) >>
  fs[label_flow_row_extra_def] >>
  `execute_configured_fn_pass rp (CFP_Simple VP_ConcretizeMemLoc)
    observed s f = SOME out` by fs[fn_pass_step_def] >>
  gvs[execute_configured_fn_pass_concretize, AllCaseEqs()] >>
  gvs[concretize_function_fuel_in_context_def, AllCaseEqs()] >>
  `label_flow_ok (ctx with ctx_functions :=
    [concretize_function_with_positions layout.cl_positions f]) /\
   middle_code_end_lifetime
    (concretize_function_with_positions layout.cl_positions f)` by
    (conj_tac >- metis_tac[concretize_label_flow] >>
     drule (PURE_REWRITE_RULE [GSYM middle_code_end_lifetime_def]
       concretize_function_code_end_lifetime) >> simp[]) >>
  gvs[apply_context_concretize_layout_def, apply_concretize_layout_def] >>
  qmatch_goalsub_abbrev_tac `middle_code_end_lifetime g` >>
  `g.fn_blocks =
    (concretize_function_with_positions layout.cl_positions f).fn_blocks` by
    simp[Abbr `g`] >>
  `!x. code_end_var g x <=>
    code_end_var (concretize_function_with_positions layout.cl_positions f) x` by
    metis_tac[code_end_var_same_blocks] >>
  (conj_tac >- metis_tac[label_flow_ok_same_blocks] >>
   fs[middle_code_end_lifetime_def, fn_insts_def])
QED

Theorem compose_fmp[local]:
  fn_pass_step rp (CFP_Simple VP_FmpLowering) observed s f out /\
  EVERY fmp_sig_no_param observed.cu_context.ctx_functions /\
  o1_fn_row 3 f /\ label_flow_row_extra ctx 3 f ==>
  label_flow_row_extra ctx 4 out.fpo_function
Proof
  strip_tac >>
  `fmp_sig_no_param out.fpo_function` by
    (drule fmp_fn_pass_step_result >> strip_tac >>
     fs[label_flow_row_extra_def] >>
     gvs[fmpRestoreErasePropsTheory.strip_dalloca_restores_no_raw] >>
     `!g. fmp_sig_no_param (strip_dalloca_restores g) = fmp_sig_no_param g` by
       simp[fmp_sig_no_param_def, fmpRestoreEraseTheory.strip_dalloca_restores_def] >>
     drule fmp_lower_function_no_param >> impl_tac
     >- (asm_simp_tac (srw_ss()) [fmpRestoreEraseTheory.strip_ctx_dalloca_restores_def,
           listTheory.EVERY_MAP, combinTheory.o_DEF] >> fs[listTheory.EVERY_MEM]) >>
     simp[]) >>
  fs[label_flow_row_extra_def] >> conj_tac
  >- metis_tac[fmp_row_label_flow_ok] >>
  irule (PURE_REWRITE_RULE [GSYM middle_code_end_lifetime_def]
    fmp_row_code_end_lifetime) >> metis_tac[]
QED

Theorem compose_second_ssa[local]:
  fn_pass_step rp (CFP_Simple VP_MakeSSA) observed s f out /\
  o1_ctx_shape observed.cu_context /\
  o1_fn_row 4 f /\ label_flow_row_extra ctx 4 f ==>
  label_flow_row_extra ctx 5 out.fpo_function
Proof
  strip_tac >>
  `fmp_sig_no_param out.fpo_function` by
    (drule fn_pass_step_fmp_sig_no_param >>
     fs[label_flow_row_extra_def, fn_pass_tag_def] >> metis_tac[]) >>
  fs[label_flow_row_extra_def] >>
  `MEM f observed.cu_context.ctx_functions` by
    metis_tac[fn_pass_step_def, lookup_unique_function_member] >>
  `wf_function f /\ fn_inst_wf f /\ make_ssa_input_ok f` by
    (fs[o1_ctx_shape_def, o1_fn_shape_def, o1_fn_row_def, EVERY_MEM,
        fn_shape_ok_def] >> metis_tac[]) >>
  drule make_ssa_pass_step_replay >> strip_tac >>
  irule make_ssa_current_fn_label_flow >> goal_assum $ drule_at Any >>
  fs[middle_code_end_lifetime_def]
QED

Theorem compose_late[local]:
  ((k = 5 /\ pass = CFP_Simple VP_SimplifyCFG) \/
   (k = 6 /\ pass = CFP_Simple VP_SingleUseExpansion) \/
   (k = 7 /\ pass = CFP_Simple VP_DFT) \/
   (k = 8 /\ pass = CFP_Simple VP_CFGNormalization)) /\
  fn_pass_step rp pass observed s f out /\
  o1_ctx_shape observed.cu_context /\ ir_supply_inst_ok s /\
  o1_fn_row k f /\ label_flow_row_extra ctx k f ==>
  label_flow_row_extra ctx (SUC k) out.fpo_function
Proof
  strip_tac >>
  `fmp_sig_no_param out.fpo_function` by
    (drule fn_pass_step_fmp_sig_no_param >>
     fs[label_flow_row_extra_def, fn_pass_tag_def] >> metis_tac[fn_pass_tag_def]) >>
  `label_flow_ok (observed.cu_context with ctx_functions := [f])` by
    metis_tac[label_flow_row_extra_def, label_flow_singleton_context] >>
  `label_flow_ok (observed.cu_context with ctx_functions := [out.fpo_function])` by
    metis_tac[o1_late_row_label_flow_ok] >>
  gvs[label_flow_row_extra_def] >>
  metis_tac[label_flow_singleton_context]
QED

Theorem o1_label_flow_enriched_contracts:
  rows_step_contracts_from
    (\k f. o1_fn_row k f /\ label_flow_row_extra ctx k f)
    rp 0 o1_fn_passes
Proof
  mp_tac (Q.SPEC `rp` (GEN_ALL o1_fn_passes_steps)) >>
  disch_then (mp_tac o MATCH_MP o1_step_contracts_from_rows) >>
  rewrite_tac[o1_fn_passes_def, rows_step_contracts_from_def] >> strip_tac >>
  rpt conj_tac >>
  (match_mp_tac (Q.INST [`P` |-> `label_flow_row_extra ctx`]
    rows_step_contract_enrich_invariant) >>
   conj_tac >- first_assum ACCEPT_TAC >>
   conj_tac >- simp[label_flow_row_extra_def] >> simp[])
  >- metis_tac[compose_first_ssa]
  >- metis_tac[compose_lower_dload]
  >- metis_tac[compose_concretize]
  >- metis_tac[compose_fmp]
  >- metis_tac[compose_second_ssa] >>
  rpt strip_tac
  >- (irule (SRULE [] (Q.INST [`k` |-> `5`] compose_late)) >> metis_tac[])
  >- (irule (SRULE [] (Q.INST [`k` |-> `6`] compose_late)) >> metis_tac[])
  >- (irule (SRULE [] (Q.INST [`k` |-> `7`] compose_late)) >> metis_tac[]) >>
  irule (SRULE [] (Q.INST [`k` |-> `8`] compose_late)) >> metis_tac[]
QED

Theorem o1_label_flow_walk:
  run_named_fn_schedules execute_configured_fn_pass rp o1_fn_passes names u s =
    SOME (u',s') /\ o1_ctx_shape u.cu_context /\
  ALL_DISTINCT (unit_label_namespace u) /\ ALL_DISTINCT names /\
  (!n. MEM n names <=> MEM n (ctx_fn_names u.cu_context)) /\
  ir_supply_inst_ok s /\ EVERY (o1_fn_row 0) u.cu_context.ctx_functions /\
  EVERY no_raw_fmp_ops u.cu_context.ctx_functions /\
  EVERY fmp_sig_no_param u.cu_context.ctx_functions /\
  (!f i. MEM f u.cu_context.ctx_functions /\ MEM i (fn_insts f) ==>
    ~MEM (Label "code_end") i.inst_operands /\ i.inst_opcode <> CODESIZE /\
    (i.inst_opcode = CODECOPY ==>
     ?dst sz. i.inst_operands = [dst; Label "runtime_begin"; sz])) ==>
  label_flow_ok u'.cu_context
Proof
  strip_tac >>
  mp_tac (Q.INST [`ctx` |-> `u.cu_context`] o1_label_flow_enriched_contracts) >>
  disch_tac >>
  drule_at (Pos (el 1)) run_named_fn_schedules_decomp >>
  disch_then (drule_at (Pat `run_named_fn_schedules _ _ _ _ _ _ = _`)) >>
  impl_tac
  >- (simp[label_flow_row_extra_def, EVERY_MEM] >> rpt strip_tac
      >~ [`label_flow_ok _`]
      >- (irule (iffRL label_flow_ok_seed_free_function) >> metis_tac[]) >>
      fs[EVERY_MEM] >> metis_tac[]) >>
  disch_then (qx_choose_then `chains` strip_assume_tac) >>
  `!i. i < LENGTH chains ==>
    label_flow_ok (u.cu_context with ctx_functions :=
      [EL (LENGTH o1_fn_passes) (FST (EL i chains))])` by
    (rpt strip_tac >>
     qpat_x_assum `!i. i < LENGTH chains ==> chain_facts _ _ _ _ _ _ _`
       (qspec_then `i` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
     drule_at (Pos (el 1)) chain_facts_row >>
     disch_then (qspec_then `LENGTH o1_fn_passes` mp_tac) >>
     simp[label_flow_row_extra_def]) >>
  gvs[stage_ctx_def, stage_fns_def, label_flow_ok_def, MEM_MAP] >>
  metis_tac[MEM_EL]
QED

Theorem o1_pipeline_label_flow_preserved:
  !rpolicy unit out.
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
  o1_source_unit_ok unit /\ ~ctx_has_dalloca unit.cu_context /\
  unit_entry_no_params unit /\
  unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
  label_flow_ok unit.cu_context /\
  (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
             ~MEM (Label "code_end") inst.inst_operands) ==>
  label_flow_ok out.po_unit.cu_context
Proof
  rpt strip_tac >> fs[o1_pipeline_def] >>
  drule o1_driver_runs >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by metis_tac[o1_source_unit_ok_ctx_shape] >>
  `ir_supply_inst_ok (init_ir_supply unit)` by simp[init_ir_supply_inst_ok] >>
  drule_all o1_pre_walk_rows >> strip_tac >>
  `EVERY no_raw_fmp_ops pre.cu_context.ctx_functions` by
    (qpat_x_assum `~ctx_has_dalloca _ ==> _` irule >> first_assum ACCEPT_TAC) >>
  drule o1_pre_walk_seed_free_flow >> simp[] >> disch_tac >>
  drule_all o1_pre_walk_sim >> strip_tac >>
  `unit.cu_context.ctx_entry = SOME entry` by metis_tac[] >>
  mp_tac (Q.INST [`unit` |-> `pre`, `fcg` |-> `fcg_analyze pre.cu_context`]
    o1_walk_callee_first) >> simp[] >> strip_tac >>
  drule unit_labels_wf_namespace >> strip_tac >>
  `o1_ctx_shape (prune_unit_fcg_unreachable pre
     (fcg_analyze pre.cu_context)).cu_context /\
   ALL_DISTINCT (unit_label_namespace
     (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)))` by
    metis_tac[o1_ctx_shape_prune] >>
  fs[run_callee_first_def] >>
  drule o1_label_flow_walk >> impl_tac
  >- (simp[o1_prune_every] >>
      metis_tac[MEM_prune_unit_fcg_unreachable_functions]) >>
  simp[]
QED
