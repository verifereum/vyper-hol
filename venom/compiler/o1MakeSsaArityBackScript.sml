Theory o1MakeSsaArityBack
Ancestors
  o1MakeSsaArity o1PassContract o1ContractLowerDload lowerDloadDefs
  concretizeStageShape concretizeMemLocDefs venomPassDispatcher
  venomPassSchedule venomWf venomInst unitShapeDefs
  venomExecSemantics passTransform passSharedDefs list
  makeSsaCurrentSourceCuts makeSsaOrder makeSsaDefs makeSsaPresortCertificate
  makeSsaPresortOrdinary o1MakeSsaFormats
  o1ScheduleDecompHelpers

Theorem make_ssa_pass_step_forward_nonphi[local]:
  fn_pass_step rp (CFP_Simple VP_MakeSSA) obs sp f out /\
  wf_function f /\ all_reachable f /\ MEM i (fn_insts f) /\ i.inst_opcode <> PHI ==>
  ?j rs. MEM j (fn_insts out.fpo_function) /\ j.inst_opcode = i.inst_opcode /\
    j.inst_operands = rename_current_operands rs i.inst_operands
Proof
  simp[fn_pass_step_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  `?eb. entry_block f = SOME eb` by
    (Cases_on `f.fn_blocks` >>
     gvs[wf_function_def, fn_has_entry_def, entry_block_def]) >>
  drule_all make_ssa_presort_certificate_exists >> strip_tac >>
  drule_all make_ssa_presort_ordinary_member >>
  simp[fn_insts_def]
QED

Theorem make_ssa_stage_invoke_param_arity_back:
  ctx_pass_stage rp (CFP_Simple VP_MakeSSA) view C C' /\
  o1_ctx_shape C /\ EVERY all_reachable C.ctx_functions /\
  ctx_invoke_param_arity_ok C' ==>
  ctx_invoke_param_arity_ok C
Proof
  strip_tac >>
  `ctx_distinct_fn_names C` by fs[o1_ctx_shape_def, ctx_wf_def] >>
  irule ctx_pass_stage_invoke_param_arity_back >> simp[] >>
  qexistsl [`C'`, `CFP_Simple VP_MakeSSA`, `rp`, `view`] >>
  fs[o1_ctx_shape_def, ctx_wf_def, EVERY_MEM, o1_fn_shape_def] >>
  rpt strip_tac >>
  `wf_function f /\ all_reachable f` by metis_tac[] >>
  `i.inst_opcode <> PHI` by simp[] >>
  drule_all make_ssa_pass_step_forward_nonphi >> strip_tac >>
  gvs[decode_invoke_def, AllCaseEqs(), rename_current_operands_def] >>
  metis_tac[rename_current_operands_length]
QED

Theorem lower_dload_insts_supply_forward_member[local]:
  !s ins outs t i.
    lower_dload_insts_supply s ins = (outs,t) /\ MEM i ins /\
    i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES ==>
    MEM i outs
Proof
  Induct_on `ins` >> simp[Once lower_dload_insts_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
  >- gvs[lower_dload_inst_supply_def] >>
  metis_tac[]
QED

Theorem lower_dload_blocks_supply_forward_member[local]:
  !s bbs bbs' t i.
    lower_dload_blocks_supply s bbs = (bbs',t) /\
    MEM i (fn_insts_blocks bbs) /\
    i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES ==>
    MEM i (fn_insts_blocks bbs')
Proof
  Induct_on `bbs` >>
  simp[Once lower_dload_blocks_supply_def, fn_insts_blocks_def, AllCaseEqs(),
       lower_dload_block_supply_def] >>
  rpt strip_tac >> gvs[fn_insts_blocks_def]
  >- (disj1_tac >> irule lower_dload_insts_supply_forward_member >> metis_tac[]) >>
  disj2_tac >> first_x_assum irule >> metis_tac[]
QED

Theorem lower_dload_pass_step_arity_sites[local]:
  fn_pass_step rp (CFP_Simple VP_LowerDload) obs sp f out /\
  MEM i (fn_insts f) /\ i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES ==>
  MEM i (fn_insts out.fpo_function)
Proof
  simp[fn_pass_step_def, lower_dload_function_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[fn_insts_def] >>
  metis_tac[lower_dload_blocks_supply_forward_member]
QED

Theorem lower_dload_stage_invoke_param_arity_back:
  ctx_pass_stage rp (CFP_Simple VP_LowerDload) view C C' /\
  ctx_distinct_fn_names C /\ ctx_invoke_param_arity_ok C' ==>
  ctx_invoke_param_arity_ok C
Proof
  strip_tac >> irule ctx_pass_stage_invoke_param_arity_back >> simp[] >>
  qexistsl [`C'`, `CFP_Simple VP_LowerDload`, `rp`, `view`] >>
  simp[] >> rpt strip_tac
  >- (qexists_tac `i` >> simp[] >> irule lower_dload_pass_step_arity_sites >> simp[] >>
      metis_tac[])
  >- (qexists_tac `i` >> simp[] >> irule lower_dload_pass_step_arity_sites >> simp[] >>
      metis_tac[]) >>
  qexistsl [`i`, `args`] >> simp[] >> irule lower_dload_pass_step_arity_sites >> simp[] >>
  metis_tac[]
QED

Theorem concretize_positions_forward_member[local]:
  MEM i (fn_insts f) /\ i.inst_opcode <> ALLOCA /\ i.inst_opcode <> NOP ==>
  MEM i (fn_insts (concretize_function_with_positions p f))
Proof
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, concretize_function_with_positions_def,
       clear_nops_function_def, clear_nops_block_def, function_map_transform_def,
       block_map_transform_def, MAP_MAP_o, combinTheory.o_DEF,
       MEM_MAP, MEM_FILTER] >>
  rpt strip_tac >>
  `concretize_inst_with_positions p i = i` by
    simp[concretize_inst_with_positions_def] >>
  qexists_tac `bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> NOP)
      (MAP (concretize_inst_with_positions p) bb.bb_instructions)` >>
  simp[MEM_MAP, MEM_FILTER] >> metis_tac[]
QED

Theorem concretize_pass_step_arity_sites[local]:
  fn_pass_step rp (CFP_Simple VP_ConcretizeMemLoc) obs sp f out /\
  MEM i (fn_insts f) /\ i.inst_opcode <> ALLOCA /\ i.inst_opcode <> NOP ==>
  MEM i (fn_insts out.fpo_function)
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_concretize, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  Cases_on `f.fn_eom`
  >- (drule_all concretize_function_fresh_positions >> strip_tac >>
      drule_all concretize_positions_forward_member >>
      disch_then (qspec_then `layout.cl_positions` mp_tac) >>
      Cases_on `obs.cu_context.ctx_entry = SOME f.fn_name` >>
      gvs[fn_insts_def, apply_context_concretize_layout_def, apply_concretize_layout_def]) >>
  gvs[concretize_function_fuel_in_context_def, fn_has_static_layout_def]
QED

Theorem concretize_stage_invoke_param_arity_back:
  ctx_pass_stage rp (CFP_Simple VP_ConcretizeMemLoc) view C C' /\
  ctx_distinct_fn_names C /\ ctx_invoke_param_arity_ok C' ==>
  ctx_invoke_param_arity_ok C
Proof
  strip_tac >> irule ctx_pass_stage_invoke_param_arity_back >> simp[] >>
  qexistsl [`C'`, `CFP_Simple VP_ConcretizeMemLoc`, `rp`, `view`] >>
  simp[] >> rpt strip_tac
  >- (qexists_tac `i` >> simp[] >> irule concretize_pass_step_arity_sites >> simp[] >>
      metis_tac[])
  >- (qexists_tac `i` >> simp[] >> irule concretize_pass_step_arity_sites >> simp[] >>
      metis_tac[]) >>
  qexistsl [`i`, `args`] >> simp[] >> irule concretize_pass_step_arity_sites >> simp[] >>
  metis_tac[]
QED

Theorem stage_keeps_unsealed_fmp:
  ctx_pass_stage rp pass view C C' /\ fn_pass_tag pass <> VP_FmpLowering /\
  EVERY (\f. f.fn_fmp_signature = NONE) C.ctx_functions ==>
  EVERY (\f. f.fn_fmp_signature = NONE) C'.ctx_functions
Proof
  simp[ctx_pass_stage_def, EVERY_MEM] >> rpt strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[] >>
  rename1 `fn_pass_step rp pass observed s f out` >>
  `f.fn_fmp_signature = NONE` by metis_tac[] >>
  fs[fn_pass_step_def, fn_pass_effects_hold_def, fn_abi_effect_holds_def,
     fn_fmp_convention_eq_def] >>
  Cases_on `fn_pass_tag pass` >> gvs[fn_pass_abi_effect_def] >>
  Cases_on `out.fpo_function.fn_fmp_signature` >> gvs[]
QED

Theorem o1_walk_stage_zero_invoke_param_arity:
  (!k. k < LENGTH o1_fn_passes ==>
    ctx_pass_stage rp (EL k o1_fn_passes) (o1_walk_view rp k) (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  fmp_free_ctx (stage 0) ==>
  ctx_invoke_param_arity_ok (stage 0)
Proof
  strip_tac >>
  qpat_assum `!k. k < LENGTH _ ==> ctx_pass_stage _ _ _ _ _`
    (fn th => MAP_EVERY
      (assume_tac o SIMP_RULE (srw_ss()) [o1_fn_passes_def] o C Q.SPEC th)
      [`0`, `1`, `2`, `3`]) >>
  `EVERY (\f. f.fn_fmp_signature = NONE) (stage 0).ctx_functions` by
    fs[fmp_free_ctx_def, EVERY_MEM] >>
  `EVERY (\f. f.fn_fmp_signature = NONE) (stage 1).ctx_functions` by
    (irule (Q.INST [`pass` |-> `CFP_Simple VP_MakeSSA`] stage_keeps_unsealed_fmp) >>
     simp[fn_pass_tag_def] >> metis_tac[]) >>
  `EVERY (\f. f.fn_fmp_signature = NONE) (stage 2).ctx_functions` by
    (irule (Q.INST [`pass` |-> `CFP_Simple VP_LowerDload`] stage_keeps_unsealed_fmp) >>
     simp[fn_pass_tag_def] >> metis_tac[]) >>
  `EVERY (\f. f.fn_fmp_signature = NONE) (stage 3).ctx_functions` by
    (irule (Q.INST [`pass` |-> `CFP_Simple VP_ConcretizeMemLoc`] stage_keeps_unsealed_fmp) >>
     simp[fn_pass_tag_def] >> metis_tac[]) >>
  `fmp_free_ctx (stage 3)` by
    (qpat_assum `!k. k <= LENGTH _ ==> EVERY _ _` (qspec_then `3` mp_tac) >>
     fs[o1_fn_passes_def, o1_fn_row_def, fmp_free_ctx_def, EVERY_MEM]) >>
  `o1_ctx_shape (stage 0) /\ o1_ctx_shape (stage 1) /\
   o1_ctx_shape (stage 2) /\ o1_ctx_shape (stage 3)` by
    (qpat_assum `!k. k <= LENGTH _ ==> o1_ctx_shape _`
      (fn th => MAP_EVERY (mp_tac o C Q.SPEC th) [`0`, `1`, `2`, `3`]) >>
     simp[o1_fn_passes_def]) >>
  `ctx_distinct_fn_names (stage 1) /\ ctx_distinct_fn_names (stage 2)` by
    fs[o1_ctx_shape_def, ctx_wf_def] >>
  `EVERY all_reachable (stage 0).ctx_functions` by
    (qpat_assum `!k. k <= LENGTH _ ==> EVERY _ _` (qspec_then `0` mp_tac) >>
     fs[o1_fn_passes_def, o1_fn_row_def, make_ssa_input_ok_def, EVERY_MEM]) >>
  drule_all fmp_stage_input_invoke_param_arity >> strip_tac >>
  drule_all concretize_stage_invoke_param_arity_back >> strip_tac >>
  drule_all lower_dload_stage_invoke_param_arity_back >> strip_tac >>
  drule_all make_ssa_stage_invoke_param_arity_back >> simp[]
QED
