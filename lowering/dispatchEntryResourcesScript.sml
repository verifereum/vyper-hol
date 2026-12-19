Theory dispatchEntryResources
Ancestors
  allocaFrontierBound allocaBudgetProps allocaFrontierRoom acceptedContextPhi
  ctorDeployMemoryFrontier dispatchEntryCheckResources dispatchFrameDefs entryRegistrationParameters
  entryDispatchProps exprLoweringProps loweringStateRelDefs
  moduleLoweringProps venomInst venomState venomWf
  vyperCompiler vyperLoweringCorrect e2eDefs list rich_list words arithmetic
  vyperInterpreter compileVyper moduleLowering compileEnv constSubst contextCodegenRel
  entryStateRel registrationSizeAdmissibility

Theorem registration_initial_ptr_resources_at:
  lowering_context_ok unit.cu_context /\ unit.cu_context.ctx_entry = SOME "__entry" /\
  dispatch_entry_frame lo (vs with <| vs_prev_bb := NONE; vs_current_bb := elbl;
    vs_inst_idx := 0 |>) s /\
  lo + remaining_alloca_budget (fn_insts fn) s <= unit_alloca_frame unit.cu_context /\
  lookup_function "__entry" unit.cu_context.ctx_functions = SOME fn ==>
  s.vs_alloca_next = lo /\
  alloca_inv s /\ allocas_from 0 s /\ s.vs_call_ctx = vs.vs_call_ctx /\
  alloca_frontier_inv unit.cu_context fn site s /\
  unit_alloca_budget unit.cu_context < dimword (:256) /\
  (!label bb. lookup_block label fn.fn_blocks = SOME bb ==>
    phi_prefix_length bb.bb_instructions = 0)
Proof
  strip_tac >>
  drule registration_start_resources_at >> strip_tac >>
  `s.vs_call_ctx = vs.vs_call_ctx` by fs[] >>
  drule_all ctorDeployMemoryFrontierTheory.lowered_unit_entry_facts >> strip_tac >>
  `s.vs_alloca_next + remaining_alloca_budget (fn_insts fn) s <=
   unit_alloca_frame unit.cu_context` by simp[] >>
  `alloca_frontier_inv unit.cu_context fn site s` by
    (mp_tac (Q.INST [`ctx` |-> `unit.cu_context`, `name` |-> `"__entry"`,
      `inst` |-> `site`] (SPEC_ALL entry_root_frontier_at)) >> asm_rewrite_tac[]) >>
  drule lowering_context_ok_alloca_budget >> strip_tac >>
  asm_rewrite_tac [] >> rpt strip_tac >>
  irule acceptedContextPhiTheory.lowering_context_ok_block_phi >>
  goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
  asm_rewrite_tac [] >> qexists_tac `"__entry"` >> asm_rewrite_tac []
QED

Theorem registration_initial_ptr_resources_zero:
  initial_venom_state_rel tops am tx vs /\
  vars_pc_only (vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>) s /\
  lookup_function "__entry" ctx.ctx_functions = SOME fn ==>
  dispatch_entry_frame 0 (vs with <|vs_prev_bb := NONE; vs_current_bb := elbl; vs_inst_idx := 0|>) s /\
  remaining_alloca_budget (fn_insts fn) s <= unit_alloca_frame ctx /\
  s.vs_allocas = FEMPTY /\ s.vs_memory = []
Proof
  strip_tac >>
  drule_all registration_dispatch_frame_zero >> strip_tac >>
  drule lookup_function_MEM >> strip_tac >>
  drule remaining_alloca_budget_frame >>
  simp[unit_alloca_frame_def, deploy_ctor_alloca_size_eq] >> strip_tac >>
  fs[vars_pc_only_def, venom_state_component_equality, initial_venom_state_rel_def]
QED

Theorem registration_owned_entry_inputs_nr_at:
  lowering_context_ok unit.cu_context /\ unit.cu_context.ctx_entry = SOME "__entry" /\
  supported_program tops /\ source_typing_ok tops am tx /\
  (?rr:bool. fn_allocs_ok tops (subst_consts_fn (module_consts_env tops [])
    (mut,nr,rr,tx.function_name,args,[],ret,fbody))) /\
  LENGTH tx.args = LENGTH args /\
  calldata_encodes (type_env tops) tx.function_name (MAP SND args)
    tx.args vs.vs_call_ctx.cc_calldata /\
  initial_venom_state_rel tops am tx vs /\
  lookup_function NONE tx.function_name External tops =
    SOME (mut,nr,args,[],ret,fbody) /\
  bind_arguments (type_env tops) args tx.args = SOME scope /\
  set_external_package_target target
    (package_external_fn tops ut nk (mut,nr,rr,tx.function_name,args,[],ret,fbody)) =
    (lbl,ce,pos,mincd,pay,nr',key,ut',iv,fbody',rt) /\
  dispatch_entry_frame lo (vs with <| vs_prev_bb := NONE; vs_current_bb := elbl;
    vs_inst_idx := 0 |>) s /\
  lo + remaining_alloca_budget (fn_insts fn) s <= unit_alloca_frame unit.cu_context /\
  lookup_function "__entry" unit.cu_context.ctx_functions = SOME fn ==>
  ALL_DISTINCT (MAP FST args) /\ pos = build_positional_args ce args /\
  dec_cenv_agrees ce (type_env tops) /\
  (!k. ~MEM k (MAP FST args) ==> FLOOKUP ce.ce_vars k = NONE) /\
  s.vs_alloca_next = lo /\
  alloca_inv s /\ allocas_from 0 s /\ s.vs_call_ctx = vs.vs_call_ctx /\
  alloca_frontier_inv unit.cu_context fn site s /\
  unit_alloca_budget unit.cu_context < dimword (:256) /\
  (!label bb. lookup_block label fn.fn_blocks = SOME bb ==>
    phi_prefix_length bb.bb_instructions = 0) /\
  calldata_encodes (type_env tops) tx.function_name (MAP SND args)
    tx.args vs.vs_call_ctx.cc_calldata /\
  LENGTH vs.vs_call_ctx.cc_calldata < dimword (:256) /\
  ?tvs.
    LIST_REL (\ty tv. evaluate_type (type_env tops) ty = SOME tv)
      (MAP SND args) tvs /\
    LIST_REL (abi_decoder_coherent ce (type_env tops) ce.ce_struct_fields)
      (MAP SND args) tvs /\
    LIST_REL value_has_type tvs tx.args /\
    (!i. i < LENGTH args ==> ?off.
      FLOOKUP ce.ce_vars (FST (EL i args)) =
        SOME (MemLoc off (type_memory_size (EL i tvs)))) /\
    (!i. i < LENGTH args ==>
      type_memory_size (EL i tvs) < dimword (:256))
Proof
  strip_tac >>
  drule_all registration_source_parameter_inputs_nr >> strip_tac >>
  drule_all registration_initial_ptr_resources_at >>
  disch_then (qspec_then `site` strip_assume_tac) >>
  `LENGTH vs.vs_call_ctx.cc_calldata < dimword (:256)` by
    (fs[initial_venom_state_rel_def, venom_env_rel_def, call_ctx_rel_def,
        e2eDefsTheory.source_typing_ok_def,
        vyperTypeContractSoundnessTheory.call_tx_well_typed_def] >>
     gvs[wordsTheory.dimword_def]) >>
  fs[constSubstTheory.subst_consts_fn_def] >>
  mp_tac (Q.INST [`rr` |-> `rr':bool`, `fname` |-> `tx.function_name`,
    `dflts` |-> `subst_consts_exprs (module_consts_env tops []) []`,
    `compiled_body` |-> `subst_consts_stmts (module_consts_env tops []) fbody`]
      (SPEC_ALL registration_parameter_memory_sizes)) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  asm_rewrite_tac [] >> qexists_tac `tvs` >> asm_rewrite_tac []
QED
