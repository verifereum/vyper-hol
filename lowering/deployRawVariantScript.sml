Theory deployRawVariant
Ancestors
  callRawVariant immSectionDead compileUnit vyperCompiler e2eEntry
  lowerDloadDefs stackPlanGen o1PassContract venomState words arithmetic list rich_list

Theorem deploy_raw_budget_headroom_mods:
  lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bc = SOME dunit ==>
  imm_len_mods mods + unit_alloca_budget dunit.cu_context +
    32 * ctx_dload_count dunit.cu_context < 2 ** 254
Proof
  simp[lower_vyper_deploy_unit_mods_def, LET_THM] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  drule run_deploy_lowering_static_headroom >>
  simp[imm_len_mods_def, ctx_dload_count_def, FILTER_FLAT, LENGTH_FLAT,
       MAP_MAP_o, combinTheory.o_DEF] >> decide_tac
QED

Theorem deploy_raw_fmp_exists_mods_room:
  lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bc = SOME dunit /\
  generate_context_plan C = SOME cplan ==>
  ?fmp. fmp_variant_room (SOME fmp) C (opt_entry_state_own prog prog' cplan es) /\
        w2n fmp < 2 ** 254 /\
        imm_len_mods mods + unit_alloca_budget dunit.cu_context +
          32 * ctx_dload_count dunit.cu_context <= w2n fmp
Proof
  strip_tac >> irule generated_context_raw_fmp >> conj_tac
  >- metis_tac[deploy_raw_budget_headroom_mods] >>
  qexists_tac `cplan` >> simp[opt_entry_state_own_def, entry_venom_state_def]
QED
