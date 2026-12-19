Theory entryRegistrationParameters
Ancestors
  entryStateRel entryDecodePlanProps ctorDeployInitcode abiCallerBuiltinInput
  registrationSizeAdmissibility compileVyper compileEnv vyperCompiler
  vyperInterpreter exprLoweringProps loweringStateRelDefs supportedProgram e2eDefs
  list rich_list words arithmetic

Theorem registration_package_inputs:
  ALL_DISTINCT (FLAT (MAP (type_def_keys_toplevel (NONE:num option)) tops)) /\
  ALL_DISTINCT (MAP FST args) /\
  set_external_package_target target
    (package_external_fn tops ut nk (mut,nr,rr,name,args,dflts,ret,fbody)) =
    (lbl,ce,pos,mincd,pay,nr',key,ut',iv,fbody',rt) ==>
  pos = build_positional_args ce args /\ dec_cenv_agrees ce (type_env tops) /\
  EVERY (\a. ?off. FLOOKUP ce.ce_vars (FST a) =
    SOME (MemLoc off (type_memory_bytes ce (SND a)))) args /\
  (!k. ~MEM k (MAP FST args) ==> FLOOKUP ce.ce_vars k = NONE)
Proof
  strip_tac >>
  Cases_on `package_external_fn tops ut nk (mut,nr,rr,name,args,dflts,ret,fbody)` >>
  PairCases_on `r` >> gvs[set_external_package_target_def] >>
  drule_all package_external_fn_dec_cenv_agrees >> strip_tac >>
  drule_all package_external_fn_vars >> strip_tac >>
  `!ty. type_memory_bytes (r0 with ce_target := target) ty = type_memory_bytes r0 ty` by
    (gen_tac >> irule type_memory_bytes_struct_fields >> simp[]) >>
  `build_positional_args (r0 with ce_target := target) args = build_positional_args r0 args` by
    (irule build_positional_args_layout_cong >> simp[]) >>
  gvs[dec_cenv_agrees_def]
QED

Theorem registration_package_decoder_layout:
  set_external_package_target target
    (package_external_fn tops ut nk
      (mut,nr,rr,name,args,dflts,ret,fbody)) =
    (lbl,ce,pos,mincd,pay,nr',key,ut',iv,fbody',rt) ==>
  ce.ce_struct_fields =
    (build_compile_env tops External mut name args ret fbody ut).ce_struct_fields /\
  ce.ce_flag_n_members =
    (build_compile_env tops External mut name args ret fbody ut).ce_flag_n_members
Proof
  simp[package_external_fn_def, set_external_package_target_def,
       update_cenv_nonreentrant_def] >>
  Cases_on `ret = NoneT` >>
  simp[update_cenv_ret_abi_def] >> strip_tac >> gvs[]
QED

Theorem registration_package_coherent:
  contract_namespaces_ok dep [((NONE:num option),tops)] /\
  assignable_type (type_env tops) ty /\
  evaluate_type (type_env tops) ty = SOME tv /\
  set_external_package_target target
    (package_external_fn tops ut nk
      (mut,nr,rr,name,args,dflts,ret,fbody)) =
    (lbl,ce,pos,mincd,pay,nr',key,ut',iv,fbody',rt) ==>
  abi_decoder_coherent ce (type_env tops) ce.ce_struct_fields ty tv
Proof
  strip_tac >> drule registration_package_decoder_layout >> strip_tac >>
  irule abiDecoderCoherenceTheory.abi_decoder_coherent_layout_transport >>
  qexists_tac `build_compile_env tops External mut name args ret fbody ut` >>
  simp[] >> irule abi_caller_coherent >> metis_tac[]
QED

Theorem registration_source_parameter_inputs_nr:
  supported_program tops /\ source_typing_ok tops am tx /\
  lookup_function NONE tx.function_name External tops =
    SOME (mut,nr,args,[],ret,fbody) /\
  bind_arguments (type_env tops) args tx.args = SOME scope /\
  set_external_package_target target
    (package_external_fn tops ut nk (mut,nr,rr,tx.function_name,args,[],ret,fbody)) =
    (lbl,ce,pos,mincd,pay,nr',key,ut',iv,fbody',rt) ==>
  ALL_DISTINCT (MAP FST args) /\ pos = build_positional_args ce args /\
  dec_cenv_agrees ce (type_env tops) /\
  (!k. ~MEM k (MAP FST args) ==> FLOOKUP ce.ce_vars k = NONE) /\
  ?tvs.
    LIST_REL (\ty tv. evaluate_type (type_env tops) ty = SOME tv)
      (MAP SND args) tvs /\
    LIST_REL (abi_decoder_coherent ce (type_env tops) ce.ce_struct_fields)
      (MAP SND args) tvs /\
    LIST_REL value_has_type tvs tx.args /\
    (!i. i < LENGTH args ==> ?off.
      FLOOKUP ce.ce_vars (FST (EL i args)) =
        SOME (MemLoc off (type_memory_size (EL i tvs))))
Proof
  strip_tac >>
  `params_ok (type_env tops) args` by suspend "params" >>
  `contract_namespaces_ok F [((NONE:num option),tops)]` by
    (fs[e2eDefsTheory.source_typing_ok_def] >>
     drule vyperTypeContractContextTheory.check_contract_namespaces_ok >> simp[]) >>
  `ALL_DISTINCT (FLAT (MAP (type_def_keys_toplevel (NONE:num option)) tops))` by
    metis_tac[source_typing_ok_type_def_keys_distinct] >>
  `ALL_DISTINCT (MAP FST args)` by fs[vyperTypeContractTheory.params_ok_def] >>
  drule_all registration_package_inputs >> strip_tac >>
  asm_rewrite_tac [] >>
  drule bind_arguments_values_typed >> strip_tac >>
  qexists_tac `tvs` >> asm_rewrite_tac [] >>
  conj_tac >- suspend "coherent" >>
  conj_tac >- gvs[vyperTypeDefaultsTheory.values_have_types_LIST_REL] >>
  rpt strip_tac >>
  `MEM (EL i args) args` by simp[EL_MEM] >>
  `?off. FLOOKUP ce.ce_vars (FST (EL i args)) =
    SOME (MemLoc off (type_memory_bytes ce (SND (EL i args))))` by
    fs[EVERY_MEM] >>
  qexists_tac `off` >> asm_rewrite_tac [] >> AP_TERM_TAC >> AP_TERM_TAC >>
  fs[dec_cenv_agrees_def, LIST_REL_EL_EQN] >>
  first_x_assum irule >> simp[EL_MAP] >>
  qpat_x_assum `!n. n < LENGTH args ==> _`
    (qspec_then `i` mp_tac) >> simp[EL_MAP]
QED

Resume registration_source_parameter_inputs_nr[params]:
  `supported_declaration_headers tops` by fs[supported_program_def] >>
  drule_all source_typing_ok_params_ok >> simp[]
QED

Resume registration_source_parameter_inputs_nr[coherent]:
  fs[LIST_REL_EL_EQN] >> rpt strip_tac >>
  `evaluate_type (type_env tops) (EL n (MAP SND args)) = SOME (EL n tvs)` by
    (first_x_assum irule >> simp[]) >>
  `assignable_type (type_env tops) (EL n (MAP SND args))` by
    (fs[vyperTypeContractTheory.params_ok_def, EVERY_MEM] >>
     qpat_x_assum `!e. MEM e args ==> (\(nm,ty). assignable_type (type_env tops) ty) e`
       (qspec_then `EL n args` mp_tac) >>
     simp[EL_MEM, EL_MAP] >> Cases_on `EL n args` >> simp[]) >>
  drule_all registration_package_coherent >> simp[]
QED

Finalise registration_source_parameter_inputs_nr

Theorem registration_external_return_pc:
  set_external_package_target target
    (package_external_fn tops ut nk (mut,nr,rr,name,args,dflts,ret,fbody)) =
    (lbl,cenv0,pos,mincd,pay,nr',key,ut',iv,fbody',rt) /\
  cenv = cenv0 with ce_vars := cenv.ce_vars ==>
  cenv.ce_return_pc = NONE
Proof
  strip_tac >>
  `cenv.ce_return_pc = cenv0.ce_return_pc` by
    (qpat_assum `cenv = cenv0 with ce_vars := cenv.ce_vars`
      (fn th => pure_once_rewrite_tac[th]) >> simp[]) >>
  `cenv0.ce_return_pc = NONE` by
    (qpat_x_assum `set_external_package_target _ _ = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[package_external_fn_def, set_external_package_target_def] >> strip_tac >>
     gvs[update_cenv_nonreentrant_def] >>
     rw[update_cenv_ret_abi_def, build_compile_env_def] >>
     rpt (pairarg_tac >> gvs[])) >>
  simp[]
QED

Theorem registration_parameter_memory_sizes:
  source_typing_ok tops am tx /\
  fn_allocs_ok tops (mut,(nr:bool),(rr:bool),(fname:string),args,dflts,ret,compiled_body) /\
  LIST_REL (\ty tv. evaluate_type (type_env tops) ty = SOME tv) (MAP SND args) tvs ==>
  !i. i < LENGTH args ==> type_memory_size (EL i tvs) < dimword (:256)
Proof
  rpt strip_tac >>
  `ALL_DISTINCT (FLAT (MAP (type_def_keys_toplevel (NONE:num option)) tops))` by
    metis_tac[source_typing_ok_type_def_keys_distinct] >>
  `evaluate_type (type_env tops) (SND (EL i args)) = SOME (EL i tvs)` by
    (fs[LIST_REL_EL_EQN, EL_MAP] >> metis_tac[]) >>
  `type_memory_size (EL i tvs) < 2 ** 64` by
    (mp_tac (Q.INST [`fargs` |-> `args`, `fbody` |-> `compiled_body`,
       `name` |-> `FST (EL i (args:(string # type) list))`, `ty` |-> `SND (EL i (args:(string # type) list))`,
       `tv` |-> `EL i tvs`] (SPEC_ALL registration_parameter_memory_limit)) >>
     asm_simp_tac (srw_ss()) [EL_MEM]) >>
  `2 ** 64 < dimword (:256)` by
    (rewrite_tac[wordsTheory.dimword_def, fcpTheory.index_bit0,
       fcpTheory.finite_bit0, fcpTheory.index_one, fcpTheory.finite_one] >>
     EVAL_TAC) >> decide_tac
QED
