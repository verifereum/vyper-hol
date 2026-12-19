Theory runtimeSymSrcOrdinaryPackages
Ancestors
  runtimeSymSrcPackageTransport runtimeSymSrcModuleArgs runtimeSymSrcModuleBodies runtimeSymSrcModuleDispatch
  runtimeSymSrcInternalFunction runtimeSymSrcFunctionLists
  runtimeSymSrcGetterSource runtimeSymSrcGetterReturn runtimeSymSrcAbiEncode
  runtimeSymSrcInterfaces runtimeSymSrcBlockEmission
  compileVyper moduleLowering compileEnv loweringShapeDefs list
  vyperTypeContract constSubstCorrect runtimeSymSrcClassifiedSource

Theorem runtime_sym_external_package_body:
  check_contract mode layouts addr [(NONE,tops)] = SOME art /\
  constants_fold_module [(NONE,tops)] imms NONE tops FEMPTY = SOME A /\
  ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel (NONE:num option)) tops)) /\
  supported_program tops /\ ~program_reads_self_code tops /\
  MEM (mut,nr,rr,name,args,defaults,ret,fbody) (FST (classify_functions tops)) /\
  set_external_package_target target
    (package_external_fn tops trans keys (mut,nr,rr,name,args,defaults,ret,fbody)) =
    (lbl,ce,params,mincd,pay,nr',key,tr,view,stmts,rt) /\
  (!bindings ce lc ty ss. runtime_sym_stmts_contract tops bindings compile_stmts ce lc ty ss) /\
  (!n s b s'. EVERY runtime_sym_inst (state_insts s) /\
    compile_alloc_buffer n s = (b,s') ==> EVERY runtime_sym_inst (state_insts s') /\
    ~is_label_operand b.buf_operand) /\
  (!ce args off s u s'. runtime_sym_env tops ce /\ EVERY runtime_sym_inst (state_insts s) /\
    compile_decode_args ce args off CALLDATALOAD (Lit 0w) 4 s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) /\
  EVERY runtime_sym_inst (state_insts s) /\
  compile_external_function_body ce params nr' key tr view stmts rt s = (u,s') ==>
  EVERY runtime_sym_inst (state_insts s')
Proof
  strip_tac >>
  drule runtime_sym_external_package_fields >> strip_tac >> gvs[] >>
  drule_all runtime_sym_external_environment >> strip_tac >>
  `!ce args off s ce' s'. runtime_sym_env tops ce /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_register_positional_args ce args off s = (ce',s') ==>
    runtime_sym_env tops ce' /\ EVERY runtime_sym_inst (state_insts s')` by
    (mp_tac runtime_sym_register_positional_args >>
     (impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
       rpt gen_tac >> Cases_on `u` >> first_assum MATCH_ACCEPT_TAC)) >> metis_tac[]) >>
  drule_all runtime_sym_external_source >> strip_tac
  >- (drule_at (Pat `compile_external_function_body _ _ _ _ _ _ _ _ _ = _`)
        runtime_sym_external_function_body >>
      disch_then (qspecl_then [`tops`,
        `args ++ supported_stmts_bindings T fbody ++ supported_stmts_bindings F fbody`] mp_tac) >> simp[] >>
      (impl_tac >- (rpt gen_tac >> first_assum MATCH_ACCEPT_TAC)) >> simp[]) >>
  `!vis e g id ty slot. top = VariableDecl vis (Constant e (SOME g)) id ty slot ==>
     MEM top tops /\ constant_expr [(NONE,tops)] g` by
    (rpt gen_tac >> disch_then SUBST_ALL_TAC >> simp[] >>
     `check_toplevel_decl [(NONE,tops)] art NONE
        (VariableDecl vis (Constant e (SOME g)) id ty slot)` by
       (irule vyperTypeContractStaticMapsTheory.check_contract_toplevel_decl_MEM_checked >>
        conj_tac >- (qexistsl_tac [`addr`, `layouts`, `mode`] >> simp[]) >>
        simp[]) >>
     fs[check_toplevel_decl_def, LET_THM]) >>
  `!id e. ALOOKUP (module_consts_env tops []) id = SOME e ==>
     ~supported_expr_exists is_self_code e` by
    metis_tac[runtime_sym_checked_constant_replacements] >>
  drule_at (Pat `compile_external_function_body _ _ _ _ _ _ _ _ _ = _`)
    runtime_sym_external_body_raw >>
  simp[] >> disch_then irule >> qexists_tac `tops` >>
  conj_tac >- (rpt gen_tac >> first_assum MATCH_ACCEPT_TAC) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_at (Pat `public_getter _ = _`) runtime_sym_public_getter_stmts >>
      disch_then (drule_at (Pat `compile_stmts _ _ _ _ _ = _`)) >>
      simp[] >> disch_then irule >>
      rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      rpt gen_tac >> MATCH_ACCEPT_TAC runtime_sym_abi_encode_to_buf) >>
  first_assum ACCEPT_TAC
QED

Theorem runtime_sym_internal_package_body:
  check_contract mode layouts addr [(NONE,tops)] = SOME art /\
  constants_fold_module [(NONE,tops)] imms NONE tops FEMPTY = SOME A /\
  ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel (NONE:num option)) tops)) /\
  supported_program tops /\ ~program_reads_self_code tops /\
  MEM (mut,nr,rr,name,args,defaults,ret,fbody) (FST (SND (classify_functions tops))) /\
  set_internal_package_target target
    (package_internal_fn tops trans keys ctor imm (mut,nr,rr,name,args,defaults,ret,fbody)) =
    (lbl,ce,params,buf,nr',key,tr,view,ct,im,stmts,rt) /\
  (!bindings ce lc ty ss. runtime_sym_stmts_contract tops bindings compile_stmts ce lc ty ss) /\
  (!n s v s'. EVERY runtime_sym_inst (state_insts s) /\
    compile_alloc_buffer n s = (v,s') ==> EVERY runtime_sym_inst (state_insts s')) /\
  (!n s v s'. EVERY runtime_sym_inst (state_insts s) /\
    compile_fixed_region_with_id n s = (v,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand (SND v).buf_operand) /\
  EVERY runtime_sym_inst (state_insts s) /\
  compile_internal_function ce params buf nr' key tr view ct im stmts rt s = (u,s') ==>
  EVERY runtime_sym_inst (state_insts s')
Proof
  strip_tac >> drule_all runtime_sym_internal_source >> strip_tac >>
  drule runtime_sym_internal_package_fields >> strip_tac >> gvs[] >>
  drule_all runtime_sym_internal_environment >> strip_tac >>
  drule_at (Pat `compile_internal_function _ _ _ _ _ _ _ _ _ _ _ _ = _`)
    runtime_sym_internal_function >>
  disch_then (qspecl_then [`tops`,
    `args ++ supported_stmts_bindings T fbody ++ supported_stmts_bindings F fbody`] mp_tac) >> simp[] >>
  (impl_tac >- (rpt conj_tac >> rpt gen_tac >> first_assum MATCH_ACCEPT_TAC)) >> simp[]
QED

Theorem runtime_sym_fallback_package_body:
  check_contract mode layouts addr [(NONE,tops)] = SOME art /\
  constants_fold_module [(NONE,tops)] imms NONE tops FEMPTY = SOME A /\
  ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel (NONE:num option)) tops)) /\
  supported_program tops /\ ~program_reads_self_code tops /\
  FST (SND (SND (classify_functions tops))) =
    SOME (mut,nr,rr,name,args,defaults,ret,fbody) /\
  set_fallback_package_target target
    (package_fallback_fn tops trans keys (SOME (mut,nr,rr,name,args,defaults,ret,fbody))) =
    SOME (ce,pay,nr',key,tr,view,stmts,rt) /\
  (!bindings ce lc ty ss. runtime_sym_stmts_contract tops bindings compile_stmts ce lc ty ss) /\
  EVERY runtime_sym_inst (state_insts s) /\
  compile_fallback_body ce pay nr' key tr view stmts rt s = (u,s') ==>
  EVERY runtime_sym_inst (state_insts s')
Proof
  strip_tac >> drule_all runtime_sym_fallback_source >> strip_tac >>
  drule runtime_sym_fallback_package_fbody >> strip_tac >> gvs[] >>
  drule_all runtime_sym_fallback_environment >> strip_tac >>
  drule_at (Pat `compile_fallback_body _ _ _ _ _ _ _ _ _ = _`)
    runtime_sym_fallback_body >>
  disch_then (qspecl_then [`tops`,
    `args ++ supported_stmts_bindings T fbody ++ supported_stmts_bindings F fbody`] mp_tac) >> simp[] >>
  (impl_tac >- (rpt gen_tac >> first_assum MATCH_ACCEPT_TAC)) >> simp[]
QED

Theorem runtime_sym_external_classified_body:
  check_contract mode layouts addr [(NONE,tops)] = SOME art /\
  constants_fold_module [(NONE,tops)] imms NONE tops FEMPTY = SOME A /\
  ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel (NONE:num option)) tops)) /\
  supported_program tops /\ ~program_reads_self_code tops /\
  (!src. MEM src sources ==> MEM src (FST (classify_functions tops))) /\
  packages = MAP (set_external_package_target target o package_external_fn tops trans keys) sources /\
  (!bindings ce lc ty ss. runtime_sym_stmts_contract tops bindings compile_stmts ce lc ty ss) /\
  (!n s b s'. EVERY runtime_sym_inst (state_insts s) /\
    compile_alloc_buffer n s = (b,s') ==> EVERY runtime_sym_inst (state_insts s') /\
    ~is_label_operand b.buf_operand) /\
  (!ce args off s u s'. runtime_sym_env tops ce /\ EVERY runtime_sym_inst (state_insts s) /\
    compile_decode_args ce args off CALLDATALOAD (Lit 0w) 4 s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) ==>
  !package s u s'. MEM package packages /\ EVERY runtime_sym_inst (state_insts s) /\
    compile_external_fn_body (SND package) s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')
Proof
  strip_tac >> qx_gen_tac `package` >> Cases_on `package` >>
  rename1 `MEM (entry_lbl,pkg) packages` >> PairCases_on `pkg` >>
  rpt gen_tac >> strip_tac >> fs[] >>
  gvs[MEM_MAP] >> PairCases_on `y` >> gvs[] >>
  qpat_x_assum `(_,_,_,_,_,_,_,_,_,_,_) = _` (assume_tac o SYM) >>
  qpat_x_assum `compile_external_fn_body _ _ = _` mp_tac >>
  simp[compile_external_fn_body_def, comp_ignore_bind_def, comp_bind_def] >>
  pairarg_tac >> simp[] >> strip_tac >>
  drule_at (Pat `compile_entry_checks _ _ _ = _`) runtime_sym_entry_checks >>
  simp[] >> strip_tac >>
  drule_at (Pat `set_external_package_target _ _ = _`) runtime_sym_external_package_body >>
  disch_then (qspecl_then [`u`, `s'`, `cs'`, `mode`, `layouts`, `imms`, `art`, `addr`, `A`]
    mp_tac) >>
  simp[] >> disch_then irule >> conj_tac
  >- (rpt gen_tac >> first_assum MATCH_ACCEPT_TAC) >>
  first_assum MATCH_ACCEPT_TAC
QED

Theorem runtime_sym_external_classified_bodies:
  check_contract mode layouts addr [(NONE,tops)] = SOME art /\
  constants_fold_module [(NONE,tops)] imms NONE tops FEMPTY = SOME A /\
  ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel (NONE:num option)) tops)) /\
  supported_program tops /\ ~program_reads_self_code tops /\
  (!src. MEM src sources ==> MEM src (FST (classify_functions tops))) /\
  packages = MAP (set_external_package_target target o package_external_fn tops trans keys) sources /\
  (!bindings ce lc ty ss. runtime_sym_stmts_contract tops bindings compile_stmts ce lc ty ss) /\
  (!n s b s'. EVERY runtime_sym_inst (state_insts s) /\
    compile_alloc_buffer n s = (b,s') ==> EVERY runtime_sym_inst (state_insts s') /\
    ~is_label_operand b.buf_operand) /\
  (!ce args off s u s'. runtime_sym_env tops ce /\ EVERY runtime_sym_inst (state_insts s) /\
    compile_decode_args ce args off CALLDATALOAD (Lit 0w) 4 s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) ==>
  !s u s'. EVERY runtime_sym_inst (state_insts s) /\
    compile_external_fn_bodies packages s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')
Proof
  strip_tac >> match_mp_tac runtime_sym_external_fn_bodies_from_body >>
  match_mp_tac runtime_sym_external_classified_body >> asm_rewrite_tac[] >>
  qexistsl_tac [`A`, `addr`, `art`, `imms`, `keys`, `layouts`, `mode`,
                `sources`, `target`, `tops`, `trans`] >> asm_rewrite_tac[]
QED

Theorem runtime_sym_internal_classified_bodies:
  check_contract mode layouts addr [(NONE,tops)] = SOME art /\
  constants_fold_module [(NONE,tops)] imms NONE tops FEMPTY = SOME A /\
  ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel (NONE:num option)) tops)) /\
  supported_program tops /\ ~program_reads_self_code tops /\
  (!src. MEM src sources ==> MEM src (FST (SND (classify_functions tops)))) /\
  packages = MAP (set_internal_package_target target o package_internal_fn tops trans keys ctor imm) sources /\
  (!bindings ce lc ty ss. runtime_sym_stmts_contract tops bindings compile_stmts ce lc ty ss) /\
  (!n s v s'. EVERY runtime_sym_inst (state_insts s) /\
    compile_alloc_buffer n s = (v,s') ==> EVERY runtime_sym_inst (state_insts s')) /\
  (!n s v s'. EVERY runtime_sym_inst (state_insts s) /\
    compile_fixed_region_with_id n s = (v,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand (SND v).buf_operand) ==>
  !s u s'. EVERY runtime_sym_inst (state_insts s) /\
    compile_internal_fn_bodies packages s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')
Proof
  strip_tac >> match_mp_tac runtime_sym_internal_fn_bodies >>
  rpt gen_tac >> strip_tac >> gvs[MEM_MAP] >> PairCases_on `y` >> gvs[] >>
  qpat_x_assum `(_,_,_,_,_,_,_,_,_,_,_,_) = _` (assume_tac o SYM) >>
  drule_at (Pat `set_internal_package_target _ _ = _`) runtime_sym_internal_package_body >>
  disch_then (qspecl_then [`()`, `s'`, `s`, `mode`, `layouts`, `imms`, `art`, `addr`, `A`] mp_tac) >>
  simp[] >> disch_then irule >> conj_tac
  >- (rpt gen_tac >> first_assum MATCH_ACCEPT_TAC) >>
  first_assum MATCH_ACCEPT_TAC
QED
