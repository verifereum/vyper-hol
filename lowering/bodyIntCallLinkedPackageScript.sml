(* Recover the declared source function behind a linked INVOKE label. *)
Theory bodyIntCallLinkedPackage
Ancestors
  bodyFullShadowInternalRun bodyFullShadowInternalCode compileVyper vyperCompiler compileEnv moduleLowering
  loweringShapeProps loweringShapeDefs supportedNames bodyCallSupport
  venomInst list rich_list bodyInvSplit bodyInvModuleProps
  bodyInternalFunctionIntervalProps internalBlockPackagingProps compileUnit
  constSubstMods groupedInternalLabels intCallLookup alist pair externalEntryShape
  externalEntryChecks context ctorDeployDefs constSubst linkedNsidProps

Theorem linked_package_descriptor_names[local]:
  !ps. MAP FST (internal_fn_descriptors ps) = MAP FST ps
Proof
  Induct >- simp[internal_fn_descriptors_map] >>
  qx_gen_tac `p` >> PairCases_on `p` >>
  fs[internal_fn_descriptors_map]
QED

Theorem linked_decl_name_dot_free[local]:
  supported_declaration_names tops /\
  MEM (FunctionDecl v mu nr rr name args defs ret ss) tops ==>
  ~MEM #"." name
Proof
  simp[supported_declaration_names_def, EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!tl. MEM tl _ ==> ~MEM _ _`
    (qspec_then `FunctionDecl v mu nr rr name args defs ret ss` mp_tac) >>
  pure_rewrite_tac[vyperASTTheory.toplevel_case_def] >> metis_tac[]
QED

Theorem module_functions_by_name[local]:
  !tops n v m r rr a d ty ss v' m' r' rr' a' d' ty' ss'.
    ALL_DISTINCT (supported_function_names tops) /\
    MEM (FunctionDecl v m r rr n a d ty ss) tops /\
    MEM (FunctionDecl v' m' r' rr' n a' d' ty' ss') tops ==>
    FunctionDecl v m r rr n a d ty ss = FunctionDecl v' m' r' rr' n a' d' ty' ss'
Proof
  Induct >- simp[] >> Cases >>
  simp[supported_function_names_def, Excl "toplevel_11"] >>
  rpt strip_tac
  >- metis_tac[]
  >- (gvs[] >> qpat_x_assum `~MEM _ (supported_function_names tops)` mp_tac >>
      simp[MEM_supported_function_names] >> metis_tac[])
  >- (gvs[] >> qpat_x_assum `~MEM _ (supported_function_names tops)` mp_tac >>
      simp[MEM_supported_function_names] >> metis_tac[]) >>
  first_x_assum irule >> simp[]
QED

Theorem linked_declaration_by_id[local]:
  contract_inv mods exps ctx cenv cx /\
  ALOOKUP mods src = SOME tops /\ MEM (m,ts) mods /\
  vis <> External /\ v <> External /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  MEM (FunctionDecl v mu n r nm as' ds ty bs) ts /\
  build_func_ids_mods 0 mods (nsid_to_string (src,name)) =
    build_func_ids_mods 0 mods (nsid_to_string (m,nm)) ==>
  m = src /\ FunctionDecl v mu n r nm as' ds ty bs =
    FunctionDecl vis mut nr rr name args dflts ret ss
Proof
  strip_tac >>
  `MEM (src,tops) mods` by metis_tac[ALOOKUP_MEM] >>
  `nsid_to_string (src,name) = nsid_to_string (m,nm)` by
    (irule build_func_ids_mods_11 >> rpt (goal_assum (drule_at Any))) >>
  qpat_x_assum `contract_inv _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [contract_inv_def]) >>
  `ALOOKUP mods m = SOME ts` by metis_tac[ALOOKUP_ALL_DISTINCT_MEM] >>
  `supported_declaration_names tops /\ supported_declaration_names ts` by
    metis_tac[supported_module_headers_def] >>
  `~MEM #"." name /\ ~MEM #"." nm` by
    metis_tac[linked_decl_name_dot_free] >>
  `(src,name) = (m,nm)` by
    (irule nsid_to_string_dot_free_injective >> simp[]) >>
  gvs[supported_declaration_names_def, Excl "toplevel_11"] >>
  irule module_functions_by_name >> qexists_tac `tops` >> simp[]
QED

Theorem linked_compiled_package_list[local]:
  contract_inv mods exps ctx cenv cx /\
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
  rows = order_internals_unit
    (if cx.in_deploy then deploy_internal_order_unit cf (ints ++ ctors)
     else runtime_internal_order_unit (exported_runtime_fns mods exps) (main_module mods) ints)
    (if cx.in_deploy then ints ++ ctors else ints) /\
  ips = MAP (set_internal_package_target cenv.ce_target o
    package_internal_fn_unit mods T (K global_nonreentrant_slot) cx.in_deploy
      (if cx.in_deploy then imm_len_mods mods else 0)) rows /\
  root = (if cx.in_deploy then "__deploy" else "__entry") ==>
  ?start final raw data.
    compile_internal_fn_bodies ips start = ((),final) /\
    extract_context_with_internals root ips final = SOME (raw,data) /\
    raw.ctx_functions = ctx.ctx_functions /\ lowering_context_ok ctx /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ips) /\
    EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start)
Proof
  strip_tac >>
  `EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ips)` by
    simp[unit_package_internal_labels] >>
  qpat_x_assum `contract_inv _ _ _ _ _` (mp_tac o REWRITE_RULE [contract_inv_def]) >>
  strip_tac >>
  Cases_on `cx.in_deploy` >> fs[]
  >- (Cases_on `cf`
      >- (qpat_x_assum `IS_SOME (FST (SND (SND (SND (classify_functions_unit _ _)))))` mp_tac >>
          qpat_assum `classify_functions_unit _ _ = _` (rewrite_tac o single) >> simp[]) >>
      qmatch_asmsub_rename_tac `lower_vyper_deploy_unit_mods _ _ rp bc = SOME unit` >>
      qmatch_asmsub_rename_tac `rows = order_internals_unit (deploy_internal_order_unit (SOME constructor) _) _` >>
      qpat_x_assum `rows = _` SUBST_ALL_TAC >>
      qpat_x_assum `ips = MAP _ _` (assume_tac o SYM) >>
      simp[] >>
      Cases_on `set_constructor_package_target rp.rpol_target
        (package_constructor_unit mods T (K global_nonreentrant_slot) constructor)` >>
      rename1 `set_constructor_package_target _ _ = cpkg` >> PairCases_on `cpkg` >>
      `run_deploy_lowering T rp bc (imm_len_mods mods) cpkg1 0 ips
        cpkg0 cpkg6 cpkg2 cpkg3 cpkg4 cpkg5 "__deploy" = SOME unit` by
        (qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
         simp[lower_vyper_deploy_unit_mods_def, GSYM imm_len_mods_def, AllCaseEqs()] >>
         simp[GSYM combinTheory.o_DEF]) >>
      drule deploy_internal_run_labels >> strip_tac >>
      qexistsl_tac [`start`,`final`,`raw`,`data`] >> simp[install_immutable_reservation_def]) >>
  qpat_x_assum `rows = _` SUBST_ALL_TAC >>
  qpat_x_assum `ips = MAP _ _` (assume_tac o SYM) >> simp[] >>
  Cases_on `EXISTS (external_has_defaults o SND) exts`
  >- (qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
      simp[lower_vyper_runtime_unit_mods_def, AllCaseEqs()] >> strip_tac >>
      drule grouped_internal_run_labels >>
      simp[EVERY_MAP, package_external_group_unit_labels] >> strip_tac >>
      qexistsl_tac [`start`, `final`, `unit.cu_context`, `data`] >> simp[]) >>
  qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
  simp[lower_vyper_runtime_unit_mods_def, AllCaseEqs()] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `run_lowering sels packs ips fall rp 0 0 [] info "__entry"` >>
  `EVERY (\(sel,lbl,z). isPREFIX "fn_" lbl) sels` by
    simp[Abbr `sels`, build_selectors_fn_labels] >>
  `EVERY (\p. isPREFIX "fn_" (FST p)) packs` by
    simp[Abbr `packs`, EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD,
         package_external_fn_unit_def, set_external_package_target_def] >>
  drule_all runtime_internal_run_labels >> strip_tac >>
  qexistsl_tac [`start`, `final`, `unit.cu_context`, `data`] >> simp[]
QED

Theorem linked_raw_package_origin[local]:
  !mods m mut nr rr name args dflts ret ss.
    MEM (m,(mut,nr,rr,name,args,dflts,ret,ss))
      (unit_internal_fns mods ++ imported_ctors mods) ==>
    ?tops vis. MEM (m,tops) mods /\ vis <> External /\
      MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops
Proof
  Induct >- simp[unit_internal_fns_def, imported_ctors_def] >>
  qx_gen_tac `md` >> PairCases_on `md` >>
  simp[unit_internal_fns_def, imported_ctors_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  simp[MEM_APPEND, MEM_MAP] >> rpt gen_tac >> strip_tac
  >- (qexistsl_tac [`md1`,`Internal`] >> gvs[GSYM classify_fold_internal])
  >- metis_tac[]
  >- (Cases_on `md0` >> Cases_on `ctor` >> gvs[] >>
      qexistsl_tac [`md1`,`Deploy`] >> simp[] >>
      irule classify_fold_ctor_mem >> simp[]) >>
  metis_tac[]
QED

Theorem linked_classified_package_origin[local]:
  classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
  MEM (m,f) (ints ++ ctors) ==>
  ?tops vis mut nr rr name args dflts ret ss.
    MEM (m,tops) mods /\ vis <> External /\
    MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
    f = subst_consts_fn_mods (consts_env_mods mods) (mut,nr,rr,name,args,dflts,ret,ss)
Proof
  simp[classify_functions_unit_def] >> rpt (pairarg_tac >> gvs[]) >>
  strip_tac >> gvs[MEM_MAP, EXISTS_PROD] >>
  rename1 `MEM (m,g) _` >>
  `MEM (m,g) (unit_internal_fns mods ++ imported_ctors mods)` by simp[MEM_APPEND] >>
  PairCases_on `g` >> drule linked_raw_package_origin >> strip_tac >>
  rpt (goal_assum (drule_at Any)) >> simp[]
QED

Theorem linked_selected_internal_package:
  contract_inv mods exps ctx cenv cx /\
  ALOOKUP mods src = SOME tops /\ vis <> External /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  label = internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
    (nsid_to_string (src,name)) (MAP SND args) cx.in_deploy /\
  lookup_function label ctx.ctx_functions = SOME callee ==>
  ?ips start final root raw data.
    MEM (set_internal_package_target cenv.ce_target
      (package_internal_fn_unit mods T (K global_nonreentrant_slot) cx.in_deploy
        (if cx.in_deploy then imm_len_mods mods else 0)
        (src,subst_consts_fn_mods (consts_env_mods mods)
          (mut,nr,rr,name,args,dflts,ret,ss)))) ips /\
    compile_internal_fn_bodies ips start = ((),final) /\
    extract_context_with_internals root ips final = SOME (raw,data) /\
    raw.ctx_functions = ctx.ctx_functions /\ lowering_context_ok ctx /\ label <> root /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ips) /\
    EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start)
Proof
  strip_tac >>
  Cases_on `classify_functions_unit mods exps` >>
  rename1 `classify_functions_unit mods exps = classified` >>
  PairCases_on `classified` >>
  rename1 `classify_functions_unit mods exps = (exts,ints,fb,cf,ctors)` >>
  qabbrev_tac `rows = order_internals_unit
    (if cx.in_deploy then deploy_internal_order_unit cf (ints ++ ctors)
     else runtime_internal_order_unit (exported_runtime_fns mods exps) (main_module mods) ints)
    (if cx.in_deploy then ints ++ ctors else ints)` >>
  qabbrev_tac `pack = \(row : num option # function_mutability # bool # bool # string #
    (string # type) list # expr list # type # stmt list).
    set_internal_package_target cenv.ce_target
      (package_internal_fn_unit mods T (K global_nonreentrant_slot) cx.in_deploy
        (if cx.in_deploy then imm_len_mods mods else 0) row)` >>
  qabbrev_tac `ips = MAP pack rows` >>
  qabbrev_tac `root = if cx.in_deploy then "__deploy" else "__entry"` >>
  `?start final raw data.
    compile_internal_fn_bodies ips start = ((),final) /\
    extract_context_with_internals root ips final = SOME (raw,data) /\
    raw.ctx_functions = ctx.ctx_functions /\ lowering_context_ok ctx /\
    EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ips) /\
    EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start)` by
    (irule linked_compiled_package_list >>
     simp[Abbr `root`, Abbr `ips`, Abbr `pack`, Abbr `rows`, combinTheory.o_DEF] >>
     qexistsl_tac [`cenv`,`cf`,`ctors`,`cx`,`exps`,`exts`,`fb`,`ints`,`mods`] >> simp[]) >>
  `label <> root` by (Cases_on `cx.in_deploy` >> simp[Abbr `root`, internal_fn_label_def]) >>
  `MEM label (root :: MAP FST (internal_fn_descriptors ips))` by
    metis_tac[venomInstTheory.lookup_function_mem, extract_context_internal_names] >>
  `?m f. MEM (m,f) rows /\ label = FST (pack (m,f))` by
    (qpat_x_assum `MEM label (_ :: _)` mp_tac >>
     simp_tac std_ss [linked_package_descriptor_names, Abbr `ips`, MAP_MAP_o] >>
     simp_tac (std_ss ++ boolSimps.ETA_ss) [MEM, MEM_MAP, combinTheory.o_DEF] >>
     strip_tac >> rename1 `MEM w rows` >> Cases_on `w` >> metis_tac[]) >>
  `MEM (m,f) (ints ++ ctors)` by
    (qpat_x_assum `MEM (m,f) rows` mp_tac >> Cases_on `cx.in_deploy` >>
     rw[Abbr `rows`, order_internals_unit_def, MEM_FLAT, MEM_MAP, MEM_FILTER,
        PULL_EXISTS, MEM_APPEND]) >>
  drule_all linked_classified_package_origin >> strip_tac >>
  `build_func_ids_mods 0 mods (nsid_to_string (src,name)) =
   build_func_ids_mods 0 mods (nsid_to_string (m,name'))` by
    (qpat_x_assum `label = FST _` mp_tac >>
     simp[Abbr `pack`, subst_consts_fn_mods_def, package_internal_fn_unit_def,
          set_internal_package_target_def] >>
     disch_then (irule o MATCH_MP internal_fn_label_id_11)) >>
  drule_all linked_declaration_by_id >> simp[] >> strip_tac >>
  qexistsl_tac [`ips`,`start`,`final`,`root`,`raw`,`data`] >>
  simp_tac std_ss [] >> conj_tac
  >- (simp_tac std_ss [Abbr `ips`, MEM_MAP] >> qexists_tac `(m,f)` >>
      asm_rewrite_tac[]) >>
  qpat_x_assum `label = FST _` kall_tac >>
  simp_tac std_ss [Abbr `pack`, subst_consts_fn_mods_def,
    package_internal_fn_unit_def, set_internal_package_target_def, LET_THM,
    pairTheory.FST, pairTheory.UNCURRY] >>
  qpat_x_assum `label = internal_fn_label _ _ _ _` (pure_rewrite_tac o single o SYM) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
Theorem linked_selected_internal_return_buffer_flag:
  contract_inv mods exps ctx cenv cx /\
  ALOOKUP mods src = SOME tops /\ vis <> External /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  label = internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
    (nsid_to_string (src,name)) (MAP SND args) cx.in_deploy /\
  lookup_function label ctx.ctx_functions = SOME callee /\
  set_internal_package_target cenv.ce_target
    (package_internal_fn_unit mods use_trans keys cenv.ce_is_ctor pad_len
       (src,(mut,nr,rr,name,args,(dflts' : expr list),ret,ss))) =
    (lbl',ce,params,has_rb,is_nr,key,trans,view,ctor,ilen,ss',rt) ==>
  callee.fn_call_abi.ica_has_memory_return_buffer = SOME has_rb
Proof
  strip_tac >> drule_all linked_selected_internal_package >> strip_tac >>
  qpat_assum `MEM _ ips` (fn th => qabbrev_tac `pkg = ^(rand (rator (concl th)))`) >>
  PairCases_on `pkg` >>
  qpat_assum `Abbrev (_ = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `pkg0 = label /\ pkg3 = has_rb` by
    (qpat_assum `(_,_,_,_,_,_,_,_,_,_,_,_) = set_internal_package_target _ _` mp_tac >>
     qpat_assum `set_internal_package_target _ (package_internal_fn_unit _ use_trans _ _ _ _) = _` mp_tac >>
     qpat_assum `label = internal_fn_label _ _ _ _` mp_tac >>
     drule bodyInvMetadataPropsTheory.contract_inv_constructor >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[set_internal_package_target_def, package_internal_fn_unit_def,
          subst_consts_fn_mods_def, update_cenv_nonreentrant_def,
          entryDispatchPropsTheory.build_compile_env_unit_subst_consts_stmts,
          build_compile_env_unit_def] >> rpt strip_tac >> gvs[] >>
     rpt (pairarg_tac >> simp[])) >>
  `MEM (label,has_rb,pkg1.ce_returns_count) (internal_fn_descriptors ips)` by
    (simp[internal_fn_descriptors_map, MEM_MAP] >>
     goal_assum (drule_at Any) >> simp[]) >>
  `ALL_DISTINCT (ctx_fn_names raw)` by
    fs[lowering_context_ok_def, ctx_fn_names_def] >>
  `lookup_function label raw.ctx_functions = SOME callee` by
    (qpat_assum `raw.ctx_functions = _` (pure_rewrite_tac o single) >>
     first_assum ACCEPT_TAC) >>
  drule_all packaged_ordered_internal_lookup >> strip_tac >>
  qpat_x_assum `lookup_function _ _ = SOME (mk_internal_function _ _ _ _)` mp_tac >>
  qpat_assum `lookup_function label raw.ctx_functions = SOME callee`
    (pure_rewrite_tac o single) >>
  disch_then (SUBST1_TAC o SIMP_RULE (srw_ss()) []) >>
  simp[mk_internal_function_metadata]
QED

Theorem linked_selected_internal_code:
  contract_inv mods exps ctx cenv cx /\
  ALOOKUP mods src = SOME tops /\ vis <> External /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  lbl = internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
    (nsid_to_string (src,name)) (MAP SND args) cx.in_deploy /\
  lookup_function lbl ctx.ctx_functions = SOME callee ==>
  ?ce params has_rb nr' key trans view ctor ilen rt before old entry final
   root ips last raw data.
    set_internal_package_target cenv.ce_target
      (package_internal_fn_unit mods T (K global_nonreentrant_slot) cx.in_deploy
        (if cx.in_deploy then imm_len_mods mods else 0)
        (src,subst_consts_fn_mods (consts_env_mods mods)
          (mut,nr,rr,name,args,dflts,ret,ss))) =
      (lbl,ce,params,has_rb,nr',key,trans,view,ctor,ilen,
        subst_consts_stmts_mods (consts_env_mods mods) ss,rt) /\
    new_block lbl before = (old,entry) /\
    compile_internal_function ce params has_rb nr' key trans view ctor ilen
      (subst_consts_stmts_mods (consts_env_mods mods) ss) rt entry = ((),final) /\
    fn_has_code entry final callee /\
    ALL_DISTINCT (MAP (\bb. bb.bb_label) callee.fn_blocks) /\
    MEM (lbl,ce,params,has_rb,nr',key,trans,view,ctor,ilen,
      subst_consts_stmts_mods (consts_env_mods mods) ss,rt) ips /\
    extract_context_with_internals root ips last = SOME (raw,data) /\
    ALL_DISTINCT (ctx_fn_names raw) /\ lbl <> root /\
    lookup_function lbl raw.ctx_functions = SOME callee
Proof
  strip_tac >> drule_all linked_selected_internal_package >> strip_tac >>
  qpat_assum `MEM _ ips` (fn th => qabbrev_tac `pkg = ^(rand (rator (concl th)))`) >>
  PairCases_on `pkg` >>
  qpat_assum `Abbrev (_ = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `pkg0 = lbl /\ pkg10 = subst_consts_stmts_mods (consts_env_mods mods) ss` by
    (qpat_assum `(_,_,_,_,_,_,_,_,_,_,_,_) = set_internal_package_target _ _` mp_tac >>
     simp_tac std_ss [subst_consts_fn_mods_def, package_internal_fn_unit_def,
       set_internal_package_target_def, LET_THM, pairTheory.PAIR_EQ] >>
     strip_tac >> asm_rewrite_tac[]) >>
  `ALL_DISTINCT (ctx_fn_names raw) /\
    ALL_DISTINCT (MAP (\f. f.fn_name) raw.ctx_functions) /\
    EVERY (\f. ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks)) raw.ctx_functions` by
    (qpat_assum `lowering_context_ok ctx` mp_tac >>
     pure_rewrite_tac [ctx_fn_names_def] >>
     qpat_assum `raw.ctx_functions = _` (pure_rewrite_tac o single) >>
     simp_tac (srw_ss()) [lowering_context_ok_def, ctx_fn_names_def, fn_labels_def, EVERY_MEM]) >>
  `lookup_function pkg0 raw.ctx_functions = SOME callee` by
    (qpat_assum `pkg0 = lbl` (pure_rewrite_tac o single) >>
     qpat_assum `raw.ctx_functions = _` (pure_rewrite_tac o single) >>
     first_assum ACCEPT_TAC) >>
  drule_all extract_context_internal_code_by_labels >> strip_tac >>
  qexistsl_tac [`pkg1`, `pkg2`, `pkg3`, `pkg4`, `pkg5`, `pkg6`, `pkg7`,
    `pkg8`, `pkg9`, `pkg11`, `before`, `old`, `entry`, `after`,
    `root`, `ips`, `final`, `raw`, `data`] >>
  qpat_x_assum `pkg10 = _` SUBST_ALL_TAC >>
  qpat_x_assum `pkg0 = lbl` SUBST_ALL_TAC >>
  qpat_x_assum `lbl = internal_fn_label _ _ _ _` kall_tac >>
  simp[]
QED

