(* Route a raw selector hit to the installed checks for that package. *)
Theory calldataNoneSelectedPrefix
Ancestors
  calldataNoneMetadata externalEntryChecks alist entrySourcePackages entryRejectCode defaultDispatchRouting
  entryPrefixPtr entryPtrSeamPrefix runtimeBodyStartDefs entryValueRevertPtr entryReachBodyFmp acceptedContextPhi
  vyperLoweringCorrect vyperCompiler venomInstIdsProps fragExec
  fragGasOriginPtr ptrDiscipline moduleLoweringProps emitHelperProps
  vyperCalldata vyperInterpreter vyperTypeContract vyperTypeContractContext
  e2eDefs supportedProgram checkedSelectorTableProps list
  venomInst venomWf compileEnv compileVyper constSubst dispatchedValueSelection
  entryDispatchProps entryCheckIntervals actualRegistrationCode loweringShapeProps
  loweringShapeDefs loweringShapeRules venomState venomExecSemantics venomExecProofs
  actualEntryAllocationFrame entryDispatchPtr finite_map moduleLowering words
  allocaFrontierBound exprLoweringProps[qualified,ignore_grammar]

Theorem none_selected_check_prefix:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  supported_program tops /\ source_typing_ok tops am tx /\
  initial_venom_state_rel tops am tx vs /\
  ~EXISTS external_has_defaults (FST (classify_functions tops)) /\
  4 <= LENGTH vs.vs_call_ctx.cc_calldata /\
  FIND (\(n,ts). abi_method_id (type_env tops) n ts =
    cd_selector vs.vs_call_ctx.cc_calldata) (abi_external_signatures tops) =
    SOME (name,tys) ==>
  ?mut nr rr args ret fbody tvs ce pos mincd pay key ut iv rt
    opened checked ce' last func t G tn.
    MEM (mut,nr,rr,name,args,([] : vyperAST$expr list),ret,fbody) (FST (classify_functions tops)) /\
    (?rawbody. vyperInterpreter$lookup_function NONE name External tops =
      SOME (mut,nr,args,[],ret,rawbody) /\
      fbody = subst_consts_stmts (module_consts_env tops []) rawbody) /\
    tys = MAP SND args /\
    OPT_MMAP (evaluate_type (type_env tops)) tys = SOME tvs /\
    set_external_package_target rpolicy.rpol_target
      (package_external_fn tops T (K context$global_nonreentrant_slot)
        (mut,nr,rr,name,args,([] : vyperAST$expr list),ret,fbody)) =
      ("fn_" ++ name,ce,pos,mincd,pay,nr,key,ut,iv,fbody,rt) /\
    ALL_DISTINCT (MAP FST args) /\ pos = build_positional_args ce args /\
    mincd = 4 + SUM (MAP tv_abi_size tvs) /\ mincd < dimword (:256) /\
    LIST_REL (\(argname,ty) (ty',tv). ty = ty' /\
      abi_decoder_coherent ce (type_env tops) ce.ce_struct_fields ty tv /\
      (?loc. FLOOKUP ce.ce_vars argname = SOME loc /\
        var_location_memory_size loc = SOME (type_memory_size tv)) /\
      type_memory_size tv < dimword (:256)) args (ZIP (tys,tvs)) /\
    compile_entry_checks mincd pay opened = ((),checked) /\
    compile_register_positional_args ce pos 4 checked = (ce',last) /\
    fn_has_code opened checked func /\ fn_has_code checked last func /\
    cs_extends opened checked /\ cs_extends checked last /\
    opened.cs_current_bb = "fn_" ++ name /\ opened.cs_current_insts = [] /\
    ~block_is_terminated opened /\
    unit.cu_context.ctx_entry = SOME "__entry" /\
    venomInst$lookup_function "__entry" unit.cu_context.ctx_functions = SOME func /\
    fn_entry_label func = SOME "__entry" /\ fn_inst_ids_distinct func /\
    (?bb. lookup_block "__entry" func.fn_blocks = SOME bb /\
      phi_prefix_length bb.bb_instructions = 0) /\
    entry_prov func
      (vs with <|vs_prev_bb := NONE; vs_current_bb := "__entry";
                 vs_inst_idx := 0|>) FEMPTY = FEMPTY /\
    entry_taint_vars func
      (vs with <|vs_prev_bb := NONE; vs_current_bb := "__entry";
                 vs_inst_idx := 0|>) entry_taint = entry_taint /\
    (!D explicit. gas_origin_ptr_path F (D,0,explicit,unit.cu_context,func,[])
      (vs with <|vs_prev_bb := NONE; vs_current_bb := "__entry";
                 vs_inst_idx := 0|>,FEMPTY,entry_taint) [] (OK t,G,tn)) /\
    vars_pc_only vs t /\ fresh_vars_wrt opened t /\ ~t.vs_halted /\
    t.vs_current_bb = opened.cs_current_bb /\ t.vs_inst_idx = 0 /\
    t.vs_call_ctx = vs.vs_call_ctx /\
    LENGTH t.vs_call_ctx.cc_calldata < dimword (:256) /\ allocas_from 0 t /\
    (ctx_has_dalloca unit.cu_context ==> allocas_below_fmp t) /\
    tn.t_mem = {} /\ tn.t_stor = {} /\ tn.t_trans = {} /\ tn.t_imm = {}
Proof
  strip_tac >> drule venomInstTheory.FIND_MEM >> strip_tac >>
  drule_all none_signature_evaluates >> strip_tac >>
  `ALL_DISTINCT (FLAT (MAP (external_name_keys_toplevel (NONE:num option)) tops))` by
    (fs[source_typing_ok_def] >>
     drule check_contract_external_names_distinct >> simp[contract_keys_def]) >>
  `?rawbody. vyperInterpreter$lookup_function NONE name External tops =
    SOME (mut,nr,args,[],ret,rawbody) /\
    fbody = subst_consts_stmts (module_consts_env tops []) rawbody` by
    suspend "lookup" >>
  qpat_x_assum `fbody = subst_consts_stmts _ rawbody` (mk_asm "compiled_body") >>
  `ALL_DISTINCT (MAP FST
    (build_selectors (type_env tops) (FST (classify_functions tops))))` by
    (fs[source_typing_ok_def] >>
     drule (INST_TYPE [alpha |-> ``:160 word`` ]
       checkedSelectorTablePropsTheory.check_contract_selectors_distinct) >> simp[]) >>
  drule lower_vyper_runtime_unit_context_entry >> strip_tac >>
  rename1 `venomInst$lookup_function "__entry" _ = SOME func` >>
  drule_all lower_runtime_default_free_packages >>
  disch_then (qx_choosel_then [`sels`, `extpkgs`, `intpkgs`, `fbpkg`, `ei`]
       strip_assume_tac) >>
  drule_all run_lowering_entry_label >> strip_tac >>
  `MEM (set_external_package_target rpolicy.rpol_target
      (package_external_fn tops T (K context$global_nonreentrant_slot)
        (mut,nr,rr,name,args,([] : vyperAST$expr list),ret,fbody))) extpkgs` by
    (qpat_assum `extpkgs = _` SUBST1_TAC >>
     simp[MEM_MAP] >> qexists_tac `(mut,nr,rr,name,args,([] : vyperAST$expr list),ret,fbody)` >>
     simp[combinTheory.o_DEF]) >>
  Cases_on `set_external_package_target rpolicy.rpol_target
      (package_external_fn tops T (K context$global_nonreentrant_slot)
        (mut,nr,rr,name,args,([] : vyperAST$expr list),ret,fbody))` >>
  PairCases_on `r` >>
  rename1 `set_external_package_target _ _ = (lbl,ce,pos,mincd,pay,nr',key,ut,iv,pbody,rt)` >>
  `lbl = "fn_" ++ name /\ nr' = nr /\ pbody = fbody` by
    (qpat_assum `set_external_package_target _ _ = _` mp_tac >>
     simp[NoAsms, package_external_fn_def, set_external_package_target_def, LET_THM] >>
     strip_tac >> gvs[]) >>
  qpat_x_assum `lbl = _` SUBST_ALL_TAC >>
  qpat_x_assum `nr' = nr` SUBST_ALL_TAC >>
  qpat_x_assum `pbody = fbody` SUBST_ALL_TAC >>
  qpat_x_assum `tys = _` SUBST_ALL_TAC >>
  drule_all none_selected_package_metadata >> strip_tac >>
  suspend "placement"
QED

Resume none_selected_check_prefix[lookup]:
  drule_all classified_external_source_lookup >> strip_tac >>
  Cases_on `rawdefaults` >> gvs[subst_consts_expr_def] >> metis_tac[]
QED

Resume none_selected_check_prefix[placement]:
  `MAP (FST o SND) sels = MAP FST extpkgs` by
    (qpat_assum `sels = _` SUBST1_TAC >>
     qpat_assum `extpkgs = _` SUBST1_TAC >>
     MATCH_ACCEPT_TAC (CONJUNCT1 runtime_external_selector_labels)) >>
  `ALL_DISTINCT (MAP FST extpkgs)` by
    (qpat_assum `extpkgs = _` SUBST1_TAC >>
     simp[runtime_external_selector_labels] >>
     drule classified_external_labels_distinct >>
     simp[stringTheory.STRCAT_EQNS]) >>
  `ALOOKUP extpkgs ("fn_" ++ name) = SOME (ce,pos,mincd,pay,nr,key,ut,iv,fbody,rt)` by
    (simp[ALOOKUP_ALL_DISTINCT_MEM, stringTheory.STRCAT_EQNS] >>
     fs[stringTheory.STRCAT_EQNS]) >>
  `MEM ("fn_" ++ name) (MAP (FST o SND) sels)` by
    (qpat_assum `MAP (FST o SND) sels = MAP FST extpkgs` SUBST1_TAC >>
     PURE_REWRITE_TAC [MEM_MAP] >>
     qexists_tac `("fn_" ++ name,ce,pos,mincd,pay,nr,key,ut,iv,fbody,rt)` >>
     simp[]) >>
  drule_all run_lowering_selected_entry_code >>
  disch_then (qx_choosel_then [`fallback`, `label_st`, `mid`, `dispatch_st`,
       `opened`, `checked`, `registered_env`, `registered`, `body_end`]
       strip_assume_tac) >>
  suspend "execution"
QED

Resume none_selected_check_prefix[execution]:
  qabbrev_tac `ss = vs with <|vs_prev_bb := NONE; vs_current_bb := "__entry";
    vs_inst_idx := 0|>` >>
  `!fl. linear_dispatch_target vs.vs_call_ctx.cc_calldata
    (MAP (\(sel,lbl,z). (sel,lbl))
      (build_selectors (type_env tops) (FST (classify_functions tops)))) fl =
    "fn_" ++ name` by
    (gen_tac >> drule_all default_raw_selected_target >> simp[Abbr `ss`]) >>
  mp_tac (Q.INST [`pkg` |->
      `("fn_" ++ name,ce,pos,mincd,pay,nr,key,ut,iv,fbody,rt)`,
      `efn` |-> `func`, `elbl` |-> `"__entry"`, `opened` |-> `opened`,
      `fb` |-> `fallback`, `ds` |-> `label_st`, `mid` |-> `mid`,
      `de` |-> `dispatch_st`, `rp` |-> `rpolicy`]
    source_linear_selected_ptr_endpoint) >>
  impl_tac >-
    (qpat_x_assum `sels = _` SUBST_ALL_TAC >>
     qpat_x_assum `extpkgs = _` SUBST_ALL_TAC >>
     qpat_assum `linear_runtime_selected_open _ _ _ _ _ _` mp_tac >>
     simp[stringTheory.STRCAT_EQNS] >>
     fs[]) >>
  disch_then (qx_choosel_then [`t`,`dispatch_prov`,`dispatch_taint`]
    strip_assume_tac) >>
  `vars_pc_only vs t` by
    (irule vars_pc_only_trans >> qexists_tac `ss` >> simp[Abbr `ss`,vars_pc_only_def]) >>
  drule vars_pc_only_fields >> strip_tac >>
  `allocas_below_fmp t` by
    (drule initial_entry_allocas_below_fmp >> disch_then irule >> simp[]) >>
  `allocas_from 0 t` by
    (drule vars_pc_only_allocas >> fs[initial_venom_state_rel_def, allocas_from_def]) >>
  qpat_assum `linear_runtime_dispatch_prefix _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [linear_runtime_dispatch_prefix_def]) >>
  drule_all compile_linear_dispatch_prefix_layout >> strip_tac >>
  `phi_prefix_length b0.bb_instructions = 0 /\
   entry_prov func ss FEMPTY = FEMPTY /\
   entry_taint_vars func ss entry_taint = entry_taint` by
    (Cases_on `b0.bb_instructions` >>
     gvs[get_instruction_def, mk_inst_def, phi_prefix_length_def,
       entry_prov_def, entry_taint_vars_def, phis_prov_def, phis_taint_def,
       Abbr `ss`]) >>
  qexistsl_tac [`mut`,`nr`,`rr`,`args`,`ret`,`fbody`,`tvs`,`ce`,`pos`,
    `mincd`,`pay`,`key`,`ut`,`iv`,`rt`,`opened`,`checked`,
    `registered_env`,`registered`,`func`,`t`,`dispatch_prov`,`dispatch_taint`] >>
  asm "compiled_body" (fn th => simp[th]) >>
  gvs[block_is_terminated_def, Abbr `ss`, entry_taint_def] >>
  metis_tac[]
QED
Finalise none_selected_check_prefix
