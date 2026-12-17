(* Ordinary entry checks depend on classified membership, not source names. *)
Theory dispatchedValueEntry
Ancestors entryRejectCode compileVyper moduleLowering supportedProgram
  compileEnv vyperCompiler venomInst emitHelper list externalEntryChecks
  runtimeBodyStartDefs alist

Theorem source_member_entry_check_code_nr:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  supported_program tops /\
  ~EXISTS external_has_defaults (FST (classify_functions tops)) /\
  MEM (mut,nr,rr,name,args,[],ret,fbody) (FST (classify_functions tops)) /\
  venomInst$lookup_function "__entry" unit.cu_context.ctx_functions = SOME efn /\
  fn_entry_label efn = SOME elbl ==>
  ?fb ds mid de opened checked min_cds ce pos key tr view body rt.
    linear_runtime_dispatch_prefix fb ds mid de /\
    linear_runtime_selected_open
      (MAP (\(sel,l,z). (sel,l))
        (build_selectors (type_env tops) (FST (classify_functions tops))))
      (MAP (set_external_package_target rpolicy.rpol_target o
        package_external_fn tops T (K global_nonreentrant_slot))
        (FST (classify_functions tops)))
      mid de ("fn_" ++ name,ce,pos,min_cds,mut = Payable,nr,key,tr,view,body,rt) opened /\
    fn_has_code ds de efn /\ fn_has_code de opened efn /\
    ds.cs_current_bb = elbl /\ ds.cs_current_insts = [] /\ ds.cs_next_var = 0 /\
    compile_entry_checks min_cds (mut = Payable) opened = ((),checked) /\
    fn_has_code opened checked efn /\
    opened.cs_current_bb = "fn_" ++ name /\
    opened.cs_current_insts = [] /\ ~block_is_terminated opened
Proof
  strip_tac >>
  Cases_on `classify_functions tops` >> PairCases_on `r` >>
  rename1 `classify_functions tops = (exts,ints,fb_src,ctor)` >>
  fs[] >>
  `~EXISTS external_has_defaults exts` by fs[] >>
  drule_all lower_vyper_runtime_legacy_packages >>
  simp_tac std_ss [LET_THM] >> strip_tac >>
  `elbl = "__entry"` by
    (drule_all lower_vyper_runtime_unit_entry_label >> simp[]) >>
  qabbrev_tac `pack = set_external_package_target rpolicy.rpol_target
    (package_external_fn tops T (K global_nonreentrant_slot)
      (mut,nr,rr,name,args,([]:expr list),ret,fbody))` >>
  PairCases_on `pack` >>
  `pack0 = "fn_" ++ name /\ pack4 = (mut = Payable) /\ pack5 = nr` by
    (qpat_x_assum `Abbrev _` mp_tac >>
     simp[markerTheory.Abbrev_def, package_external_fn_def, set_external_package_target_def]) >>
  `MEM (pack0,pack1,pack2,pack3,pack4,pack5,pack6,pack7,pack8,pack9,pack10)
    (MAP (set_external_package_target rpolicy.rpol_target o
          package_external_fn tops T (K global_nonreentrant_slot)) exts)` by
    (qpat_assum `Abbrev _` (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     simp[MEM_MAP] >>
     qexists_tac `(mut,nr,rr,name,args,([]:expr list),ret,fbody)` >> simp[]) >>
  `MAP (FST o SND) (build_selectors (type_env tops) exts) =
    MAP FST (MAP (set_external_package_target rpolicy.rpol_target o
       package_external_fn tops T (K global_nonreentrant_slot)) exts)` by
    simp[runtime_external_selector_labels] >>
  `EVERY (\p. isPREFIX "fn_" (FST p))
    (MAP (set_external_package_target rpolicy.rpol_target o
       package_external_fn tops T (K global_nonreentrant_slot)) exts)` by
    (simp[EVERY_MAP, EVERY_MEM] >> gen_tac >> PairCases_on `x` >>
     simp[package_external_fn_def, set_external_package_target_def]) >>
  `EVERY (\(sel,lbl,z). isPREFIX "fn_" lbl) (build_selectors (type_env tops) exts)` by
    simp[loweringShapePropsTheory.build_selectors_fn_labels] >>
  drule_all runtime_ordinary_package_labels_distinct >> strip_tac >>
  `MEM pack0 (MAP (FST o SND) (build_selectors (type_env tops) exts))` by
    (PURE_ASM_REWRITE_TAC [] >> PURE_ONCE_REWRITE_TAC [MEM_MAP] >>
     qexists_tac `(pack0,pack1,pack2,pack3,pack4,pack5,pack6,pack7,pack8,pack9,pack10)` >> ASM_REWRITE_TAC [pairTheory.FST]) >>
  `ALOOKUP (MAP (set_external_package_target rpolicy.rpol_target o
       package_external_fn tops T (K global_nonreentrant_slot)) exts) pack0 =
    SOME (pack1,pack2,pack3,pack4,pack5,pack6,pack7,pack8,pack9,pack10)` by
    metis_tac[ALOOKUP_ALL_DISTINCT_MEM] >>
  drule_all run_lowering_selected_entry_code >> strip_tac >>
  qexistsl_tac [`fl`, `sf`, `mid`, `sd`, `sc`, `sk`, `pack3`, `pack1`, `pack2`,
                `pack6`, `pack7`, `pack8`, `pack9`, `pack10`] >>
  gvs[block_is_terminated_def]
QED
