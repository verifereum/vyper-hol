(* Installed intervals of a selected external entry in a linked linear runtime. *)
Theory linkedLinearSelectedCode
Ancestors
  defaultDispatchModsRun entryRejectCode entryDispatchProps compileUnit
  compileVyper compileEnv vyperCompiler venomInst venomInstIdsProps fragExec context list pair
  externalEntryChecks runtimeBodyStartDefs alist

Theorem linked_linear_selector_coverage:
  EVERY (\p. IS_SOME (ALOOKUP
      (MAP (set_external_package_target target o package_external_fn_unit mods tr keys) exts)
      (SND p)))
    (MAP (\(sel,l,z). (sel,l)) (build_selectors tenv (MAP SND exts)))
Proof
  `MAP SND (MAP (\(sel,l,z). (sel,l)) (build_selectors tenv (MAP SND exts))) =
    MAP (FST o SND) (build_selectors tenv (MAP SND exts))` by
    (simp_tac std_ss [MAP_MAP_o] >> AP_THM_TAC >> AP_TERM_TAC >>
     simp[FUN_EQ_THM, pairTheory.FORALL_PROD]) >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  `MEM (SND p) (MAP (FST o SND) (build_selectors tenv (MAP SND exts)))` by
    metis_tac[MEM_MAP] >>
  `MAP (FST o SND) (build_selectors tenv (MAP SND exts)) =
    MAP FST (MAP (set_external_package_target target o package_external_fn_unit mods tr keys)
      exts)` by simp[linked_runtime_selector_labels] >>
  Cases_on `ALOOKUP
    (MAP (set_external_package_target target o package_external_fn_unit mods tr keys) exts)
    (SND p)` >> fs[alistTheory.ALOOKUP_NONE]
QED

Theorem linked_linear_selected_registration_code:
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  ~EXISTS (external_has_defaults o SND) exts /\
  MEM (src,(mut,nr,rr,name,args,[],ret,body_code)) exts /\
  set_external_package_target rp.rpol_target
    (package_external_fn_unit mods T (K global_nonreentrant_slot)
      (src,(mut,nr,rr,name,args,[],ret,body_code))) =
    (lbl,ce,pos,mc,pay,nr,key,tr,view,body_code,rt) ==>
  ?fn fl ds mid de fallback_open opened checked registered_env registered last.
    unit.cu_context.ctx_entry = SOME "__entry" /\
    venomInst$lookup_function "__entry" unit.cu_context.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME "__entry" /\ fn_inst_ids_distinct fn /\
    linear_runtime_dispatch_prefix fl ds mid de /\
    linear_runtime_fallback_open
      (MAP (\(sel,l,z). (sel,l))
        (build_selectors (type_env_all_modules mods) (MAP SND exts)))
      (MAP (set_external_package_target rp.rpol_target o
        package_external_fn_unit mods T (K global_nonreentrant_slot)) exts)
      fl mid de fallback_open /\
    fn_has_code ds fallback_open fn /\
    ALL_DISTINCT (MAP SND (MAP (\(sel,l,z). (sel,l))
      (build_selectors (type_env_all_modules mods) (MAP SND exts)))) /\
    linear_runtime_selected_open
      (MAP (\(sel,l,z). (sel,l))
        (build_selectors (type_env_all_modules mods) (MAP SND exts)))
      (MAP (set_external_package_target rp.rpol_target o
        package_external_fn_unit mods T (K global_nonreentrant_slot)) exts)
      mid de (lbl,ce,pos,mc,pay,nr,key,tr,view,body_code,rt) opened /\
    fn_has_code ds de fn /\ fn_has_code de opened fn /\ cs_extends de opened /\
    de.cs_next_var <= opened.cs_next_var /\
    ds.cs_current_bb = "__entry" /\ ds.cs_current_insts = [] /\ ds.cs_next_var = 0 /\
    opened.cs_current_bb = lbl /\ opened.cs_current_insts = [] /\
    ~block_is_terminated opened /\
    compile_entry_checks mc pay opened = ((),checked) /\
    compile_register_positional_args ce pos 4 checked = (registered_env,registered) /\
    compile_guarded_body registered_env nr key tr view body_code rt registered = ((),last) /\
    fn_has_code opened checked fn /\ fn_has_code checked registered fn /\
    fn_has_code registered last fn /\ cs_extends opened checked /\ cs_extends checked registered
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all (SIMP_RULE pure_ss [LET_THM] default_unit_linear_run) >>
  disch_then (qx_choose_then `ips` strip_assume_tac) >>
  drule run_lowering_entry >>
  disch_then (CONJUNCTS_THEN2 assume_tac (qx_choose_then `fn` assume_tac)) >>
  `fn_entry_label fn = SOME "__entry"` by
    (drule_all_then ACCEPT_TAC run_lowering_entry_label) >>
  `MEM (lbl,ce,pos,mc,pay,nr,key,tr,view,body_code,rt)
      (MAP (set_external_package_target rp.rpol_target o
        package_external_fn_unit mods T (K global_nonreentrant_slot)) exts)` by
    (simp[MEM_MAP] >>
     qexists_tac `(src,(mut,nr,rr,name,args,[],ret,body_code))` >>
     simp[] >>
     qpat_assum `set_external_package_target _ _ = _`
       (mp_tac o SYM) >>
     PURE_REWRITE_TAC [package_external_fn_unit_def, LENGTH] >>
     disch_then ACCEPT_TAC) >>
  qabbrev_tac `packs = MAP (set_external_package_target rp.rpol_target o
    package_external_fn_unit mods T (K global_nonreentrant_slot)) exts` >>
  qabbrev_tac `sels = build_selectors (type_env_all_modules mods) (MAP SND exts)` >>
  `MAP (FST o SND) sels = MAP FST packs /\
    EVERY (\p. isPREFIX "fn_" (FST p)) packs` by
    simp[Abbr `sels`, Abbr `packs`, linked_runtime_selector_labels] >>
  `EVERY (\(sel,lbl,z). isPREFIX "fn_" lbl) sels` by
    simp[Abbr `sels`, loweringShapePropsTheory.build_selectors_fn_labels] >>
  drule_all runtime_ordinary_package_labels_distinct >> strip_tac >>
  `MEM lbl (MAP (FST o SND) sels)` by
    (PURE_ASM_REWRITE_TAC [] >> simp[MEM_MAP] >>
     qexists_tac `(lbl,ce,pos,mc,pay,nr,key,tr,view,body_code,rt)` >> simp[]) >>
  `ALOOKUP packs lbl = SOME (ce,pos,mc,pay,nr,key,tr,view,body_code,rt)` by
    metis_tac[ALOOKUP_ALL_DISTINCT_MEM] >>
  drule_all run_lowering_selected_entry_code >>
  disch_then (qx_choosel_then [`fl`,`ds`,`mid`,`de`,`opened`,`checked`,
    `registered_env`,`registered`,`last`] strip_assume_tac) >>
  drule_all run_lowering_linear_dispatch_code >>
  disch_then (qx_choosel_then [`fl'`,`ds'`,`mid'`,`de'`,`fallback_open`] strip_assume_tac) >>
  `fl = fl' /\ ds = ds' /\ mid = mid' /\ de = de'` by
    (fs[linear_runtime_dispatch_prefix_def] >>
     qpat_x_assum `(_,_) = fresh_label _ _ ` (assume_tac o SYM) >> gvs[]) >>
  `MAP SND (MAP (\(sel,l,z). (sel,l)) sels) = MAP (FST o SND) sels` by
    (simp_tac std_ss [MAP_MAP_o] >> AP_THM_TAC >> AP_TERM_TAC >>
     simp[FUN_EQ_THM, pairTheory.FORALL_PROD]) >>
  qexistsl_tac [`fn`,`fl`,`ds`,`mid`,`de`,`fallback_open`,`opened`,`checked`,
    `registered_env`,`registered`,`last`] >>
  fs[block_is_terminated_def, Abbr `packs`, Abbr `sels`]
QED
