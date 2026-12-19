Theory entryRejectCode
Ancestors
  entryCodeOwnership moduleLowering compileEnv list pair
  loweringShapeProps loweringShapeDefs loweringShapeRules vyperCompiler venomInst
  entryBodyBoundLabels entryCompileIntervals entryInternalAppend entryLinearAppend
  entryPrefixRetention fragExec venomExecProofs emitHelperProps
  allocaFrontierBound venomWf removeUnusedSsaProofs venomWfProps
  groupedInternalLabels compileVyper externalEntryShape entryRawFunction
  loweringPackageInsts runtimeBodyStartDefs sorting stmtLowering
  groupedEntryCounters exprLoweringProps alist

Theorem compile_runtime_entry_intervals[local]:
  compile_generate_runtime sels exts ints fb Linear buckets meta dense info sa =
    ((),sz) ==>
  ?fl sf mid sd sx jump sn se.
    fresh_label "fallback" sa = (fl,sf) /\
    compile_linear_dispatch_prefix fl sf = (mid,sd) /\
    compile_linear_fn_checks mid (MAP (\(sel,lbl,_). (sel,lbl)) sels) exts sd = ((),sx) /\
    emit_inst JMP [Label fl] [] sx = ((),jump) /\
    new_block fl jump = (jump.cs_current_bb,sn) /\
    (case fb of
       NONE => compile_empty_revert
     | SOME (ce,pay,nr,key,tr,view,stmts,rt) =>
         compile_fallback_body ce pay nr key tr view stmts rt) sn = ((),se) /\
    compile_internal_fn_bodies ints se = ((),sz) /\
    cs_extends sa sf /\ cs_extends sf sd /\ cs_extends sd sn /\
    cs_extends sn se /\ cs_extends se sz
Proof
  simp[compile_generate_runtime_def, LET_THM, comp_ignore_bind_def, comp_bind_def,
       comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> rw[oneTheory.one] >>
  rename1 `fresh_label "fallback" sa = (fl,sf)` >>
  rename1 `compile_linear_dispatch_prefix fl sf = (mid,sd)` >>
  rename1 `compile_linear_fn_checks mid _ exts sd = ((),sx)` >>
  rename1 `emit_inst JMP [Label fl] [] sx = ((),jump)` >>
  rename1 `new_block fl jump = (_,sn)` >>
  rename1 `compile_internal_fn_bodies ints se = ((),sz)` >>
  `cs_extends sa sf /\ cs_extends sf sd` by
    metis_tac[cs_appends_def, cs_appends_prims, compile_linear_dispatch_prefix_labels, SND] >>
  `cs_extends sd sx` by
    (qspecl_then [`MAP (\(sel,lbl,tag). (sel,lbl)) sels`,`exts`,`mid`,`K T`]
       mp_tac compile_linear_fn_checks_labels >>
     simp[] >> disch_then (qspec_then `sd` mp_tac) >> simp[]) >>
  `cs_extends sx jump /\ cs_extends jump sn` by
    metis_tac[emit_inst_labels, cs_extends_new_block, SND] >>
  `cs_extends sn se` by
    (Cases_on `fb` >> gvs[]
     >- metis_tac[compile_empty_revert_labels, SND] >>
     PairCases_on `x` >> gvs[] >> metis_tac[compile_fallback_body_labels, SND]) >>
  `cs_extends se sz` by
    metis_tac[cs_appends_def, cs_appends_internal_fn_bodies] >>
  `cs_extends sd sn` by metis_tac[cs_extends_trans] >>
  gvs[new_block_def, LET_THM] >> metis_tac[]
QED

Theorem compile_runtime_without_internals_prefix[local]:
  compile_generate_runtime sels exts ints fb Linear buckets meta dense info sa =
    ((),sz) ==>
  ?se.
    compile_generate_runtime sels exts [] fb Linear buckets meta dense info sa =
      ((),se) /\
    compile_internal_fn_bodies ints se = ((),sz)
Proof
  strip_tac >> drule compile_runtime_entry_intervals >> strip_tac >>
  qexists_tac `se` >> simp[] >>
  simp[compile_generate_runtime_def, comp_ignore_bind_def, comp_bind_def,
       comp_return_def, compile_internal_fn_bodies_def]
QED

Theorem runtime_entry_label_class[local]:
  compile_generate_runtime sels exts [] fb Linear bc mb db ei
    (initial_compile_state "__entry") = ((),se) /\
  EVERY (\(lbl,ce,pa,mc,pay,nr,key,tr,view,stmts,rt). jump_label_ok lbl) exts ==>
  EVERY (\l. l = "__entry" \/ jump_label_ok l)
    (MAP (\bb. bb.bb_label) (all_blocks se))
Proof
  strip_tac >>
  `EVERY (\l. l = "__entry" \/ jump_label_ok l)
    (MAP (\bb. bb.bb_label) (all_blocks (SND
      (compile_generate_runtime sels exts [] fb Linear bc mb db ei
        (initial_compile_state "__entry")))))` suffices_by simp[] >>
  irule bound_labels_runtime_linear_no_internals >>
  conj_tac >- simp[jump_label_ok_def] >>
  simp[initial_compile_state_def, all_blocks_def] >>
  gvs[EVERY_MEM, FORALL_PROD] >> metis_tac[]
QED

Theorem runtime_entry_delimiter_exclusion[local]:
  compile_generate_runtime sels exts [] fb Linear bc mb db ei
    (initial_compile_state "__entry") = ((),se) /\
  EVERY (\(lbl,ce,pa,mc,pay,nr,key,tr,view,stmts,rt). jump_label_ok lbl) exts /\
  EVERY (\d. internal_label_ok (FST d)) ds ==>
  !d. MEM d ds ==> ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks se))
Proof
  strip_tac >> drule_all runtime_entry_label_class >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  `internal_label_ok (FST d)` by gvs[EVERY_MEM] >>
  `FST d <> "__entry"` by (strip_tac >> gvs[internal_label_ok_def]) >>
  metis_tac[jump_label_ok_names]
QED

Theorem internal_fn_bodies_all_blocks_prefix[local]:
  compile_internal_fn_bodies ints se = ((),sz) ==>
  ?tail. all_blocks sz = all_blocks se ++ tail
Proof
  Cases_on `ints = []`
  >- simp[compile_internal_fn_bodies_def, comp_return_def] >>
  metis_tac[internal_fn_bodies_retains_prefix]
QED

Theorem runtime_packaged_entry_retains[local]:
  compile_generate_runtime sels exts ints fb Linear bc mb db ei
    (initial_compile_state "__entry") = ((),sz) /\
  EVERY (\(lbl,ce,pa,mc,pay,nr,key,tr,view,stmts,rt). jump_label_ok lbl) exts /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  package_internal_blocks (internal_fn_descriptors ints) (all_blocks sz) =
    SOME (eb,fs) ==>
  ?se. compile_generate_runtime sels exts [] fb Linear bc mb db ei
    (initial_compile_state "__entry") = ((),se) /\
    (!bb. MEM bb (all_blocks se) ==> MEM bb eb)
Proof
  strip_tac >> drule compile_runtime_without_internals_prefix >> strip_tac >>
  `!d. MEM d (internal_fn_descriptors ints) ==>
    ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks se))` by
    (metis_tac[runtime_entry_delimiter_exclusion]) >>
  drule internal_fn_bodies_all_blocks_prefix >> strip_tac >>
  qexists_tac `se` >> simp[] >> rpt strip_tac >>
  irule package_internal_blocks_prefix_mem >> simp[] >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Theorem run_lowering_retained_entry:
  run_lowering sels exts ints fb rp bc mb db ei "__entry" = SOME u /\
  EVERY (\(lbl,ce,pa,mc,pay,nr,key,tr,view,stmts,rt). jump_label_ok lbl) exts /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  lookup_function "__entry" u.cu_context.ctx_functions = SOME efn ==>
  ?se. compile_generate_runtime sels exts [] fb Linear bc mb db ei
    (initial_compile_state "__entry") = ((),se) /\
    (!bb. MEM bb (all_blocks se) ==>
      lookup_block bb.bb_label efn.fn_blocks = SOME bb)
Proof
  strip_tac >>
  qpat_x_assum `run_lowering _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[run_lowering_def] >> strip_tac >> pairarg_tac >>
  gvs[AllCaseEqs(), lowering_policy_ok_def] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) efn.fn_blocks)` by
    (drule lowering_context_ok_bridge >> strip_tac >>
     `MEM efn ctx.ctx_functions` by metis_tac[lookup_function_MEM] >>
     gvs[EVERY_MEM, fn_labels_def] >> metis_tac[]) >>
  qpat_assum `extract_context_with_internals _ _ _ = _`
    (mp_tac o REWRITE_RULE [extract_context_with_internals_def]) >>
  strip_tac >> gvs[AllCaseEqs()] >>
  fs[GSYM all_blocks_def] >>
  drule_all runtime_packaged_entry_retains >> strip_tac >>
  `efn.fn_blocks = order_abi_encode_blocks entry_blocks` by (drule_all extracted_entry_blocks >> simp[]) >>
  qexists_tac `se` >> simp[] >> rpt strip_tac >>
  irule MEM_lookup_block >> gvs[order_abi_encode_blocks_mem]
QED

Theorem run_lowering_linear_dispatch_code:
  run_lowering sels exts ints fb rp bc mb db ei "__entry" = SOME u /\
  EVERY (\(lbl,ce,pa,mc,pay,nr,key,tr,view,stmts,rt). jump_label_ok lbl) exts /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  lookup_function "__entry" u.cu_context.ctx_functions = SOME efn ==>
  ?fl sf mid sd sc.
    linear_runtime_dispatch_prefix fl sf mid sd /\
    linear_runtime_fallback_open (MAP (\(sel,lbl,z). (sel,lbl)) sels)
      exts fl mid sd sc /\
    sf.cs_current_bb = "__entry" /\ sf.cs_current_insts = [] /\ sf.cs_next_var = 0 /\
    fn_has_code sf sc efn
Proof
  strip_tac >> drule_all run_lowering_retained_entry >> strip_tac >>
  drule compile_runtime_entry_intervals >> simp[] >> strip_tac >>
  gvs[compile_internal_fn_bodies_def, comp_return_def] >>
  `fn_has_code sf sn efn` by
    metis_tac[fn_has_code_retained_interval, cs_extends_trans] >>
  `sf.cs_current_bb = "__entry" /\ sf.cs_current_insts = [] /\
    sf.cs_next_var = 0` by fs[fresh_label_def, initial_compile_state_def] >>
  qexistsl_tac [`fl`,`sf`,`mid`,`sd`,`sn`] >> simp[linear_runtime_dispatch_prefix_def] >>
  simp[linear_runtime_fallback_open_def] >> qexistsl_tac [`sx`,`jump`] >> simp[]
QED

Theorem run_grouped_lowering_retained_entry_prefix:
  run_grouped_lowering groups ips fb rp "__entry" = SOME u /\
  EVERY group_entry_labels_ok groups /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ips) /\
  lookup_function "__entry" u.cu_context.ctx_functions = SOME efn ==>
  ?se rest. compile_generate_grouped_runtime groups [] fb
    (initial_compile_state "__entry") = ((),se) /\
    efn.fn_blocks = order_abi_encode_blocks (all_blocks se ++ rest)
Proof
  strip_tac >> drule_all grouped_internal_run_labels >> strip_tac >>
  qpat_assum `extract_context_with_internals _ _ _ = _`
    (mp_tac o REWRITE_RULE [extract_context_with_internals_def]) >>
  strip_tac >> gvs[AllCaseEqs()] >>
  fs[GSYM all_blocks_def] >>
  `!d. MEM d (internal_fn_descriptors ips) ==>
    ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks start))` by
    (simp[MEM_MAP] >> fs[EVERY_MEM] >> metis_tac[]) >>
  drule internal_fn_bodies_all_blocks_prefix >> strip_tac >>
  `efn.fn_blocks = order_abi_encode_blocks entry_blocks` by (drule_all extracted_entry_blocks >> simp[]) >>
  simp[] >> metis_tac[package_internal_blocks_prefix]
QED

Theorem run_grouped_lowering_dispatch_code:
  run_grouped_lowering groups ips fb rp "__entry" = SOME unit /\
  EVERY group_entry_labels_ok groups /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ips) /\
  lookup_function "__entry" unit.cu_context.ctx_functions = SOME fn ==>
  ?sf fallback jobs sd sx sn se.
    fresh_label "fallback" (initial_compile_state "__entry") = (fallback,sf) /\
    sf.cs_current_bb = "__entry" /\ sf.cs_current_insts = [] /\
    sf.cs_next_var = 0 /\ sf.cs_next_id = 0 /\
    compile_group_dispatch_linear groups fallback sf = (jobs,sd) /\
    fn_has_code sf sd fn /\ fn_has_code sd sx fn /\
    compile_external_jobs jobs sd = ((),sx) /\
    new_block fallback sx = (sx.cs_current_bb,sn) /\
    sn.cs_current_bb = fallback /\ sn.cs_current_insts = [] /\
    (case fb of
       NONE => compile_empty_revert
     | SOME (ce,pay,nr,key,tr,view,stmts,rt) =>
         compile_fallback_body ce pay nr key tr view stmts rt) sn = ((),se) /\
    fn_has_code sn se fn /\
    EVERY group_job_label_ok jobs /\
    cs_extends sf sd /\ cs_extends sd se /\ cs_extends sx se /\
    ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks se)) /\
    (!bb. MEM bb (all_blocks se) ==>
       lookup_block bb.bb_label fn.fn_blocks = SOME bb)
Proof
  strip_tac >> drule_all run_grouped_lowering_retained_entry_prefix >>
  disch_then (qx_choosel_then [`se`,`rest`] strip_assume_tac) >>
  drule run_grouped_lowering_context >>
  disch_then (strip_assume_tac o MATCH_MP lowering_context_ok_bridge) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks)` by
    (`MEM fn unit.cu_context.ctx_functions` by metis_tac[lookup_function_MEM] >>
     gvs[EVERY_MEM, fn_labels_def] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks se ++ rest))` by
    (qsuff_tac `PERM (MAP (\bb. bb.bb_label) fn.fn_blocks)
                    (MAP (\bb. bb.bb_label) (all_blocks se ++ rest))`
     >- metis_tac[ALL_DISTINCT_PERM] >>
     asm_rewrite_tac[] >> irule PERM_MAP >> simp[order_abi_encode_blocks_perm]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks se))` by
    fs[MAP_APPEND, ALL_DISTINCT_APPEND] >>
  `!bb. MEM bb (all_blocks se) ==> lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (rpt strip_tac >> irule MEM_lookup_block >> fs[order_abi_encode_blocks_mem, MEM_APPEND]) >>
  drule_all compile_grouped_runtime_entry_layout >>
  disch_then (qx_choosel_then [`fl`,`sf`,`jobs`,`sd`,`sx`,`sn`] strip_assume_tac) >>
  `cs_extends sd se` by metis_tac[cs_extends_trans] >>
  `fn_has_code sf sd fn /\ fn_has_code sd sx fn` by
    metis_tac[fn_has_code_retained_interval] >>
  `fn_has_code sn se fn` by metis_tac[fn_has_code_endpoint_coverage] >>
  `sn.cs_current_bb = fl /\ sn.cs_current_insts = []` by metis_tac[new_block_props] >>
  qexistsl_tac [`sf`,`fl`,`jobs`,`sd`,`sx`,`sn`,`se`] >>
  asm_rewrite_tac[] >>
  qpat_x_assum `fresh_label _ _ = _` mp_tac >>
  simp[fresh_label_def, initial_compile_state_def]
QED

Theorem run_lowering_fallback_revert_code:
  run_lowering sels exts ints NONE rp bc mb db ei "__entry" = SOME u /\
  EVERY (\(lbl,ce,pa,mc,pay,nr,key,tr,view,ss,rt). jump_label_ok lbl) exts /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  lookup_function "__entry" u.cu_context.ctx_functions = SOME efn ==>
  ?fl sf mid sd checks se.
    linear_runtime_dispatch_prefix fl sf mid sd /\
    linear_runtime_fallback_open (MAP (\(sel,lbl,z). (sel,lbl)) sels)
      exts fl mid sd checks /\
    compile_empty_revert checks = ((),se) /\
    sf.cs_current_bb = "__entry" /\ sf.cs_current_insts = [] /\
    sf.cs_next_var = 0 /\ checks.cs_current_bb = fl /\
    checks.cs_current_insts = [] /\
    fn_has_code sf sd efn /\ fn_has_code sd checks efn /\
    fn_has_code sf checks efn /\ fn_has_code checks se efn
Proof
  strip_tac >> drule_all run_lowering_retained_entry >> strip_tac >>
  drule compile_runtime_entry_intervals >> simp[] >> strip_tac >>
  gvs[compile_internal_fn_bodies_def, comp_return_def] >>
  `fn_has_code sf sd efn /\ fn_has_code sd sn efn /\
    fn_has_code sf sn efn /\ fn_has_code sn se efn` by
    metis_tac[fn_has_code_retained_interval, cs_extends_trans] >>
  `sn.cs_current_bb = fl /\ sn.cs_current_insts = []` by metis_tac[new_block_props] >>
  `sf.cs_current_bb = "__entry" /\ sf.cs_current_insts = [] /\
    sf.cs_next_var = 0` by
    fs[fresh_label_def, initial_compile_state_def] >>
  `linear_runtime_fallback_open (MAP (\(sel,lbl,z). (sel,lbl)) sels)
    exts fl mid sd sn` by
    (simp[linear_runtime_fallback_open_def] >>
     qexistsl_tac [`sx`,`jump`] >> simp[]) >>
  qexistsl_tac [`sf`,`mid`,`sd`,`sn`,`se`] >> simp[linear_runtime_dispatch_prefix_def]
QED

(* The emitted fallback interval includes the payable check and the body. *)
Theorem run_lowering_fallback_interval_code:
  run_lowering sels exts ints (SOME (ce,pay,nr,key,tr,view,stmts,rt))
    rp bc mb db ei "__entry" = SOME u /\
  EVERY (\(lbl,ce,pa,mc,pay,nr,key,tr,view,ss,rt). jump_label_ok lbl) exts /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  lookup_function "__entry" u.cu_context.ctx_functions = SOME efn ==>
  ?fl sf mid sd checks st se.
    linear_runtime_dispatch_prefix fl sf mid sd /\
    linear_runtime_fallback_open (MAP (\(sel,lbl,z). (sel,lbl)) sels)
      exts fl mid sd checks /\
    compile_entry_checks 4 pay checks = ((),st) /\
    compile_guarded_body ce nr key tr view stmts rt st = ((),se) /\
    cs_extends sf sd /\ cs_extends sd checks /\
    cs_extends checks st /\ cs_extends st se /\
    fn_has_code sf sd efn /\ fn_has_code sd checks efn /\
    fn_has_code checks st efn /\ fn_has_code st se efn /\
    checks.cs_current_bb = fl /\ checks.cs_current_insts = [] /\
    sf.cs_current_bb = "__entry" /\ sf.cs_current_insts = [] /\
    sf.cs_next_var = 0
Proof
  strip_tac >> drule_all run_lowering_retained_entry >> strip_tac >>
  drule compile_runtime_entry_intervals >> simp[] >> strip_tac >>
  gvs[compile_internal_fn_bodies_def, comp_return_def] >>
  Cases_on `compile_entry_checks 4 pay sn` >>
  rename1 `compile_entry_checks 4 pay sn = (res,sk)` >> Cases_on `res` >>
  `compile_guarded_body ce nr key tr view stmts rt sk = ((),se)` by
    (qpat_x_assum `compile_fallback_body _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     qpat_assum `compile_entry_checks _ _ _ = _` mp_tac >>
     simp[compile_fallback_body_def, compile_entry_checks_def,
          comp_bind_def, comp_ignore_bind_def, comp_return_def, ELIM_UNCURRY] >>
     strip_tac >>
     gvs[compile_entry_checks_def, comp_bind_def, comp_ignore_bind_def,
         comp_return_def, ELIM_UNCURRY]) >>
  imp_res_tac (SRULE [cs_appends_def] cs_appends_entry_checks) >>
  imp_res_tac (SRULE [cs_appends_def] cs_appends_guarded_body) >>
  `fn_has_code sf sd efn /\ fn_has_code sd sn efn /\
    fn_has_code sn sk efn /\ fn_has_code sk se efn` by
    metis_tac[fn_has_code_retained_interval, cs_extends_trans] >>
  `sn.cs_current_bb = fl /\ sn.cs_current_insts = []` by metis_tac[new_block_props] >>
  `sf.cs_current_bb = "__entry" /\ sf.cs_current_insts = [] /\
    sf.cs_next_var = 0` by
    fs[fresh_label_def, initial_compile_state_def] >>
  `linear_runtime_fallback_open (MAP (\(sel,lbl,z). (sel,lbl)) sels)
    exts fl mid sd sn` by
    (simp[linear_runtime_fallback_open_def] >>
     qexistsl_tac [`sx`,`jump`] >> simp[]) >>
  qexistsl_tac [`sf`,`mid`,`sd`,`sn`,`sk`,`se`] >> simp[linear_runtime_dispatch_prefix_def]
QED

Theorem run_lowering_fallback_check_code:
  run_lowering sels exts ints (SOME (ce,F,nr,key,tr,view,stmts,rt))
    rp bc mb db ei "__entry" = SOME u /\
  EVERY (\(lbl,ce,pa,mc,pay,nr,key,tr,view,ss,rt). jump_label_ok lbl) exts /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  lookup_function "__entry" u.cu_context.ctx_functions = SOME efn ==>
  ?fl sf mid sd sc sk.
    linear_runtime_dispatch_prefix fl sf mid sd /\
    linear_runtime_fallback_open (MAP (\(sel,lbl,z). (sel,lbl)) sels)
      exts fl mid sd sc /\
    compile_entry_checks 0 F sc = ((),sk) /\
    sc.cs_current_bb = fl /\ sc.cs_current_insts = [] /\
    sf.cs_current_bb = "__entry" /\ sf.cs_current_insts = [] /\
    sf.cs_next_var = 0 /\
    fn_has_code sf sd efn /\ fn_has_code sd sc efn /\ fn_has_code sc sk efn
Proof
  strip_tac >> drule_all run_lowering_fallback_interval_code >> strip_tac >>
  `compile_entry_checks 0 F checks = ((),st)` by
    fs[compile_entry_checks_def] >>
  qexistsl [`fl`, `sf`, `mid`, `sd`, `checks`, `st`] >> simp[]
QED

Theorem compile_linear_fn_checks_append[local]:
  !pre post s.
    compile_linear_fn_checks mid (pre ++ post) packages s =
    comp_ignore_bind (compile_linear_fn_checks mid pre packages)
      (compile_linear_fn_checks mid post packages) s
Proof
  Induct >> simp[compile_linear_fn_checks_def, comp_ignore_bind_def,
    comp_bind_def, comp_return_def, ELIM_UNCURRY] >>
  gen_tac >> PairCases_on `h` >> fs[compile_linear_fn_checks_def, comp_ignore_bind_def,
    comp_bind_def, ELIM_UNCURRY]
QED

Theorem first_selector_split[local]:
  !sels. MEM lbl (MAP SND sels) ==>
    ?pre sel post. sels = pre ++ (sel,lbl)::post /\ ~MEM lbl (MAP SND pre)
Proof
  Induct >> simp[] >> gen_tac >> PairCases_on `h` >>
  Cases_on `lbl = h1` >> simp[]
  >- (qexists_tac `[]` >> simp[]) >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  qexists_tac `(h0,h1)::pre` >> simp[]
QED

Theorem linear_fn_checks_selected_interval[local]:
  ALOOKUP packages lbl = SOME (ce,pa,mc,pay,nr,key,tr,view,stmts,rt) /\
  MEM lbl (MAP SND sels) /\
  compile_linear_fn_checks mid sels packages a = ((),b) ==>
  ?sc sk cenv sa sb.
    linear_runtime_selected_open sels packages mid a
      (lbl,ce,pa,mc,pay,nr,key,tr,view,stmts,rt) sc /\
    compile_entry_checks mc pay sc = ((),sk) /\
    compile_register_positional_args ce pa 4 sk = (cenv,sa) /\
    compile_guarded_body cenv nr key tr view stmts rt sa = ((),sb) /\
    sc.cs_current_bb = lbl /\ sc.cs_current_insts = [] /\
    a.cs_next_var <= sc.cs_next_var /\ sc.cs_next_var <= b.cs_next_var /\
    cs_extends a sc /\ cs_extends sc sk /\
    cs_extends sk sa /\ cs_extends sa sb /\ cs_extends sb b
Proof
  strip_tac >> drule first_selector_split >> strip_tac >>
  qpat_x_assum `compile_linear_fn_checks mid sels packages a = _` mp_tac >>
  simp[compile_linear_fn_checks_append, comp_ignore_bind_def, comp_bind_def,
       ELIM_UNCURRY] >>
  Cases_on `compile_linear_fn_checks mid pre packages a` >>
  rename1 `compile_linear_fn_checks mid pre packages a = (_,cut)` >>
  simp[Once compile_linear_fn_checks_def] >>
  simp[compile_selector_case_def, compile_external_fn_body_def,
       compile_external_function_body_def, comp_ignore_bind_def, comp_bind_def,
       comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> rw[oneTheory.one] >>
  rename1 `emit_op EQ _ cut = (matched,cmp)` >>
  rename1 `fresh_label "next" cmp = (next,named)` >>
  rename1 `emit_inst JNZ _ [] named = ((),branch)` >>
  rename1 `new_block lbl branch = (_,sc)` >>
  rename1 `compile_entry_checks mc pay sc = ((),sk)` >>
  rename1 `compile_register_positional_args ce pa 4 sk = (cenv,sa)` >>
  rename1 `compile_guarded_body cenv nr key tr view stmts rt sa = ((),sb)` >>
  rename1 `new_block next sb = (_,fin)` >>
  `ci_mono a cut /\ ci_mono fin b` by metis_tac[linear_fn_checks_ci_mono, SND] >>
  `ci_mono cut cmp /\ ci_mono cmp named /\ ci_mono named branch /\ ci_mono branch sc` by
    metis_tac[ci_mono_emit_op, ci_mono_fresh_label, ci_mono_emit_inst, ci_mono_new_block, SND] >>
  `ci_mono a sc` by metis_tac[ci_mono_trans] >>
  `cs_extends sb b` by metis_tac[cs_extends_new_block, ci_mono_def, cs_extends_trans, SND] >>
  `sc.cs_current_bb = lbl /\ sc.cs_current_insts = []` by metis_tac[new_block_props] >>
  `ci_mono sc sk /\ ci_mono sk sa /\ ci_mono sa sb` by
    metis_tac[compile_entry_checks_ci_mono, compile_register_positional_args_ci_mono,
              compile_guarded_body_ci_mono, SND] >>
  `ci_mono sc sb /\ ci_mono sb fin` by
    metis_tac[ci_mono_trans, ci_mono_new_block, SND] >>
  `ci_mono sc b` by metis_tac[ci_mono_trans] >>
  `new_block lbl branch = (branch.cs_current_bb,sc)` by
    gvs[new_block_def, LET_THM] >>
  qexistsl_tac [`sc`,`sk`,`cenv`,`sa`,`sb`] >>
  fs[ci_mono_def, linear_runtime_selected_open_def] >>
  qexistsl_tac [`pre`,`sel`,`post`,`cut`,`matched`,`cmp`,`next`,`named`,`branch`] >>
  gvs[]
QED

Theorem linear_runtime_selected_open_next_var:
  linear_runtime_selected_open sels packages mid a pkg sc /\
  compile_linear_fn_checks mid sels packages a = ((),b) ==>
  sc.cs_next_var <= b.cs_next_var
Proof
  PairCases_on `pkg` >> strip_tac >>
  qpat_assum `linear_runtime_selected_open _ _ _ _ _ _`
    (strip_assume_tac o SRULE [linear_runtime_selected_open_def]) >>
  `MEM pkg0 (MAP SND sels)` by simp[MEM_APPEND] >>
  drule_all linear_fn_checks_selected_interval >> strip_tac >>
  `sc = sc'` by metis_tac[linear_runtime_selected_open_unique] >>
  simp[]
QED

Theorem runtime_selected_entry_code[local]:
  compile_generate_runtime sels exts [] fb Linear bc mb db ei
    (initial_compile_state "__entry") = ((),se) /\
  ALOOKUP exts lbl = SOME (ce,pa,mc,pay,nr,key,tr,view,stmts,rt) /\
  MEM lbl (MAP (FST o SND) sels) /\
  (!bb. MEM bb (all_blocks se) ==>
    lookup_block bb.bb_label efn.fn_blocks = SOME bb) ==>
  ?fl sf mid sd sc sk cenv sa sb.
    linear_runtime_dispatch_prefix fl sf mid sd /\
    linear_runtime_selected_open (MAP (\(sel,lbl,z). (sel,lbl)) sels)
      exts mid sd (lbl,ce,pa,mc,pay,nr,key,tr,view,stmts,rt) sc /\
    compile_entry_checks mc pay sc = ((),sk) /\
    sc.cs_current_bb = lbl /\ sc.cs_current_insts = [] /\
    sf.cs_current_bb = "__entry" /\ sf.cs_current_insts = [] /\ sf.cs_next_var = 0 /\
    fn_has_code sf sd efn /\ fn_has_code sd sc efn /\
    fn_has_code sc sk efn /\ cs_extends sd sc /\
    sd.cs_next_var <= sc.cs_next_var /\
    compile_register_positional_args ce pa 4 sk = (cenv,sa) /\
    compile_guarded_body cenv nr key tr view stmts rt sa = ((),sb) /\
    fn_has_code sa sb efn /\ fn_has_code sk sa efn /\
    cs_extends sc sk /\ cs_extends sk sa
Proof
  strip_tac >> drule compile_runtime_entry_intervals >> strip_tac >>
  gvs[compile_internal_fn_bodies_def, comp_return_def] >>
  `MAP SND (MAP (\(sel,lbl,z). (sel,lbl)) sels) = MAP (FST o SND) sels` by
    (simp[MAP_MAP_o] >> AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM, FORALL_PROD]) >>
  `MEM lbl (MAP SND (MAP (\(sel,lbl,z). (sel,lbl)) sels))` by asm_rewrite_tac[] >>
  drule_all linear_fn_checks_selected_interval >> strip_tac >>
  `cs_extends sx se` by
    metis_tac[emit_inst_labels, cs_extends_new_block, cs_extends_trans, SND] >>
  `cs_extends sb se /\ cs_extends sa se /\ cs_extends sk se /\
    cs_extends sc se /\ cs_extends sd se` by metis_tac[cs_extends_trans] >>
  `fn_has_code sf sd efn /\ fn_has_code sd sc efn /\ fn_has_code sc sk efn /\
    fn_has_code sk sa efn /\ fn_has_code sa sb efn` by
    metis_tac[fn_has_code_retained_interval] >>
  qexistsl_tac [`fl`, `sf`, `mid`, `sd`, `sc`, `sk`, `cenv`, `sa`, `sb`] >>
  fs[linear_runtime_dispatch_prefix_def, fresh_label_def, initial_compile_state_def]
QED

Theorem run_lowering_selected_entry_code:
  run_lowering sels exts ints fb rp bc mb db ei "__entry" = SOME u /\
  EVERY (\(lbl,ce,pa,mc,pay,nr,key,tr,view,stmts,rt). jump_label_ok lbl) exts /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  lookup_function "__entry" u.cu_context.ctx_functions = SOME efn /\
  ALOOKUP exts lbl = SOME (ce,pa,mc,pay,nr,key,tr,view,stmts,rt) /\
  MEM lbl (MAP (FST o SND) sels) ==>
  ?fl sf mid sd sc sk cenv sa sb.
    linear_runtime_dispatch_prefix fl sf mid sd /\
    linear_runtime_selected_open (MAP (\(sel,lbl,z). (sel,lbl)) sels)
      exts mid sd (lbl,ce,pa,mc,pay,nr,key,tr,view,stmts,rt) sc /\
    compile_entry_checks mc pay sc = ((),sk) /\
    sc.cs_current_bb = lbl /\ sc.cs_current_insts = [] /\
    sf.cs_current_bb = "__entry" /\ sf.cs_current_insts = [] /\ sf.cs_next_var = 0 /\
    fn_has_code sf sd efn /\ fn_has_code sd sc efn /\
    fn_has_code sc sk efn /\ cs_extends sd sc /\
    sd.cs_next_var <= sc.cs_next_var /\
    compile_register_positional_args ce pa 4 sk = (cenv,sa) /\
    compile_guarded_body cenv nr key tr view stmts rt sa = ((),sb) /\
    fn_has_code sa sb efn /\ fn_has_code sk sa efn /\
    cs_extends sc sk /\ cs_extends sk sa /\ fn_inst_ids_distinct efn
Proof
  strip_tac >>
  `fn_inst_ids_distinct efn` by
    (drule run_lowering_static_integrity >> strip_tac >>
     drule lookup_function_MEM >> strip_tac >>
     drule_all ctx_inst_ids_distinct_fn >>
     simp[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_flat,
          MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF]) >>
  drule_all run_lowering_retained_entry >> strip_tac >>
  drule_all runtime_selected_entry_code >> strip_tac >>
  qexistsl_tac [`fl`, `sf`, `mid`, `sd`, `sc`, `sk`, `cenv`, `sa`, `sb`] >> simp[]
QED

Theorem runtime_initial_extends[local]:
  compile_generate_runtime sels exts ints fb Linear bc mb db ei
    (initial_compile_state "__entry") = ((),sz) ==>
  cs_extends (initial_compile_state "__entry") sz
Proof
  strip_tac >> drule compile_runtime_entry_intervals >> strip_tac >>
  metis_tac[cs_extends_trans]
QED

Theorem extracted_runtime_entry_label[local]:
  cs_extends (initial_compile_state "__entry") final /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  extract_context_with_internals "__entry" ints final = SOME (ctx,data) /\
  lookup_function "__entry" ctx.ctx_functions = SOME efn ==>
  fn_entry_label efn = SOME "__entry"
Proof
  strip_tac >>
  `?bb rest. all_blocks final = bb::rest /\ bb.bb_label = "__entry"` by
    (`MAP (\bb. bb.bb_label) (all_blocks (initial_compile_state "__entry")) =
        ["__entry"]` by simp[initial_compile_state_def, all_blocks_def] >>
     drule block_labels_cs_extends >> asm_rewrite_tac[] >> strip_tac >>
     Cases_on `all_blocks final` >> gvs[]) >>
  Cases_on `package_internal_blocks (internal_fn_descriptors ints) (all_blocks final)`
  >- gvs[extract_context_with_internals_def, GSYM all_blocks_def] >>
  rename1 `package_internal_blocks _ _ = SOME p` >> PairCases_on `p` >>
  `!d. MEM d (internal_fn_descriptors ints) ==>
    ~MEM (FST d) (MAP (\b. b.bb_label) [bb])` by
    (gvs[EVERY_MEM] >> rpt strip_tac >>
     `internal_label_ok (FST d)` by metis_tac[] >>
     gvs[internal_label_ok_def]) >>
  `?tail. p0 = [bb] ++ tail` by
    (irule package_internal_blocks_prefix >>
     qexistsl_tac [`internal_fn_descriptors ints`, `p1`, `rest`] >> gvs[]) >>
  drule_all extracted_entry_blocks >>
  strip_tac >> gvs[fn_entry_label_def, entry_block_def, NULL_EQ, order_abi_encode_blocks_entry]
QED

Theorem run_lowering_entry_label:
  run_lowering sels exts ints fb rp bc mb db ei "__entry" = SOME u /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ints) /\
  lookup_function "__entry" u.cu_context.ctx_functions = SOME efn ==>
  fn_entry_label efn = SOME "__entry"
Proof
  strip_tac >>
  qpat_x_assum `run_lowering _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[run_lowering_def] >> strip_tac >> pairarg_tac >>
  gvs[AllCaseEqs(), lowering_policy_ok_def] >>
  drule runtime_initial_extends >> strip_tac >>
  drule_all_then ACCEPT_TAC extracted_runtime_entry_label
QED

Theorem lowered_internal_package_labels[local]:
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors
    (MAP (set_internal_package_target target o
       package_internal_fn tops T (K global_nonreentrant_slot) F 0) fs))
Proof
  simp_tac pure_ss [GSYM MAP_MAP_o,
    internal_fn_descriptors_set_internal_package_target,
    internal_fn_descriptors_MAP_package_internal_fn, EVERY_MAP] >>
  simp_tac pure_ss [EVERY_MEM] >>
  qx_gen_tac `source` >> PairCases_on `source` >>
  simp_tac std_ss [source_internal_fn_descriptor_def, LET_THM, FST,
       internal_label_ok_def, internal_fn_label_prefix]
QED

Theorem lower_vyper_runtime_unit_entry_label:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  lookup_function "__entry" unit.cu_context.ctx_functions = SOME efn ==>
  fn_entry_label efn = SOME "__entry"
Proof
  strip_tac >>
  qpat_x_assum `lower_vyper_runtime_unit _ _ = _` mp_tac >>
  simp_tac std_ss [lower_vyper_runtime_unit_def, LET_THM] >>
  pairarg_tac >> asm_simp_tac std_ss [LET_THM] >>
  rename1 `classify_functions tops = (exts,ints,fb,ctor)` >>
  qabbrev_tac `ips = MAP
    (set_internal_package_target rpolicy.rpol_target o
     package_internal_fn tops T (K global_nonreentrant_slot) F 0)
    (order_internals (runtime_internal_order tops ints) ints)` >>
  `EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors ips)` by
    simp[Abbr `ips`, lowered_internal_package_labels] >>
  Cases_on `EXISTS external_has_defaults exts` >> simp[AllCaseEqs()] >> strip_tac
  >- (qpat_x_assum `run_grouped_lowering _ _ _ _ _ = _` mp_tac >>
      simp[run_grouped_lowering_def] >> strip_tac >> pairarg_tac >>
      gvs[AllCaseEqs()] >>
      `EVERY group_entry_labels_ok
        (MAP (package_external_group tops rpolicy.rpol_target T
          (K global_nonreentrant_slot)) exts)` by
        simp[EVERY_MAP, EVERY_MEM, package_external_group_labels] >>
      drule_all compile_grouped_runtime_extends >> strip_tac >>
      drule_all_then ACCEPT_TAC extracted_runtime_entry_label) >>
  drule_all_then ACCEPT_TAC run_lowering_entry_label
QED

(* These are the packages passed to the ordinary dispatcher. Their delimiters
   suffice to retain the installed code even when a body emits DALLOCA. *)
Theorem linear_selectors_have_packages:
  MAP FST packages = MAP (\(mut,nr,rr,name,args,dflts,ret,body). "fn_" ++ name) exts ==>
  EVERY (\p. IS_SOME (ALOOKUP packages (SND p)))
    (MAP (\(sel,lbl,z). (sel,lbl)) (build_selectors tenv exts))
Proof
  strip_tac >> simp[EVERY_MEM, MEM_MAP, PULL_EXISTS, pairTheory.FORALL_PROD] >>
  rpt strip_tac >> rename1 `MEM (sel,lbl,tag) (build_selectors tenv exts)` >>
  drule entryDispatchPropsTheory.build_selectors_mem_inv >>
  disch_then (qx_choosel_then [`mut`,`nr`,`rr`,`name`,`args`,`dflts`,`ret`,`stmts`]
    strip_assume_tac) >>
  `lbl = "fn_" ++ name` by fs[compute_selector_def, LET_THM] >>
  `MEM lbl (MAP FST packages)` by
    (qpat_assum `MAP FST packages = _` SUBST1_TAC >>
     simp[MEM_MAP] >> qexists_tac `(mut,nr,rr,name,args,dflts,ret,stmts)` >> simp[]) >>
  Cases_on `ALOOKUP packages lbl` >> fs[alistTheory.ALOOKUP_NONE]
QED

Theorem lower_vyper_runtime_legacy_packages:
  classify_functions tops = (exts,ints,fb,ctor) /\
  ~EXISTS external_has_defaults exts /\
  lower_vyper_runtime_unit tops rp = SOME unit ==>
  run_lowering
    (build_selectors (type_env tops) exts)
    (MAP (set_external_package_target rp.rpol_target o
      package_external_fn tops T (K global_nonreentrant_slot)) exts)
    (MAP (set_internal_package_target rp.rpol_target o
      package_internal_fn tops T (K global_nonreentrant_slot) F 0)
      (order_internals (runtime_internal_order tops ints) ints))
    (set_fallback_package_target rp.rpol_target
      (package_fallback_fn tops T (K global_nonreentrant_slot) fb))
    rp 0 0 []
    (build_dense_entry_info (build_selectors (type_env tops) exts)
      (MAP (set_external_package_target rp.rpol_target o
        package_external_fn tops T (K global_nonreentrant_slot)) exts))
    "__entry" = SOME unit /\
  EVERY (\(lbl,ce,pa,mc,pay,nr,key,tr,view,stmts,rt). jump_label_ok lbl)
    (MAP (set_external_package_target rp.rpol_target o
      package_external_fn tops T (K global_nonreentrant_slot)) exts) /\
  EVERY (\d. internal_label_ok (FST d))
    (internal_fn_descriptors
      (MAP (set_internal_package_target rp.rpol_target o
        package_internal_fn tops T (K global_nonreentrant_slot) F 0)
        (order_internals (runtime_internal_order tops ints) ints)))
Proof
  strip_tac >> rpt conj_tac
  >- (qpat_x_assum `lower_vyper_runtime_unit _ _ = _` mp_tac >>
      simp[lower_vyper_runtime_unit_def, AllCaseEqs()])
  >- (rw[EVERY_MAP, EVERY_MEM] >> PairCases_on `x` >>
      simp[package_external_fn_def, set_external_package_target_def,
           jump_label_ok_def]) >>
  simp[lowered_internal_package_labels]
QED

Theorem source_linear_selectors_have_packages:
  EVERY (\p. IS_SOME (ALOOKUP
    (MAP (set_external_package_target rp.rpol_target o
      package_external_fn tops T (K global_nonreentrant_slot))
      (FST (classify_functions tops))) (SND p)))
    (MAP (\(sel,lbl,z). (sel,lbl))
      (build_selectors (type_env tops) (FST (classify_functions tops))))
Proof
  irule linear_selectors_have_packages >>
  simp[MAP_MAP_o, combinTheory.o_DEF] >>
  AP_THM_TAC >> AP_TERM_TAC >>
  simp[FUN_EQ_THM, pairTheory.FORALL_PROD,
       package_external_fn_def, set_external_package_target_def]
QED

Theorem source_runtime_linear_dispatch_code:
  lower_vyper_runtime_unit tops rp = SOME unit /\
  ~EXISTS external_has_defaults (FST (classify_functions tops)) /\
  lookup_function "__entry" unit.cu_context.ctx_functions = SOME efn /\
  linear_runtime_dispatch_prefix fl sf mid sd ==>
  ?sc.
    linear_runtime_fallback_open
      (MAP (\(sel,lbl,z). (sel,lbl))
        (build_selectors (type_env tops) (FST (classify_functions tops))))
      (MAP (set_external_package_target rp.rpol_target o
        package_external_fn tops T (K global_nonreentrant_slot))
        (FST (classify_functions tops)))
      fl mid sd sc /\
    fn_has_code sf sc efn
Proof
  strip_tac >>
  Cases_on `classify_functions tops` >> PairCases_on `r` >>
  fs[FST] >>
  `~EXISTS external_has_defaults q` by simp[] >>
  drule_all lower_vyper_runtime_legacy_packages >> strip_tac >>
  drule_all run_lowering_linear_dispatch_code >>
  disch_then (qx_choosel_then [`f'`,`s'`,`m'`,`d'`,`sc`] strip_assume_tac) >>
  `fl = f' /\ sf = s' /\ mid = m' /\ sd = d'` by
    (fs[linear_runtime_dispatch_prefix_def] >>
     qpat_x_assum `(_,_) = fresh_label _ _` (assume_tac o SYM) >> gvs[]) >>
  qexists_tac `sc` >> simp[]
QED
