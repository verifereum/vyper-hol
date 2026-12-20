Theory loweringUnitInstructionCutScratch
Ancestors
  bodyFullShadowInternalCode bodyInternalFunctionIntervalProps
  internalBlockPackagingProps actualDecoderPackaging externalEntryShape
  loweringPackageInsts compilerInstructionSuffix exprLoweringProps
  compileVyper compileUnit vyperCompiler moduleLowering compileEnv
  loweringShapeDefs fragExec venomExecProps venomInst venomWf sorting list rich_list

Triviality packaged_segment_instruction_cut:
  new_block label before = (old,entry) /\ cs_extends entry after /\
  all_blocks after = all_blocks before ++ seg /\
  func.fn_blocks = order_abi_encode_blocks seg /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) func.fn_blocks) ==>
  fn_has_code entry after func /\
  (!inst. MEM inst (fn_insts func) <=> MEM inst (added_insts entry after))
Proof
  strip_tac >>
  `state_insts entry = state_insts before` by
    gvs[new_block_def, state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND] >>
  `state_insts after = state_insts before ++ FLAT (MAP (\bb. bb.bb_instructions) seg)` by
    simp[state_insts_def, MAP_APPEND, FLAT_APPEND] >>
  `added_insts entry after = FLAT (MAP (\bb. bb.bb_instructions) seg)` by
    simp[added_insts_def, DROP_LENGTH_APPEND] >>
  conj_tac
  >- (irule fn_has_code_ordered_blocks >> conj_tac >- simp[] >>
      qexists_tac `seg` >> simp[] >>
      `PERM (MAP (\bb. bb.bb_label) func.fn_blocks)
            (MAP (\bb. bb.bb_label) seg)` by
        (irule PERM_MAP >> simp[order_abi_encode_blocks_perm]) >>
      irule fn_has_code_new_block_segment >> gvs[] >>
      metis_tac[ALL_DISTINCT_PERM]) >>
  simp[fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM,
       MEM_FLAT, MEM_MAP, order_abi_encode_blocks_mem] >>
  metis_tac[]
QED

Triviality compile_internal_segments_through_final:
  !packages start final.
    compile_internal_fn_bodies packages start = ((),final) ==>
    ?segments.
      all_blocks final = all_blocks start ++ FLAT segments /\
      LIST_REL
        (\(label,ce,params,has_buf,nr,key,trans,view,ctor,ilen,ss,ret) segment.
          segment <> [] /\ (HD segment).bb_label = label /\
          EVERY (\bb. isPREFIX "@" bb.bb_label) (TL segment) /\
          ?prefix tail before old entry after.
            packages = prefix ++ (label,ce,params,has_buf,nr,key,trans,view,ctor,ilen,ss,ret)::tail /\
            compile_internal_fn_bodies prefix start = ((),before) /\
            new_block label before = (old,entry) /\
            compile_internal_function ce params has_buf nr key trans view ctor ilen
              ss ret entry = ((),after) /\
            cs_extends entry after /\ cs_extends after final /\
            all_blocks after = all_blocks before ++ segment)
        packages segments
Proof
  Induct >- simp[compile_internal_fn_bodies_def, comp_return_def] >>
  qx_gen_tac `h` >> PairCases_on `h` >> rpt gen_tac >>
  Cases_on `new_block h0 start` >> rename1 `new_block h0 start = (old,entry)` >>
  Cases_on `compile_internal_function h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 entry` >>
  rename1 `compile_internal_function _ _ _ _ _ _ _ _ _ _ _ entry = (u,after)` >>
  Cases_on `u` >>
  simp[Once compile_internal_fn_bodies_def, comp_ignore_bind_def, comp_bind_def] >>
  strip_tac >> first_x_assum drule >> strip_tac >>
  `cs_extends after final` by
    (mp_tac (Q.SPECL [`packages`, `K T`] compile_internal_fn_bodies_labels) >>
     simp[EVERY_MEM] >> disch_then (qspec_then `after` mp_tac) >> simp[]) >>
  qspecl_then [`h1`, `h2`, `h3`, `h4`, `h5`, `h6`, `h7`, `h8`,
               `h9`, `h10`, `h11`, `entry`] mp_tac compile_internal_function_labels >>
  simp[] >> strip_tac >>
  drule cs_extends_block_stream_labels >> strip_tac >>
  `REVERSE entry.cs_blocks = all_blocks start /\ entry.cs_current_bb = h0` by
    gvs[new_block_def, all_blocks_def, LET_THM] >>
  qexists_tac `(bb::tail)::segments` >>
  gvs[APPEND_ASSOC] >> conj_tac
  >- (qpat_x_assum `EVERY (isPREFIX "@") _` mp_tac >>
      qpat_x_assum `MAP _ tail = _` (assume_tac o SYM) >>
      simp[EVERY_MAP]) >>
  conj_tac
  >- (qexistsl_tac [`[]`,`packages`,`start`,`old`,`entry`,`after`] >>
      simp[compile_internal_fn_bodies_def, comp_return_def]) >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  qx_gen_tac `pkg` >> PairCases_on `pkg` >> simp[] >>
  rpt strip_tac >>
  rename1 `packages = prefix ++ [(_,_,_,_,_,_,_,_,_,_,_,_)] ++ package_tail` >>
  qexistsl_tac [`(bb.bb_label,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11)::prefix`,
    `package_tail`,`before`,`old'`,`entry'`,`after'`] >>
  simp[Once compile_internal_fn_bodies_def, comp_bind_def, comp_ignore_bind_def]
QED

Theorem extract_internal_instruction_cut_with_package_prefix:
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  ALL_DISTINCT (MAP FST (internal_fn_descriptors packages)) /\
  EVERY (\d. ~isPREFIX "@" (FST d) /\
    ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks start)))
    (internal_fn_descriptors packages) /\
  MEM func ctx.ctx_functions /\ func.fn_name <> entry_name /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) func.fn_blocks) ==>
  ?ce params has_buf nr key trans view ctor ilen ss ret entry after bb prefix tail before old.
    packages = prefix ++ (func.fn_name,ce,params,has_buf,nr,key,trans,view,ctor,ilen,ss,ret)::tail /\
    compile_internal_fn_bodies prefix start = ((),before) /\
    new_block func.fn_name before = (old,entry) /\
    MEM (func.fn_name,ce,params,has_buf,nr,key,trans,view,ctor,ilen,ss,ret) packages /\
    compile_internal_function ce params has_buf nr key trans view ctor ilen
      ss ret entry = ((),after) /\
    fn_has_code entry after func /\ entry.cs_current_insts = [] /\
    cs_extends after final /\
    entry_block func = SOME bb /\ bb.bb_label = entry.cs_current_bb /\
    (!inst. MEM inst (fn_insts func) <=> MEM inst (added_insts entry after))
Proof
  strip_tac >>
  drule compile_internal_segments_through_final >> strip_tac >>
  `LENGTH (internal_fn_descriptors packages) = LENGTH packages` by
    simp[internal_fn_descriptors_map] >>
  `LENGTH packages = LENGTH segments` by metis_tac[LIST_REL_LENGTH] >>
  `LIST_REL
    (\d seg. seg <> [] /\ (HD seg).bb_label = FST d /\
       EVERY (\bb. isPREFIX "@" bb.bb_label) (TL seg))
    (internal_fn_descriptors packages) segments` by
    (simp[internal_fn_descriptors_map, LIST_REL_MAP1] >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     simp[combinTheory.o_DEF, pairTheory.FORALL_PROD]) >>
  drule_all (Q.SPECL [`internal_fn_descriptors packages`,`segments`,
    `all_blocks start`,`isPREFIX "@"`] package_internal_blocks_separated_segments) >>
  strip_tac >>
  qpat_x_assum `extract_context_with_internals _ _ _ = _` mp_tac >>
  simp[extract_context_with_internals_def, GSYM all_blocks_def] >>
  strip_tac >> gvs[mk_venom_context_def, mk_raw_function_def, MEM_MAP] >>
  qpat_x_assum `MEM _ (MAP2 _ _ _)` mp_tac >>
  simp[MEM_EL] >> strip_tac >>
  rename1 `idx < LENGTH _` >>
  `idx < LENGTH packages` by fs[LENGTH_MAP2] >>
  `?label ce params has_buf nr key trans view ctor ilen ss ret.
    EL idx packages = (label,ce,params,has_buf,nr,key,trans,view,ctor,ilen,ss,ret)` by
    metis_tac[pairTheory.PAIR] >>
  `EL idx (internal_fn_descriptors packages) = (label,has_buf,ce.ce_returns_count)` by
    simp[internal_fn_descriptors_map, EL_MAP] >>
  qpat_x_assum `LIST_REL _ packages segments` mp_tac >>
  simp[LIST_REL_EL_EQN] >>
  disch_then (qspec_then `idx` mp_tac) >> simp[] >> strip_tac >>
  gvs[EL_MAP2, mk_internal_function_metadata] >>
  mp_tac (Q.INST [`func` |-> `
    mk_internal_function (HD (EL idx segments)).bb_label (EL idx segments)
      has_buf ce.ce_returns_count with fn_blocks := order_abi_encode_blocks (EL idx segments)`,
    `label` |-> `(HD (EL idx segments)).bb_label`, `seg` |-> `EL idx segments`]
      packaged_segment_instruction_cut) >>
  simp[MEM_EL] >> strip_tac >>
  `entry.cs_current_insts = [] /\ entry.cs_current_bb = (HD (EL idx segments)).bb_label` by
    gvs[new_block_def, LET_THM] >>
  qexistsl_tac [`ce`,`params`,`has_buf`,`nr`,`key`,`trans`,`view`,`ctor`,`ilen`,
                `ss`,`ret`,`entry`,`after`,`HD (EL idx segments)`,`prefix`,`tail`,`before`,`old`] >>
  simp[mk_internal_function_metadata, MEM_EL, entry_block_def, NULL_EQ,
       order_abi_encode_blocks_entry] >>
  qexists_tac `idx` >> simp[]
QED

Theorem extract_internal_instruction_cut_with_prefix:
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  ALL_DISTINCT (MAP FST (internal_fn_descriptors packages)) /\
  EVERY (\d. ~isPREFIX "@" (FST d) /\
    ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks start)))
    (internal_fn_descriptors packages) /\
  MEM func ctx.ctx_functions /\ func.fn_name <> entry_name /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) func.fn_blocks) ==>
  ?ce params has_buf nr key trans view ctor ilen ss ret entry after bb prefix before old.
    compile_internal_fn_bodies prefix start = ((),before) /\
    new_block func.fn_name before = (old,entry) /\
    MEM (func.fn_name,ce,params,has_buf,nr,key,trans,view,ctor,ilen,ss,ret) packages /\
    compile_internal_function ce params has_buf nr key trans view ctor ilen
      ss ret entry = ((),after) /\
    fn_has_code entry after func /\ entry.cs_current_insts = [] /\
    cs_extends after final /\
    entry_block func = SOME bb /\ bb.bb_label = entry.cs_current_bb /\
    (!inst. MEM inst (fn_insts func) <=> MEM inst (added_insts entry after))
Proof
  strip_tac >> drule_all extract_internal_instruction_cut_with_package_prefix >> metis_tac[]
QED

Theorem extract_internal_instruction_cut:
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  ALL_DISTINCT (MAP FST (internal_fn_descriptors packages)) /\
  EVERY (\d. ~isPREFIX "@" (FST d) /\
    ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks start)))
    (internal_fn_descriptors packages) /\
  MEM func ctx.ctx_functions /\ func.fn_name <> entry_name /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) func.fn_blocks) ==>
  ?ce params has_buf nr key trans view ctor ilen ss ret entry after bb.
    MEM (func.fn_name,ce,params,has_buf,nr,key,trans,view,ctor,ilen,ss,ret) packages /\
    compile_internal_function ce params has_buf nr key trans view ctor ilen
      ss ret entry = ((),after) /\
    fn_has_code entry after func /\ entry.cs_current_insts = [] /\
    cs_extends after final /\
    entry_block func = SOME bb /\ bb.bb_label = entry.cs_current_bb /\
    (!inst. MEM inst (fn_insts func) <=> MEM inst (added_insts entry after))
Proof
  strip_tac >> drule_all extract_internal_instruction_cut_with_prefix >> metis_tac[]
QED

Theorem extract_entry_instruction_cut:
  compile_internal_fn_bodies packages start = ((),final) /\
  extract_context_with_internals entry_name packages final = SOME (ctx,data) /\
  (packages <> [] ==> ~MEM (FST (HD packages))
    (MAP (\bb. bb.bb_label) (all_blocks start))) /\
  state_insts origin = [] /\
  EVERY (\func. ALL_DISTINCT (fn_labels func)) ctx.ctx_functions ==>
  ctx.ctx_functions <> [] /\
  (HD ctx.ctx_functions).fn_name = entry_name /\
  fn_has_code origin start (HD ctx.ctx_functions) /\
  (!inst. MEM inst (fn_insts (HD ctx.ctx_functions)) <=>
    MEM inst (added_insts origin start))
Proof
  strip_tac >>
  qpat_x_assum `extract_context_with_internals _ _ _ = _` mp_tac >>
  simp[extract_context_with_internals_def, GSYM all_blocks_def, AllCaseEqs()] >>
  strip_tac >> gvs[mk_venom_context_def, mk_raw_function_def] >>
  drule_all compile_internal_fn_bodies_entry_prefix >> disch_then SUBST_ALL_TAC >>
  fs[fn_labels_def, mk_raw_function_def] >>
  conj_tac
  >- (irule fn_has_code_ordered_blocks >>
      conj_tac >- simp[] >>
      `PERM (MAP (\bb. bb.bb_label) (order_abi_encode_blocks (all_blocks start)))
            (MAP (\bb. bb.bb_label) (all_blocks start))` by
        (irule PERM_MAP >> simp[order_abi_encode_blocks_perm]) >>
      `ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks start))` by metis_tac[ALL_DISTINCT_PERM] >>
      qexists_tac `all_blocks start` >> simp[] >>
      simp[fn_has_code_def, all_blocks_def] >> conj_tac
      >- (rpt strip_tac >> irule venomExecPropsTheory.MEM_lookup_block >>
          fs[emitted_blocks_def, all_blocks_def] >> metis_tac[MEM_TAKE, MEM_REVERSE]) >>
      qexists_tac `<|bb_label := start.cs_current_bb;
                     bb_instructions := start.cs_current_insts|>` >>
      simp[] >> irule venomExecPropsTheory.MEM_lookup_block >> fs[all_blocks_def]) >>
  `added_insts origin start = state_insts start` by simp[added_insts_def] >>
  simp[state_insts_def, fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM,
       MEM_FLAT, MEM_MAP, order_abi_encode_blocks_mem] >>
  metis_tac[]
QED

Theorem compile_grouped_runtime_cut:
  compile_generate_grouped_runtime groups packages fallback origin = ((),final_state) ==>
  ?entry.
    compile_generate_grouped_runtime groups [] fallback origin = ((),entry) /\
    compile_internal_fn_bodies packages entry = ((),final_state)
Proof
  `(\_ : unit. comp_return ()) = comp_return` by simp[FUN_EQ_THM] >>
  `compile_generate_grouped_runtime groups packages fallback =
    comp_ignore_bind (compile_generate_grouped_runtime groups [] fallback)
      (compile_internal_fn_bodies packages)` by
    simp[compile_generate_grouped_runtime_def, compile_internal_fn_bodies_def,
         comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return,
         exprSimAccountsTheory.comp_bind_comp_return] >>
  pop_assum SUBST1_TAC >> simp[comp_ignore_bind_def, comp_bind_def] >>
  pairarg_tac >> simp[] >> Cases_on `x` >> simp[]
QED

Theorem compile_deploy_cut:
  (has_constructor \/ packages = []) /\
  compile_generate_deploy has_constructor runtime_size ilen ctor_args data_size
    packages ce stmts pay nr key trans origin = ((),final_state) ==>
  ?entry.
    compile_generate_deploy has_constructor runtime_size ilen ctor_args data_size
      [] ce stmts pay nr key trans origin = ((),entry) /\
    compile_internal_fn_bodies packages entry = ((),final_state)
Proof
  Cases_on `has_constructor`
  >- (simp[] >>
      `compile_generate_deploy T runtime_size ilen ctor_args data_size
        packages ce stmts pay nr key trans =
        comp_ignore_bind (compile_generate_deploy T runtime_size ilen ctor_args data_size
          [] ce stmts pay nr key trans) (compile_internal_fn_bodies packages)` by
        simp[compile_generate_deploy_def, compile_internal_fn_bodies_def,
             comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
      pop_assum SUBST1_TAC >> simp[comp_ignore_bind_def, comp_bind_def] >>
      pairarg_tac >> simp[] >> Cases_on `x` >> simp[]) >>
  simp[compile_internal_fn_bodies_def, comp_return_def] >> strip_tac >> gvs[]
QED

Theorem run_linear_lowering_index_cut:
  run_lowering selectors exts packages fallback rpolicy bc mb dense info "__entry" = SOME unit /\
  EVERY (\(sel,lbl,tag). isPREFIX "fn_" lbl) selectors ==>
  ?start final data.
    compile_generate_runtime selectors exts [] fallback Linear bc mb dense info
      (initial_compile_state "__entry") = ((),start) /\
    compile_internal_fn_bodies packages start = ((),final) /\
    extract_context_with_internals "__entry" packages final = SOME (unit.cu_context,data) /\
    EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start)
Proof
  disch_then (CONJUNCTS_THEN2 mp_tac ASSUME_TAC) >>
  simp[run_lowering_def] >> strip_tac >>
  `rpolicy.rpol_frontend_dispatch = Linear` by fs[lowering_policy_ok_def] >>
  Cases_on `compile_generate_runtime selectors exts packages fallback
    Linear bc mb dense info (initial_compile_state "__entry")` >>
  rename1 `_ = (u,final)` >> Cases_on `u` >> gvs[AllCaseEqs()] >>
  drule runtime_external_internal_phase_split >> strip_tac >>
  rename1 `compile_internal_fn_bodies packages start = (r,final)` >> Cases_on `r` >>
  mp_tac (Q.INST [`packages` |-> `exts`, `st` |-> `start`,
    `bc` |-> `bc`, `mb` |-> `mb`, `db` |-> `dense`, `entry` |-> `info`]
    compile_linear_runtime_entry_labels) >> simp[] >> strip_tac >>
  qexistsl_tac [`start`,`final`,`data`] >> gvs[]
QED
