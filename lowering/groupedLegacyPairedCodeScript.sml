(* The selected legacy package has matching installed real and shadow bodies. *)
Theory groupedLegacyPairedCode
Ancestors
  groupedRuntimeBodyCode gasShadowRuntimeBodies gasShadowRuntimeOps
  gasShadowModuleDefs gasShadowState gasShadow exprLoweringProps
  entryRejectAllocationIds selectedEntryPrefixCode entryPtrSeamRegister
  moduleLowering compileEnv emitHelper list pair
  gasShadowRuntimeRegisterEnv gasShadowCompileStmtBase emitHelperProps
  fragExec groupedEntryCounters groupedInternalLabels gasShadowRuntimeDispatch gasShadowCompileContext

val shadow_job = ``\job. case job of
  ExternalLegacyJob package => ExternalLegacyJob (gas_shadow_external_package package)
| ExternalCommonJob common kwvars => ExternalCommonJob
    (common with <| ec_env := gas_shadow_env T common.ec_env;
                    ec_body := MAP gas_shadow_stmt common.ec_body |>)
    (MAP (\(n,p,ty,e). (n,p,ty,gas_shadow_expr e)) kwvars)``;

Theorem grouped_legacy_paired_code:
  MEM (ExternalLegacyJob (lbl,ce,pa,m,pay,nr,key,ut,view,ss,rt)) jobs /\
  compile_external_jobs jobs sd = ((),sx) /\
  compile_external_jobs (MAP ^shadow_job jobs) shd = ((),shx) /\
  gas_shadow_state sd shd /\ cs_extends sx se /\ cs_extends shx she /\
  (!bb. MEM bb (all_blocks se) ==> lookup_block bb.bb_label fn.fn_blocks = SOME bb) /\
  (!bb. MEM bb (all_blocks she) ==> lookup_block bb.bb_label shfn.fn_blocks = SOME bb) ==>
  ?checks reg cf sa done sha shdone.
    checks.cs_current_bb = lbl /\ checks.cs_current_insts = [] /\ ci_mono sd checks /\
    compile_entry_checks m pay checks = ((),reg) /\ fn_has_code checks reg fn /\
    compile_register_positional_args ce pa 4 reg = (cf,sa) /\ fn_has_code reg sa fn /\
    ~block_is_terminated sa /\
    compile_guarded_body cf nr key ut view ss rt sa = ((),done) /\
    fn_has_code sa done fn /\ gas_shadow_state sa sha /\
    compile_guarded_body (gas_shadow_env T cf) nr key ut view (MAP gas_shadow_stmt ss)
      rt sha = ((),shdone) /\
    fn_has_code sha shdone shfn
Proof
  strip_tac >>
  qpat_x_assum `MEM (ExternalLegacyJob _) jobs`
    (qx_choosel_then [`pre`,`post`] SUBST_ALL_TAC o REWRITE_RULE [Once MEM_SPLIT]) >>
  drule_at (Pat `compile_external_jobs _ sd = _`) grouped_legacy_job_code >>
  disch_then (qspecl_then [`se`,`fn`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qx_choosel_then [`start`,`checks`,`reg`,`sa`,`done`,`cf`] strip_assume_tac) >>
  qpat_x_assum `compile_external_jobs (MAP _ _) shd = _`
    (assume_tac o SIMP_RULE (srw_ss()) [MAP_APPEND,gas_shadow_external_package_def]) >>
  drule_at (Pat `compile_external_jobs _ shd = _`) grouped_legacy_job_code >>
  disch_then (qspecl_then [`she`,`shfn`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qx_choosel_then [`shstart`,`shchecks`,`shreg`,`sha`,`shdone`,`shcf`]
    strip_assume_tac) >>
  suspend "synchronise"
QED

Resume grouped_legacy_paired_code[synchronise]:
  `gas_shadow_state start shstart` by
    (qspecl_then [`T`,`pre`]
       (drule_then (mp_tac o SPEC_ALL) o Q.SPECL [`sd`,`shd`] o
        REWRITE_RULE [gas_shadow_compiles_def])
       gas_shadow_compiles_compile_external_jobs >>
     asm_rewrite_tac[SND]) >>
  `gas_shadow_state checks shchecks` by
    (qspec_then `lbl` mp_tac (GEN_ALL gas_shadow_compiles_new_block) >>
     simp_tac (srw_ss()) [gas_shadow_compiles_def] >>
     disch_then (qspecl_then [`start`,`shstart`] mp_tac) >>
     asm_rewrite_tac[SND] >> strip_tac >> asm_rewrite_tac[]) >>
  `gas_shadow_state reg shreg` by
    (mp_tac (Q.INST [`min_cds` |-> `m`, `payable` |-> `pay`]
       gas_shadow_compiles_compile_entry_checks) >>
     simp_tac (srw_ss()) [gas_shadow_compiles_def] >>
     disch_then (qspecl_then [`checks`,`shchecks`] mp_tac) >>
     asm_rewrite_tac[SND]) >>
  `gas_shadow_env T cf = shcf /\ gas_shadow_state sa sha` by
    (qspecl_then [`pa`,`ce`,`4`]
       (drule_then (mp_tac o SPEC_ALL) o Q.SPECL [`reg`,`shreg`] o
        REWRITE_RULE [gas_shadow_compiles_env_def])
       (Q.INST [`sd` |-> `T`] gas_shadow_compiles_env_register_positional_args) >>
     asm_rewrite_tac[FST,SND]) >>
  qexistsl_tac [`checks`,`reg`,`cf`,`sa`,`done`,`sha`,`shdone`] >>
  asm_rewrite_tac[] >> conj_tac
  >- (irule ci_mono_trans >> qexists_tac `start` >> conj_tac
      >- (qspecl_then [`pre`,`sd`] mp_tac compile_external_jobs_ci_mono >> simp[]) >>
      qspecl_then [`lbl`,`start`] mp_tac ci_mono_new_block >> simp[]) >>
  `~block_is_terminated checks` by simp[block_is_terminated_def] >>
  `~block_is_terminated reg` by (irule compile_entry_checks_open >> metis_tac[]) >>
  metis_tac[registration_noop_or_open]
QED

Finalise grouped_legacy_paired_code

Theorem compile_selector_case_body_interval:
  compile_selector_case mid sel lbl (action : unit compiler) st = ((),tail) /\
  fn_has_code st tail fn /\ (!sc. ci_mono sc (SND (action sc))) ==>
  ?matched cmp next named branch checks done.
    emit_op EQ [mid; Lit (n2w sel)] st = (matched,cmp) /\
    fresh_label "next" cmp = (next,named) /\
    emit_inst JNZ [matched; Label lbl; Label next] [] named = ((),branch) /\
    new_block lbl branch = (branch.cs_current_bb,checks) /\
    checks.cs_current_bb = lbl /\ checks.cs_current_insts = [] /\
    checks.cs_next_var = SUC st.cs_next_var /\ ci_mono st checks /\
    action checks = ((),done) /\ fn_has_code checks done fn /\
    ci_mono done tail
Proof
  simp[compile_selector_case_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[oneTheory.one] >>
  rename1 `emit_op EQ _ st = (matched,cmp)` >>
  rename1 `fresh_label "next" cmp = (next,named)` >>
  rename1 `emit_inst JNZ _ [] named = ((),branch)` >>
  rename1 `new_block lbl branch = (_,checks)` >>
  rename1 `action checks = ((),done)` >>
  rename1 `new_block next done = (_,tail)` >>
  `ci_mono st cmp /\ ci_mono cmp named /\ ci_mono named branch /\
   ci_mono branch checks /\ ci_mono done tail` by
    metis_tac[ci_mono_emit_op, ci_mono_fresh_label, ci_mono_emit_inst, ci_mono_new_block, SND] >>
  `ci_mono st checks` by metis_tac[ci_mono_trans] >>
  `ci_mono checks done` by
    (qpat_assum `action checks = ((),done)` (fn eq =>
       qpat_assum `!sc. ci_mono sc _`
         (qspec_then `checks` (ACCEPT_TAC o REWRITE_RULE [eq,SND])))) >>
  `fn_has_code checks done fn` by
    (irule fn_has_code_mid >> fs[ci_mono_def] >> qexistsl_tac [`tail`,`st`] >> simp[]) >>
  `checks.cs_next_var = SUC st.cs_next_var` by
    gvs[emitHelperTheory.emit_op_def, emitHelperTheory.emit_inst_def, comp_bind_def,
        comp_ignore_bind_def, comp_return_def, emit_def, fresh_var_def, fresh_id_def,
        fresh_label_def, new_block_def, LET_THM, arithmeticTheory.ADD1] >>
  imp_res_tac new_block_props >> simp[]
QED

Theorem selector_case_opening_shadow[local]:
  gas_shadow_state st shst /\
  emit_op EQ [mid; Lit (n2w sel)] st = (matched,cmp) /\
  emit_op EQ [mid; Lit (n2w sel)] shst = (shmatched,shcmp) /\
  fresh_label "next" cmp = (next,named) /\
  fresh_label "next" shcmp = (shnext,shnamed) /\
  emit_inst JNZ [matched; Label lbl; Label next] [] named = ((),branch) /\
  emit_inst JNZ [shmatched; Label lbl; Label shnext] [] shnamed = ((),shbranch) /\
  new_block lbl branch = (branch.cs_current_bb,checks) /\
  new_block lbl shbranch = (shbranch.cs_current_bb,shchecks) ==>
  gas_shadow_state checks shchecks
Proof
  strip_tac >>
  `matched = shmatched /\ gas_shadow_state cmp shcmp` by
    (mp_tac (Q.SPECL [`st`,`shst`]
       (REWRITE_RULE [gas_shadow_compiles_def]
         (Q.INST [`opc` |-> `EQ`, `ops` |-> `[mid; Lit (n2w sel)]`]
           gas_shadow_compiles_emit_op_same))) >> simp[]) >>
  `next = shnext /\ gas_shadow_state named shnamed` by
    (mp_tac (Q.SPECL [`cmp`,`shcmp`]
       (REWRITE_RULE [gas_shadow_compiles_def]
         (Q.INST [`suffix` |-> `"next"`] gas_shadow_compiles_fresh_label))) >> simp[]) >>
  `gas_shadow_state branch shbranch` by
    (mp_tac (Q.SPECL [`named`,`shnamed`]
       (REWRITE_RULE [gas_shadow_compiles_def]
         (Q.INST [`opc` |-> `JNZ`,
           `ops` |-> `[matched; Label lbl; Label next]`, `outs` |-> `[]`]
           gas_shadow_compiles_emit_inst))) >> simp[]) >>
  mp_tac (Q.SPECL [`branch`,`shbranch`]
    (REWRITE_RULE [gas_shadow_compiles_def]
      (Q.INST [`label` |-> `lbl`] gas_shadow_compiles_new_block))) >> simp[]
QED

Theorem external_fn_body_arg_intervals:
  compile_external_fn_body (ce,pa,m,pay,nr,key,ut,view,ss,rt) checks = ((),done) /\
  fn_has_code checks done fn ==>
  ?reg cf sa.
    compile_entry_checks m pay checks = ((),reg) /\ fn_has_code checks reg fn /\
    compile_register_positional_args ce pa 4 reg = (cf,sa) /\ fn_has_code reg sa fn /\
    compile_guarded_body cf nr key ut view ss rt sa = ((),done) /\
    fn_has_code sa done fn /\ ci_mono checks reg /\ ci_mono reg sa /\ ci_mono sa done
Proof
  simp[compile_external_fn_body_def, compile_external_function_body_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[oneTheory.one] >>
  rename1 `compile_entry_checks m pay checks = ((),reg)` >>
  rename1 `compile_register_positional_args ce pa 4 reg = (cf,sa)` >>
  rename1 `compile_guarded_body cf nr key ut view ss rt sa = ((),done)` >>
  `ci_mono checks reg /\ ci_mono reg sa /\ ci_mono sa done` by
    metis_tac[compile_entry_checks_ci_mono, compile_register_positional_args_ci_mono,
      compile_guarded_body_ci_mono, SND] >>
  fs[ci_mono_def] >>
  metis_tac[fn_has_code_split, cs_extends_trans]
QED

val shadow_group = ``\group. case group of
  ExternalSingle selector package =>
    ExternalSingle selector (gas_shadow_external_package package)
| ExternalDefaults common entries specs off =>
    ExternalDefaults (common with <|ec_env := gas_shadow_env T common.ec_env;
                      ec_body := MAP gas_shadow_stmt common.ec_body|>)
      entries (MAP (\(n,ty,e). (n,ty,gas_shadow_expr e)) specs) off``;

Theorem grouped_inline_legacy_paired_code:
  compile_external_groups mid pre start = (prefix_jobs,skip_end) /\
  compile_selector_case mid sel lbl
    (compile_external_fn_body (ce,pa,m,pay,nr,key,ut,view,ss,rt)) skip_end = ((),sel_end) /\
  fn_has_code skip_end sel_end fn /\
  compile_group_dispatch_linear
    (MAP ^shadow_group (pre ++ ExternalSingle (sel,lbl,tag)
      (entry_lbl,ce,pa,m,pay,nr,key,ut,view,ss,rt)::post)) fallback sf = (shjobs,shd) /\
  fn_has_code sf shd shfn /\
  EVERY group_entry_labels_ok
    (pre ++ ExternalSingle (sel,lbl,tag) (entry_lbl,ce,pa,m,pay,nr,key,ut,view,ss,rt)::post) /\
  (!other other_jobs other_end other_fn.
    compile_group_dispatch_linear other fallback sf = (other_jobs,other_end) /\
    fn_has_code sf other_end other_fn /\ EVERY group_entry_labels_ok other ==>
    ?rr. compile_external_groups mid other start = (other_jobs,rr) /\
      fn_has_code start rr other_fn) ==>
  ?checks reg cf sa done sha shdone.
    checks.cs_current_bb = lbl /\ checks.cs_current_insts = [] /\
    checks.cs_next_var = SUC skip_end.cs_next_var /\ ci_mono skip_end checks /\
    skip_end.cs_next_id <= checks.cs_next_id /\
    compile_entry_checks m pay checks = ((),reg) /\ fn_has_code checks reg fn /\
    compile_register_positional_args ce pa 4 reg = (cf,sa) /\ fn_has_code reg sa fn /\
    ~block_is_terminated sa /\
    compile_guarded_body cf nr key ut view ss rt sa = ((),done) /\
    fn_has_code sa done fn /\ gas_shadow_state sa sha /\
    compile_guarded_body (gas_shadow_env T cf) nr key ut view (MAP gas_shadow_stmt ss)
      rt sha = ((),shdone) /\
    fn_has_code sha shdone shfn
Proof
  strip_tac >>
  qpat_assum `EVERY group_entry_labels_ok (pre ++ _)`
    (assume_tac o MATCH_MP group_entry_labels_ok_shadow) >>
  qpat_assum `!other other_jobs other_end other_fn. _`
    (qspecl_then [`MAP ^shadow_group (pre ++ ExternalSingle (sel,lbl,tag)
       (entry_lbl,ce,pa,m,pay,nr,key,ut,view,ss,rt)::post)`,`shjobs`,`shd`,`shfn`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `shend` strip_assume_tac) >>
  qpat_x_assum `compile_external_groups mid (MAP _ _) start = _`
    (assume_tac o SIMP_RULE (srw_ss()) [MAP_APPEND,gas_shadow_external_package_def]) >>
  fs[EVERY_APPEND,EVERY_DEF] >>
  `EVERY group_entry_labels_ok (MAP ^shadow_group post)` by
    (irule group_entry_labels_ok_shadow >> simp[]) >>
  drule_at (Pat `compile_external_groups mid (_ ++ _) start = (shjobs,shend)`)
    compile_external_groups_append_layout >>
  disch_then (qspec_then `shfn` mp_tac) >> impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`shpref`,`shtail`,`shskip`] strip_assume_tac) >>
  drule_at (Pat `compile_external_groups mid (ExternalSingle _ _::_) shskip = _`)
    compile_external_single_cons_layout >>
  disch_then (qspec_then `shfn` mp_tac) >> impl_tac >- simp[] >>
  disch_then (qx_choose_then `shafter` strip_assume_tac) >>
  `gas_shadow_state skip_end shskip` by
    (mp_tac (Q.SPECL [`pre`,`mid`,`start`,`start`]
       (Q.INST [`sd` |-> `T`] gas_shadow_compile_external_groups)) >>
     asm_rewrite_tac[SND, gas_shadow_state_refl] >> simp[]) >>
  mp_tac (Q.INST [`st` |-> `skip_end`, `tail` |-> `sel_end`,
    `action` |-> `compile_external_fn_body (ce,pa,m,pay,nr,key,ut,view,ss,rt)`]
    compile_selector_case_body_interval) >>
  simp[compile_external_fn_body_ci_mono] >>
  disch_then (qx_choosel_then [`matched`,`cmp`,`next`,`named`,`branch`,`checks`,`done`]
    strip_assume_tac) >>
  mp_tac (Q.INST [`st` |-> `shskip`, `tail` |-> `shafter`, `fn` |-> `shfn`,
    `action` |-> `compile_external_fn_body
       (gas_shadow_env T ce,pa,m,pay,nr,key,ut,view,MAP gas_shadow_stmt ss,rt)`]
    compile_selector_case_body_interval) >>
  simp[compile_external_fn_body_ci_mono] >>
  disch_then (qx_choosel_then
    [`shmatched`,`shcmp`,`shnext`,`shnamed`,`shbranch`,`shchecks`,`shdone`]
    strip_assume_tac) >>
  `gas_shadow_state checks shchecks` by (drule_all selector_case_opening_shadow >> simp[]) >>
  mp_tac (Q.INST [`checks` |-> `checks`,`done` |-> `done`] external_fn_body_arg_intervals) >>
  simp[] >> disch_then (qx_choosel_then [`reg`,`cf`,`sa`] strip_assume_tac) >>
  mp_tac (Q.INST [`checks` |-> `shchecks`,`done` |-> `shdone`,`fn` |-> `shfn`,
      `ce` |-> `gas_shadow_env T ce`,`ss` |-> `MAP gas_shadow_stmt ss`]
    external_fn_body_arg_intervals) >>
  simp[] >> disch_then (qx_choosel_then [`shreg`,`shcf`,`sha`] strip_assume_tac) >>
  `gas_shadow_state reg shreg` by
    (mp_tac (Q.SPECL [`checks`,`shchecks`]
      (REWRITE_RULE [gas_shadow_compiles_def]
        (Q.INST [`min_cds` |-> `m`, `payable` |-> `pay`]
          gas_shadow_compiles_compile_entry_checks))) >> simp[]) >>
  `gas_shadow_env T cf = shcf /\ gas_shadow_state sa sha` by
    (qspecl_then [`pa`,`ce`,`4`]
       (drule_then (mp_tac o SPEC_ALL) o Q.SPECL [`reg`,`shreg`] o
        REWRITE_RULE [gas_shadow_compiles_env_def])
       (Q.INST [`sd` |-> `T`] gas_shadow_compiles_env_register_positional_args) >>
     asm_rewrite_tac[FST,SND]) >>
  qexistsl_tac [`checks`,`reg`,`cf`,`sa`,`done`,`sha`,`shdone`] >>
  fs[ci_mono_def] >>
  `~block_is_terminated checks` by simp[block_is_terminated_def] >>
  `~block_is_terminated reg` by (irule compile_entry_checks_open >> metis_tac[]) >>
  metis_tac[registration_noop_or_open]
QED
