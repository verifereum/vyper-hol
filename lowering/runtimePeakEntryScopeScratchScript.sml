Theory runtimePeakEntryScopeScratch
Ancestors
  runtimePeakMemoryPackage runtimePeakMemoryStmt runtimePeakMemoryCode
  loweringShapeDefs loweringShapeProps moduleLowering stmtLowering
  compileEnv emitHelper venomInst list pred_set supportedExprTraverse
  loweringStateRelDefs vyperCompiler

val outside = ``\es es' v. not_fresh_at es v \/ ~not_fresh_at es' v``

val outside_code = ``\start cut finish.
  !es es'. start.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= cut.cs_next_var ==>
    EVERY (shape_inst_names (^outside es es')) (added_insts cut finish)``

val region = ``\mods track window allowed binds first last.
  if track then peak_region_with_scoped_extend_runs mods window allowed binds first last
  else peak_target_region_step window allowed binds first last``

Theorem runtime_entry_region_compose_scope_text:
  ^region mods track w t p a b /\ ^region mods track w t p b c /\
  (* Only use this name premise at a run-bearing cut. Attach a kwarg
     bind or dispatch prefix with peak_target_scoped_runs_after_plain_prefix. *)
  (track ==> a.cs_next_var <= b.cs_next_var /\ b.cs_next_var <= c.cs_next_var /\
    ^outside_code a b c) ==>
  ^region mods track w t p a c
Proof
  cheat
QED

Theorem runtime_entry_plain_scope_text:
  peak_target_region_step w t p b c /\ EVERY (\i. i.inst_opcode <> SETFMP) (added_insts b c) ==>
  ^region mods track w t p b c
Proof
  cheat
QED

Theorem kwarg_capture_counter_slice:
  EVERY (\(name,ty,e). ~supported_expr_exists (expr_shape_root_mode F) e) specs /\
  shape_state g /\ compile_create_kwarg_allocas ce specs g = (vars,k) ==>
  g.cs_next_var <= k.cs_next_var /\ shape_state k /\
  kwarg_vars_shape_mode (\v. ~not_fresh_at g v) F k vars
Proof
  cheat
QED

Triviality grouped_job_shape_mono:
  shape_mode_extends (K T) F F jump_label_ok s t /\ (!v. P v ==> Q v) /\
  external_job_shape_mode_ok P F s job ==>
  external_job_shape_mode_ok Q F t job
Proof
  Cases_on `job` >>
  simp[external_job_shape_mode_ok_def, kwarg_vars_shape_mode_def,
       EVERY_MEM, pairTheory.FORALL_PROD] >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  rename1 `MEM (_,ptr_op:operand,_,_) _` >>
  `loweringShapeDefs$plain_operand (K T) s ptr_op` by fs[plain_operand_def] >>
  `loweringShapeDefs$plain_operand (K T) t ptr_op` by metis_tac[plain_operand_mono_mode] >>
  fs[plain_operand_def] >> metis_tac[]
QED

Theorem external_groups_scope_after_piece:
  compile_external_groups mid groups q = (jobs,cut) /\
  EVERY (external_group_shape_mode_ok F) groups /\ shape_state q /\
  plain_operand (\v. not_fresh_at p v) q mid /\
  EVERY (external_job_shape_mode_ok (\v. not_fresh_at p v) F q) prev ==>
  cs_extends q cut /\ q.cs_next_var <= cut.cs_next_var /\ shape_state cut /\
  ^outside_code p q cut /\
  !es es'. p.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= q.cs_next_var ==>
    EVERY (external_job_shape_mode_ok (^outside es es') F cut) (prev ++ jobs)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `!VP. shape_fresh_names VP q /\ plain_operand VP q mid ==>
     shape_mode_extends VP F F jump_label_ok q cut /\ shape_state cut /\
     EVERY (external_job_shape_mode_ok VP F cut) jobs` by
    (gen_tac >> strip_tac >>
     mp_tac (Q.SPECL [`groups`,`mid`] (Q.INST [`static` |-> `F`] compile_external_groups_shape_mode)) >>
     asm_simp_tac bool_ss [shape_mode_step_def] >>
     disch_then (qspecl_then [`q`,`jobs`,`cut`] mp_tac) >> asm_simp_tac bool_ss []) >>
  `shape_mode_extends (K T) F F jump_label_ok q cut /\ shape_state cut` by
    (first_x_assum (qspec_then `K T` mp_tac) >>
     fs[shape_fresh_names_unrestricted, plain_operand_def]) >>
  `!es es'. p.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= q.cs_next_var ==>
      shape_mode_extends (^outside es es') F F jump_label_ok q cut /\
      EVERY (external_job_shape_mode_ok (^outside es es') F cut) (prev ++ jobs)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!VP. shape_fresh_names VP q /\ _ ==> _`
       (qspec_then `^outside es es'` mp_tac) >>
     impl_tac >- (fs[shape_fresh_names_def, plain_operand_def] >> metis_tac[not_fresh_at_mono]) >>
     simp_tac bool_ss [EVERY_APPEND] >> strip_tac >> asm_rewrite_tac[] >>
     fs[EVERY_MEM] >> rpt strip_tac >> irule grouped_job_shape_mono >>
     qexistsl_tac [`not_fresh_at p`,`q`] >> asm_rewrite_tac[] >>
     metis_tac[not_fresh_at_mono]) >>
  fs[shape_mode_extends_def] >> metis_tac[]
QED

val scoped_grouped_job = ``\mods w job lbl. case job of
    ExternalLegacyJob (k,ce,args,cds,pay,nr,key,trans,view,fbody,rt) =>
      k = lbl /\ (!st. compile_state_ok st /\ shape_state st ==>
        peak_region_with_scoped_extend_runs mods w {} {} st
          (SND (compile_external_function_body ce args nr key trans view fbody rt st)) /\
          shape_state (SND (compile_external_function_body ce args nr key trans view fbody rt st)))
  | ExternalCommonJob c vars =>
      c.ec_common_label = lbl /\
      (!st. compile_state_ok st /\ shape_state st /\ kwarg_vars_shape_mode (K T) F st vars ==>
        peak_region_with_scoped_extend_runs mods w {} {} st
          (SND (compile_common_function_body c.ec_env c.ec_pos_args vars
            c.ec_nonreentrant c.ec_nkey c.ec_transient c.ec_view c.ec_body c.ec_return st)) /\
        shape_state (SND (compile_common_function_body c.ec_env c.ec_pos_args vars
          c.ec_nonreentrant c.ec_nkey c.ec_transient c.ec_view c.ec_body c.ec_return st)))``

Triviality grouped_open_job:
  compile_state_ok s /\ shape_state s /\ k IN a /\ label_external s k /\
  (!t. compile_state_ok t /\ shape_state t /\ t = SND (new_block k s) ==>
    peak_region_with_scoped_extend_runs mods w {} {} t (SND (action t))) ==>
  peak_region_with_scoped_extend_runs mods w a {k} s
    (SND (action (SND (new_block k s))))
Proof
  strip_tac >> Cases_on `new_block k s` >> rename1 `new_block k s = (old,t)` >>
  `compile_state_ok t /\ shape_state t` by
    metis_tac[emitHelperPropsTheory.compile_state_ok_new_block, shape_state_new_block, pairTheory.SND] >>
  `peak_region_with_scoped_extend_runs mods w {} {} t (SND (action t))` by
    (qpat_assum `!t. compile_state_ok t /\ _ ==> _` (qspec_then `t` mp_tac) >>
     asm_simp_tac bool_ss [pairTheory.SND]) >>
  mp_tac (Q.INST [`u` |-> `old`, `fin` |-> `SND (action t)`] runtime_scoped_open_block) >>
  asm_simp_tac bool_ss [pairTheory.SND]
QED

Theorem runtime_deferred_job_scoped:
  compile_state_ok s /\ shape_state s /\ k IN a /\ label_external s k /\
  external_job_shape_mode_ok (K T) F s job /\ ^scoped_grouped_job mods w job k ==>
  peak_region_with_scoped_extend_runs mods w a {k} s (SND (compile_external_jobs [job] s))
Proof
  Cases_on `job` >> simp_tac bool_ss [external_job_shape_mode_ok_def]
  >- (rename1 `ExternalLegacyJob pkg` >> PairCases_on `pkg` >>
      simp_tac (srw_ss()) [compile_external_jobs_def, compile_external_fn_bodies_def,
        comp_ignore_bind_def, comp_bind_def, comp_return_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
      strip_tac >> qpat_x_assum `pkg0 = k` SUBST_ALL_TAC >>
      mp_tac (Q.INST [`action` |-> `compile_external_fn_body
        (pkg1,pkg2,pkg3,pkg4,pkg5,pkg6,pkg7,pkg8,pkg9,pkg10)`] (INST_TYPE [alpha |-> oneSyntax.one_ty] grouped_open_job)) >>
      impl_tac >- (asm_simp_tac bool_ss [] >> rpt strip_tac >>
        mp_tac (Q.INST [`s` |-> `SND (new_block k s)`, `ce` |-> `pkg1`, `args` |-> `pkg2`,
          `cds` |-> `pkg3`, `pay` |-> `pkg4`, `nr` |-> `pkg5`, `key` |-> `pkg6`,
          `tr` |-> `pkg7`, `vw` |-> `pkg8`, `fss` |-> `pkg9`, `rt` |-> `pkg10`] runtime_selector_package_scoped) >>
        asm_simp_tac bool_ss []) >> simp_tac bool_ss []) >>
  rename1 `ExternalCommonJob c vars` >>
  simp_tac (srw_ss()) [compile_external_jobs_def, comp_ignore_bind_def, comp_bind_def,
    comp_return_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  strip_tac >> qpat_x_assum `c.ec_common_label = k` (SUBST_ALL_TAC o SYM) >>
  mp_tac (Q.INST [`k` |-> `c.ec_common_label`,
    `action` |-> `compile_common_function_body c.ec_env c.ec_pos_args (vars:(string # operand # type # expr) list)
      c.ec_nonreentrant c.ec_nkey c.ec_transient c.ec_view c.ec_body c.ec_return`]
    (INST_TYPE [alpha |-> oneSyntax.one_ty] grouped_open_job)) >>
  impl_tac >-
    (asm_simp_tac bool_ss [] >> rpt strip_tac >>
     qpat_assum `!st. compile_state_ok st /\ shape_state st /\ kwarg_vars_shape_mode _ _ _ _ ==> _`
       (qspec_then `SND (new_block c.ec_common_label s)` mp_tac) >>
     fs[kwarg_vars_shape_mode_def, pairTheory.FORALL_PROD, plain_operand_def,
       new_block_def, state_insts_def, all_blocks_def, not_fresh_at_def]) >>
  simp_tac bool_ss []
QED

Triviality grouped_jobs_shape:
  shape_state s /\ shape_fresh_names VP s /\
  EVERY (external_job_shape_mode_ok VP F s) jobs ==>
  shape_mode_extends VP F F jump_label_ok s (SND (compile_external_jobs jobs s)) /\
  shape_state (SND (compile_external_jobs jobs s))
Proof
  strip_tac >>
  mp_tac (Q.SPEC `jobs` (Q.INST [`static` |-> `F`] compile_external_jobs_shape_mode)) >>
  simp_tac bool_ss [shape_mode_step_def] >>
  Cases_on `compile_external_jobs jobs s` >> rename1 `_ = (u,fin)` >>
  disch_then (qspecl_then [`s`,`u`,`fin`] mp_tac) >> asm_simp_tac bool_ss [pairTheory.SND]
QED

Theorem runtime_deferred_jobs_scoped:
  !jobs ls s.
    compile_state_ok s /\ shape_state s /\ origin.cs_next_var <= s.cs_next_var /\
    ALL_DISTINCT ls /\ set ls SUBSET allowed /\
    (!k. MEM k ls ==> label_external s k) /\
    EVERY (external_job_shape_mode_ok (not_fresh_at origin) F s) jobs /\
    LIST_REL (^scoped_grouped_job mods w) jobs ls ==>
    peak_region_with_scoped_extend_runs mods w allowed (set ls) s
      (SND (compile_external_jobs jobs s))
Proof
  simp_tac bool_ss [] >> Induct
  >- (Cases >> simp_tac (srw_ss()) [compile_external_jobs_def, comp_return_def] >>
      strip_tac >> mp_tac (Q.INST [`scope` |-> `T`, `t` |-> `s`,
        `p` |-> `{}:string set`, `a` |-> `allowed`] runtime_entry_plain_scope) >>
      simp[peak_target_region_step_rules, added_insts_def,
        rich_listTheory.DROP_LENGTH_NIL]) >>
  gen_tac >> Cases >> simp_tac (srw_ss()) [INSERT_SUBSET] >> rpt gen_tac >> strip_tac >>
  rename1 `LIST_REL _ jobs ls` >>
  rename1 `external_job_shape_mode_ok (not_fresh_at origin) F s job` >>
  rename1 `k NOTIN set ls` >>
  qabbrev_tac `next = SND (compile_external_jobs [job] s)` >>
  `external_job_shape_mode_ok (K T) F s job` by
    (qpat_assum `external_job_shape_mode_ok (not_fresh_at origin) F s job` mp_tac >>
     Cases_on `job` >> simp_tac (srw_ss()) [external_job_shape_mode_ok_def,
       kwarg_vars_shape_mode_def, EVERY_MEM, pairTheory.FORALL_PROD, plain_operand_def] >>
     rpt strip_tac >> first_x_assum drule >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods w allowed {k} s next` by
    (mp_tac (Q.INST [`a` |-> `allowed`] runtime_deferred_job_scoped) >>
     simp_tac bool_ss [Abbr `next`] >> impl_tac
     >- (asm_simp_tac bool_ss [] >> simp[]) >> disch_then ACCEPT_TAC) >>
  `compile_state_ok next` by fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  `shape_state next /\ shape_mode_extends (K T) F F jump_label_ok s next` by
    (mp_tac (Q.SPEC `[job]` (Q.INST [`VP` |-> `K T`, `static` |-> `F`]
       compile_external_jobs_shape_mode)) >>
     simp_tac bool_ss [shape_mode_step_def, EVERY_DEF] >>
     disch_then (qspecl_then [`s`,`()`,`next`] mp_tac) >>
     Cases_on `compile_external_jobs [job] s` >> rename1 `_ = (u,fin)` >> Cases_on `u` >>
     simp[Abbr `next`]) >>
  `origin.cs_next_var <= next.cs_next_var` by
    (fs[shape_mode_extends_def] >> decide_tac) >>
  `!l. MEM l ls ==> label_external next l` by
    (rpt strip_tac >> `label_external s l /\ l <> k` by
       (conj_tac >- (qpat_assum `!x. _ ==> label_external s x` (qspec_then `l` mp_tac) >> simp[]) >>
        CCONTR_TAC >> gvs[]) >>
     fs[peak_target_region_step_def, peak_target_emit_step_def] >>
     `~MEM l (added_labels s next)` by
       (qpat_assum `EVERY _ (added_labels s next)` (fn th =>
          mp_tac (Q.SPEC `l` (SIMP_RULE (srw_ss()) [EVERY_MEM] th))) >>
        fs[label_external_def]) >>
     imp_res_tac peak_bound_labels_append >>
     mp_tac (Q.SPECL [`l`,`s`,`next`] emitHelperPropsTheory.label_external_mono) >>
     fs[SUBSET_DEF, label_external_def]) >>
  `EVERY (external_job_shape_mode_ok (not_fresh_at origin) F next) jobs` by
    (fs[EVERY_MEM] >> metis_tac[grouped_job_shape_mono]) >>
  qabbrev_tac `fin = SND (compile_external_jobs jobs next)` >>
  `peak_region_with_scoped_extend_runs mods w allowed (set ls) next fin` by
    (qpat_assum `!ls s. _ ==> _` (qspecl_then [`ls`,`next`] mp_tac) >>
     impl_tac >- asm_simp_tac (srw_ss()) [] >>
     simp_tac bool_ss [Abbr `fin`]) >>
  `!es es'. s.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= next.cs_next_var ==>
      next.cs_next_var <= fin.cs_next_var /\
      EVERY (shape_inst_names (^outside es es')) (added_insts next fin)` by
    (rpt strip_tac >>
     `shape_fresh_names (^outside es es') next` by
       (simp[shape_fresh_names_def] >> metis_tac[not_fresh_at_mono]) >>
     `EVERY (external_job_shape_mode_ok (^outside es es') F next) jobs` by
       (fs[EVERY_MEM] >> rpt strip_tac >> irule grouped_job_shape_mono >>
        qexistsl_tac [`not_fresh_at origin`,`s`] >>
        fs[] >> rpt strip_tac >> disj1_tac >> irule not_fresh_at_mono >>
        qexists_tac `origin` >> fs[] >> decide_tac) >>
     mp_tac (Q.INST [`s` |-> `next`,`VP` |-> `^outside es es'`] grouped_jobs_shape) >>
     fs[Abbr `fin`, shape_mode_extends_def]) >>
  `SND (compile_external_jobs (job::jobs) s) = fin` by
    (Cases_on `job` >> simp[Abbr `fin`, Abbr `next`, compile_external_jobs_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY]) >>
  `peak_region_with_scoped_extend_runs mods w allowed (k INSERT set ls) s next` by
    (irule peak_target_region_mono_scoped_runs >>
     qexistsl_tac [`allowed`,`{k}`] >> fs[]) >>
  `peak_region_with_scoped_extend_runs mods w allowed (k INSERT set ls) next fin` by
    (irule peak_target_region_mono_scoped_runs >>
     qexistsl_tac [`allowed`,`set ls`] >> fs[SUBSET_DEF]) >>
  asm_rewrite_tac[] >>
  irule (SIMP_RULE bool_ss [] peak_target_region_step_compose_scoped_extend_runs) >>
  qexists_tac `next` >>
  `next.cs_next_var <= fin.cs_next_var` by (first_x_assum (qspecl_then [`s`,`next`] mp_tac) >> simp[]) >>
  fs[shape_mode_extends_def]
QED

Theorem runtime_grouped_entry_scoped_empty:
  compile_state_ok s /\ shape_state s /\ ALL_DISTINCT (k::ls) /\
  set (k::ls) SUBSET allowed /\ (!l. MEM l (k::ls) ==> label_external s l) /\
  EVERY (external_job_shape_mode_ok (not_fresh_at s) F s) jobs /\
  LIST_REL (^scoped_grouped_job mods w) jobs ls /\ fallback_shape_mode_ok F fb /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,fbody,rt) =>
    !t. compile_state_ok t /\ shape_state t ==> peak_region_with_scoped_extend_runs mods w {} {} t
      (SND (compile_fallback_body ce pay nr key tr vw fbody rt t)) /\
      shape_state (SND (compile_fallback_body ce pay nr key tr vw fbody rt t))) /\
  emit_inst JMP [Label k] [] s = (u,cut) /\
  compile_external_jobs jobs cut = ((),jobs_end) /\ new_block k jobs_end = (v,fb_start) /\
  (case fb of NONE => compile_empty_revert | SOME (ce,pay,nr,key,tr,vw,fbody,rt) =>
    compile_fallback_body ce pay nr key tr vw fbody rt) fb_start = ((),last) ==>
  peak_region_with_scoped_extend_runs mods w allowed (set (k::ls)) s last /\
  shape_state last
Proof
  simp_tac bool_ss [MEM, LIST_TO_SET, INSERT_SUBSET, ALL_DISTINCT, DISJ_IMP_THM,
    FORALL_AND_THM] >> strip_tac >>
  drule_all_then (strip_assume_tac o Q.SPEC `w`)
    (Q.INST [`VP` |-> `K T`] runtime_grouped_closing_jump) >>
  `compile_state_ok cut /\ cs_extends s cut` by fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  drule compilerInstructionSuffixTheory.added_insts_emit_inst >> strip_tac >>
  `!P. (!x. not_fresh_at s x ==> P x) ==> EVERY (external_job_shape_mode_ok P F cut) jobs` by
    (fs[EVERY_MEM] >> rpt strip_tac >> rename1 `MEM job jobs` >>
     `external_job_shape_mode_ok (not_fresh_at s) F s job` by res_tac >>
     Cases_on `job` >> fs[external_job_shape_mode_ok_def, kwarg_vars_shape_mode_def,
       EVERY_MEM, pairTheory.FORALL_PROD, plain_operand_def] >>
     qpat_x_assum `emit_inst JMP _ _ _ = _`
       (strip_assume_tac o SIMP_RULE bool_ss [loweringShapeRulesTheory.emit_inst_eq, pairTheory.PAIR_EQ]) >>
     gvs[state_insts_def, all_blocks_def, opaque_out_def, mk_inst_def, not_fresh_at_def] >>
     rpt gen_tac >> strip_tac >> first_x_assum drule >>
     rpt strip_tac >> gvs[] >>
     qmatch_goalsub_abbrev_tac `inst = jmp` >> Cases_on `inst = jmp` >>
     fs[Abbr `jmp`] >> metis_tac[]) >>
  `peak_region_with_scoped_extend_runs mods w allowed (set ls) cut jobs_end` by
    (mp_tac (Q.SPECL [`jobs`,`ls`,`cut`] (Q.INST [`origin` |-> `s`] runtime_deferred_jobs_scoped)) >>
     impl_tac >- fs[] >> fs[]) >>
  `shape_state jobs_end /\ cut.cs_next_var <= jobs_end.cs_next_var` by
    (mp_tac (Q.INST [`s` |-> `cut`,`VP` |-> `K T`] grouped_jobs_shape) >>
     asm_simp_tac (srw_ss()) [shape_mode_extends_def]) >>
  `shape_state fb_start` by metis_tac[shape_state_new_block, pairTheory.SND] >>
  `shape_state last` by
    (mp_tac (Q.INST [`VP` |-> `K T`] runtime_fallback_action_shape) >>
     asm_simp_tac bool_ss [shape_mode_step_def] >>
     disch_then (qspecl_then [`fb_start`,`()`,`last`] mp_tac) >>
     asm_simp_tac bool_ss [shape_fresh_names_unrestricted]) >>
  `peak_region_with_scoped_extend_runs mods w allowed (k INSERT set ls) cut last` by
    (mp_tac (Q.INST [`s` |-> `cut`,`p` |-> `set ls`,`a` |-> `allowed`,
        `m` |-> `compile_external_jobs jobs`]
        (INST_TYPE [alpha |-> oneSyntax.one_ty] runtime_region_fallback_after_scoped)) >>
     impl_tac >-
       (`label_external cut k` by metis_tac[] >>
        `k NOTIN set ls` by simp[] >>
        qpat_x_assum `cut.cs_next_var = s.cs_next_var` (assume_tac o SYM) >>
        RULE_ASSUM_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
        CONV_TAC (REDEPTH_CONV BETA_CONV) >>
        asm_simp_tac bool_ss [pairTheory.SND] >> first_assum ACCEPT_TAC) >>
     fs[comp_ignore_bind_def, comp_bind_def]) >>
  `EVERY (\i. i.inst_opcode <> SETFMP) (added_insts s cut)` by simp[mk_inst_def] >>
  `s.cs_next_var <= cut.cs_next_var` by simp[] >>
  qpat_x_assum `cut.cs_next_var = s.cs_next_var` kall_tac >>
  `peak_region_with_scoped_extend_runs mods w allowed {} s cut` by
    (mp_tac (Q.INST [`window` |-> `w`, `allowed` |-> `allowed`,
       `binds` |-> `{}:string set`, `st` |-> `s`, `st'` |-> `cut`]
       peak_target_region_step_no_restore_scoped_runs) >>
     RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_simp_tac bool_ss []) >>
  `peak_region_with_scoped_extend_runs mods w allowed (k INSERT set ls) s cut` by
    (mp_tac (Q.INST [`binds` |-> `{}:string set`, `pending` |-> `k INSERT set ls`,
       `allowed` |-> `allowed`, `more` |-> `allowed`, `a` |-> `s`, `b` |-> `cut`]
       peak_target_region_mono_scoped_runs) >>
     RULE_ASSUM_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
     asm_simp_tac bool_ss [EMPTY_SUBSET, SUBSET_REFL] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `peak_target_region_step w allowed (k INSERT set ls) s last` by
    (irule peak_target_region_step_compose >> qexists_tac `cut` >> fs[]) >>
  `peak_target_emit_step allowed s cut` by fs[peak_target_region_step_def] >>
  mp_tac (Q.SPECL [`allowed`,`k INSERT set ls`,`s`,`cut`,`last`,`allowed`,`k INSERT set ls`]
    (Q.GENL [`t`,`p`,`a`,`b`,`c`,`more`,`binds`] peak_target_scoped_runs_after_plain_prefix)) >>
  RULE_ASSUM_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  asm_simp_tac bool_ss []
QED

(* Induct after the dispatch prefix, then attach that prefix with prev empty. *)
val grouped_tail_statement = ``
  compile_state_ok first /\ shape_state first /\ plain_operand (K T) first mid /\
  EVERY (external_group_shape_mode_ok F) groups /\ fallback_shape_mode_ok F fb /\
  EVERY (external_job_shape_mode_ok (\v. not_fresh_at first v) F first) prev /\
  LIST_REL (^scoped_grouped_job mods w) prev prior_labels /\
  LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = ([k],[])
    | ExternalDefaults common entries specs off =>
        row = (MAP (\(_,k,_,_). k) entries,[common.ec_common_label])) groups rows /\
  labels = fb_label :: (FLAT (MAP FST rows) ++ prior_labels ++ FLAT (MAP SND rows)) /\
  ALL_DISTINCT labels /\ set labels SUBSET allowed /\
  (!lbl. MEM lbl labels ==> label_external first lbl) /\
  EVERY (\g. case g of
      ExternalSingle sel pkg => ^scoped_grouped_job mods w (ExternalLegacyJob pkg) (FST pkg)
    | ExternalDefaults c entries specs off =>
        (!vars. ^scoped_grouped_job mods w (ExternalCommonJob c vars) c.ec_common_label) /\
        (!e ct st. MEM e (MAP (\(_,_,d). d) specs) /\ compile_state_ok st ==>
          peak_target_region_step w {} {} st (SND (compile_expr c.ec_env ct e st)))) groups /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
    !st. compile_state_ok st /\ shape_state st ==> peak_region_with_scoped_extend_runs mods w {} {} st
      (SND (compile_fallback_body ce pay nr key trans view fbody rt st)) /\
      shape_state (SND (compile_fallback_body ce pay nr key trans view fbody rt st))) /\
  compile_external_groups mid groups first = (jobs,dispatch_end) /\
  emit_inst JMP [Label fb_label] [] dispatch_end = (u,cut) /\
  compile_external_jobs (prev ++ jobs) cut = ((),jobs_end) /\
  new_block fb_label jobs_end = (v,fb_start) /\
  (case fb of NONE => compile_empty_revert | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
    compile_fallback_body ce pay nr key trans view fbody rt) fb_start = ((),last) ==>
  peak_region_with_scoped_extend_runs mods w allowed (set labels) first last /\
  shape_state last``

Triviality grouped_cut_shape:
  shape_state first /\ plain_operand (K T) first mid /\
  EVERY (external_group_shape_mode_ok F) groups /\
  EVERY (external_job_shape_mode_ok (not_fresh_at first) F first) prev /\
  compile_external_groups mid groups first = (jobs,done) ==>
  shape_state done /\ plain_operand (K T) done mid /\
  EVERY (external_job_shape_mode_ok (not_fresh_at done) F done) (prev ++ jobs)
Proof
  strip_tac >>
  `shape_mode_extends (K T) F F jump_label_ok first done /\ shape_state done /\
   EVERY (external_job_shape_mode_ok (K T) F done) jobs` by
    (mp_tac (Q.SPECL [`groups`,`mid`] (Q.INST [`VP` |-> `K T`,`static` |-> `F`]
       compile_external_groups_shape_mode)) >>
     asm_simp_tac bool_ss [shape_mode_step_def] >>
     disch_then (qspecl_then [`first`,`jobs`,`done`] mp_tac) >>
     asm_simp_tac bool_ss [shape_fresh_names_unrestricted]) >>
  `first.cs_next_var <= done.cs_next_var` by fs[shape_mode_extends_def] >>
  simp[EVERY_APPEND] >> rpt conj_tac
  >- metis_tac[plain_operand_mono_mode]
  >- (fs[EVERY_MEM] >> metis_tac[grouped_job_shape_mono, not_fresh_at_mono]) >>
  qpat_x_assum `EVERY (external_job_shape_mode_ok (K T) F done) jobs` mp_tac >>
  simp[EVERY_MEM] >> rpt strip_tac >> rename1 `MEM job jobs` >>
  first_x_assum drule >> Cases_on `job` >>
  simp[external_job_shape_mode_ok_def, kwarg_vars_shape_mode_def,
       EVERY_MEM, pairTheory.FORALL_PROD, plain_operand_def] >> metis_tac[]
QED

val grouped_tail_contract =
  let val tm = grouped_tail_statement
      fun var name = valOf (List.find (fn v => fst (dest_var v) = name) (free_vars tm))
  in mk_abs (var "groups", list_mk_forall
      (map var ["first", "prev", "prior_labels", "rows", "labels", "jobs"], tm)) end

Theorem runtime_grouped_defaults_scoped_arm:
  ^grouped_tail_contract groups ==>
  ^grouped_tail_contract (ExternalDefaults common entries specs off::groups)
Proof
  simp_tac bool_ss [] >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `rows` >> gvs[] >> rename1 `LIST_REL _ groups rows` >>
  RULE_ASSUM_TAC (CONV_RULE (REDEPTH_CONV ETA_CONV)) >>
  qabbrev_tac `selectors = MAP (\(_,k,_,_). k) entries` >>
  qmatch_goalsub_abbrev_tac `peak_target_region_step w allowed binds first last` >>
  Cases_on `compile_create_kwarg_allocas common.ec_env specs first` >>
  rename1 `compile_create_kwarg_allocas _ _ _ = (vars,kw)` >>
  Cases_on `compile_group_entries mid entries common vars off kw` >>
  rename1 `compile_group_entries _ _ _ _ _ _ = (u',done)` >> Cases_on `u'` >>
  Cases_on `compile_external_groups mid groups done` >>
  rename1 `compile_external_groups mid groups done = (later,dispatch_end')` >>
  `compile_external_groups mid [ExternalDefaults common entries specs off] first =
     ([ExternalCommonJob common vars],done)` by
    asm_simp_tac (srw_ss()) [compile_external_groups_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, LET_THM, pairTheory.ELIM_UNCURRY] >>
  `jobs = ExternalCommonJob common vars::later /\ dispatch_end = dispatch_end'` by
    fs[compile_external_groups_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       LET_THM, pairTheory.ELIM_UNCURRY] >>
  `peak_target_region_step w allowed (set selectors) first done /\
   EVERY (\i. i.inst_opcode <> SETFMP) (added_insts first done) /\
   first.cs_next_var <= done.cs_next_var /\
   (!k. label_external first k /\ ~MEM k selectors ==> label_external done k)` by
    (irule (Q.INST [`common` |-> `common`,`entries` |-> `entries`,`mid` |-> `mid`,
       `off` |-> `off`,`specs` |-> `specs`,`cut` |-> `kw`,`vars` |-> `vars`]
       (INST_TYPE [alpha |-> stringSyntax.string_ty] runtime_grouped_defaults_prefix)) >>
     fs[LIST_TO_SET_APPEND, UNION_SUBSET, ALL_DISTINCT_APPEND, MEM_APPEND, Abbr `selectors`] >>
     metis_tac[]) >>
  `compile_state_ok done` by fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  `shape_state done /\ plain_operand (K T) done mid /\
   EVERY (external_job_shape_mode_ok (not_fresh_at done) F done)
     (prev ++ [ExternalCommonJob common vars])` by
    (mp_tac (Q.INST [`first` |-> `first`,`mid` |-> `mid`,`done` |-> `done`,`prev` |-> `prev`,
       `groups` |-> `[ExternalDefaults common entries specs off]`,
       `jobs` |-> `[ExternalCommonJob common vars]`] grouped_cut_shape) >>
     asm_simp_tac bool_ss [EVERY_DEF]) >>
  qabbrev_tac `pending = fb_label ::
    (FLAT (MAP FST rows) ++ (prior_labels ++ [common.ec_common_label]) ++ FLAT (MAP SND rows))` >>
  `ALL_DISTINCT pending /\ set pending SUBSET allowed /\
   (!k. MEM k pending ==> label_external done k) /\ set selectors UNION set pending = binds` by
    (fs[Abbr `pending`, Abbr `binds`, ALL_DISTINCT_APPEND, LIST_TO_SET_APPEND, UNION_SUBSET,
       MEM_APPEND, EXTENSION] >> conj_tac
     >- (gen_tac >> qpat_assum `!e. _ ==> e <> common.ec_common_label /\ _`
          (qspec_then `e` mp_tac) >> Cases_on `e = common.ec_common_label` >> fs[] >>
         tautLib.TAUT_TAC) >>
     conj_tac
     >- (gen_tac >> disch_tac >>
         qpat_assum `!k. label_external first k /\ _ ==> label_external done k` match_mp_tac >>
         qpat_assum `!k. _ ==> label_external first k` (qspec_then `k` mp_tac) >>
         qpat_assum `!e. _ ==> e <> common.ec_common_label /\ _` (qspec_then `k` mp_tac) >>
         qpat_assum `!e. MEM e selectors ==> ~MEM e (FLAT (MAP FST rows))` (qspec_then `k` mp_tac) >>
         qpat_assum `!e. _ ==> ~MEM e prior_labels` (qspec_then `k` mp_tac) >>
         Cases_on `k = fb_label` >> fs[] >> tautLib.TAUT_TAC) >>
     gen_tac >> tautLib.TAUT_TAC) >>
  `peak_region_with_scoped_extend_runs mods w allowed (set pending) done last /\ shape_state last` by
    (qpat_assum `!first prev prior_labels rows jobs. _`
       (qspecl_then [`done`,`prev ++ [ExternalCommonJob common vars]`,
        `prior_labels ++ [common.ec_common_label]`,`rows`,`later`] mp_tac) >>
     impl_tac
     >- (qpat_assum `ALL_DISTINCT pending` mp_tac >>
         qpat_assum `set pending SUBSET allowed` mp_tac >>
         qpat_assum `!k. MEM k pending ==> _` mp_tac >>
         asm_simp_tac bool_ss [Abbr `pending`, MEM, MEM_APPEND, ALL_DISTINCT,
           LIST_TO_SET, LIST_TO_SET_APPEND, INSERT_SUBSET, UNION_SUBSET, EMPTY_SUBSET,
           GSYM APPEND_ASSOC, APPEND] >>
         conj_tac >- (irule LIST_REL_APPEND_suff >> simp[]) >>
         conj_tac >- (qpat_assum `ALL_DISTINCT (fb_label::_)` mp_tac >>
                      simp_tac bool_ss [ALL_DISTINCT, GSYM APPEND_ASSOC, APPEND]) >>
         qpat_assum `jobs = _` (fn th =>
           qpat_assum `compile_external_jobs (prev ++ jobs) cut = _` (ACCEPT_TAC o SUBS [th]))) >>
     simp[Abbr `pending`, LIST_TO_SET_APPEND]) >>
  `peak_target_region_step w allowed binds first last` by
    (qpat_assum `set selectors UNION _ = binds` (SUBST1_TAC o SYM) >>
     irule peak_target_region_step_compose >> qexists_tac `done` >> conj_tac >>
     irule (el 4 (CONJUNCTS peak_target_region_step_rules))
     >- (qexistsl_tac [`allowed`,`set selectors`] >> simp[SUBSET_DEF]) >>
     qexistsl_tac [`allowed`,`set pending`] >> simp[SUBSET_DEF]) >>
  `peak_target_emit_step allowed first done` by fs[peak_target_region_step_def] >>
  asm_rewrite_tac[] >>
  mp_tac (SIMP_RULE bool_ss [] (Q.INST [`a` |-> `first`,`b` |-> `done`,`c` |-> `last`,
    `t` |-> `allowed`,`more` |-> `allowed`,`p` |-> `binds`,`binds` |-> `set pending`]
    peak_target_scoped_runs_after_plain_prefix)) >>
  RULE_ASSUM_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)) >> asm_simp_tac bool_ss []
QED

val grouped_rows = ``\groups rows.
  LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = ([k],[])
    | ExternalDefaults common entries specs off =>
        row = (MAP (\(_,k,_,_). k) entries,[common.ec_common_label])) groups rows``

val grouped_bodies = ``\mods w groups.
  EVERY (\g. case g of
      ExternalSingle sel pkg => ^scoped_grouped_job mods w (ExternalLegacyJob pkg) (FST pkg)
    | ExternalDefaults c entries specs off =>
        (!vars. ^scoped_grouped_job mods w (ExternalCommonJob c vars) c.ec_common_label) /\
        (!e ct st. MEM e (MAP (\(_,_,d). d) specs) /\ compile_state_ok st ==>
          peak_target_region_step w {} {} st (SND (compile_expr c.ec_env ct e st)))) groups``

val grouped_fallback = ``\mods w fb. case fb of
    NONE => T
  | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
    !st. compile_state_ok st /\ shape_state st ==>
      peak_region_with_scoped_extend_runs mods w {} {} st
        (SND (compile_fallback_body ce pay nr key trans view fbody rt st)) /\
      shape_state (SND (compile_fallback_body ce pay nr key trans view fbody rt st))``

Theorem runtime_grouped_reserved_entry_scoped:
  (!mid dispatch_end u. ^grouped_tail_contract groups) /\
  compile_state_ok s /\ shape_state s /\
  EVERY (external_group_shape_mode_ok F) groups /\ fallback_shape_mode_ok F fb /\
  ^grouped_rows groups rows /\ ^grouped_bodies mods w groups /\ ^grouped_fallback mods w fb /\
  labels = fb_label :: (FLAT (MAP FST rows) ++ FLAT (MAP SND rows)) /\
  ALL_DISTINCT labels /\ set labels SUBSET allowed /\
  (!l. MEM l labels ==> label_external s l) /\
  jump_label_ok fb_label /\ ~label_sfx "dispatch" fb_label /\
  compile_group_dispatch_linear groups fb_label s = (jobs,cut) /\
  compile_external_jobs jobs cut = ((),jobs_end) /\ new_block fb_label jobs_end = (v,fb_start) /\
  (case fb of NONE => compile_empty_revert | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
    compile_fallback_body ce pay nr key trans view fbody rt) fb_start = ((),last) ==>
  peak_region_with_scoped_extend_runs mods w allowed (set labels) s last /\ shape_state last
Proof
  simp_tac bool_ss [] >> strip_tac >> gvs[] >>
  `fb_label IN allowed` by (fs[SUBSET_DEF] >> metis_tac[MEM]) >>
  Cases_on `compile_linear_dispatch_prefix fb_label s` >>
  rename1 `compile_linear_dispatch_prefix fb_label s = (mid,b)` >>
  Cases_on `compile_external_groups mid groups b` >>
  rename1 `compile_external_groups mid groups b = (js,dispatch_end)` >>
  Cases_on `emit_inst JMP [Label fb_label] [] dispatch_end` >>
  rename1 `emit_inst JMP _ _ _ = (u',dcut)` >> Cases_on `u'` >>
  qpat_x_assum `compile_group_dispatch_linear _ _ _ = _` mp_tac >>
  asm_simp_tac bool_ss [compile_group_dispatch_linear_def, comp_bind_def,
    comp_ignore_bind_def, comp_return_def, LET_THM, pairTheory.ELIM_UNCURRY,
    pairTheory.FST, pairTheory.SND, pairTheory.PAIR_EQ] >> strip_tac >>
  `peak_target_region_step w allowed {} s b /\
   EVERY (\i. i.inst_opcode <> SETFMP) (added_insts s b)` by
    (qpat_assum `compile_linear_dispatch_prefix fb_label s = _` (fn th =>
       once_rewrite_tac [GSYM (REWRITE_CONV [th,pairTheory.SND]
         (pairSyntax.mk_snd (lhs (concl th))))]) >>
     simp[runtime_linear_dispatch_prefix_region, peak_runtime_entry_scaffold_no_setfmp]) >>
  `shape_state b /\ plain_operand (K T) b mid /\ s.cs_next_var <= b.cs_next_var` by
    (mp_tac (Q.SPEC `fb_label` (Q.INST [`static` |-> `F`,`VP` |-> `K T`]
         compile_linear_dispatch_prefix_shape_mode)) >>
     asm_simp_tac bool_ss [shape_mode_step_def] >>
     disch_then (qspecl_then [`s`,`mid`,`b`] mp_tac) >>
     asm_simp_tac bool_ss [shape_fresh_names_unrestricted, shape_mode_extends_def]) >>
  `compile_state_ok b /\ peak_target_emit_step allowed s b` by
    fs[peak_target_region_step_def, peak_target_emit_step_def] >>
  `!l. label_external s l ==> label_external b l` by
    metis_tac[SIMP_RULE bool_ss [NOT_IN_EMPTY]
      (Q.INST [`binds` |-> `{}:string set`] runtime_plain_region_label_external)] >>
  qmatch_goalsub_abbrev_tac `peak_target_region_step w allowed binds s last` >>
  `peak_region_with_scoped_extend_runs mods w allowed binds b last /\ shape_state last` by
    (qpat_assum `!mid dispatch_end first prev prior_labels rows jobs. _`
       (qspecl_then [`mid`,`dispatch_end`,`b`,`[]`,`[]`,`rows`,`jobs`] mp_tac) >>
     simp[Abbr `binds`, LIST_TO_SET] >> impl_tac >-
       (gen_tac >> disch_tac >>
        qpat_assum `!l. label_external s l ==> _` match_mp_tac >>
        qpat_assum `!l. _ ==> label_external s l` match_mp_tac >> simp[]) >>
     simp[]) >>
  `peak_target_region_step w allowed binds s last` by
    (irule peak_target_region_step_compose >> qexists_tac `b` >> simp[] >>
     irule (el 4 (CONJUNCTS peak_target_region_step_rules)) >>
     qexistsl_tac [`allowed`,`{}:string set`] >> simp[]) >>
  mp_tac (SIMP_RULE bool_ss [] (Q.INST [`a` |-> `s`,`b` |-> `b`,`c` |-> `last`,
    `t` |-> `allowed`,`more` |-> `allowed`,`p` |-> `binds`,`binds` |-> `binds`]
    peak_target_scoped_runs_after_plain_prefix)) >>
  RULE_ASSUM_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  asm_simp_tac bool_ss [] >> simp[Abbr `binds`]
QED

Theorem runtime_grouped_package_cut_scoped:
  (!allowed fb_label cut jobs_end v fb_start last mid dispatch_end u.
    ^grouped_tail_contract groups) /\
  EVERY (external_group_shape_mode_ok F) groups /\ fallback_shape_mode_ok F fb /\
  ^grouped_rows groups rows /\ ^grouped_bodies mods w groups /\ ^grouped_fallback mods w fb /\
  labels = FLAT (MAP FST rows) ++ FLAT (MAP SND rows) /\
  ALL_DISTINCT labels /\ EVERY (isPREFIX "fn_") labels /\
  compile_generate_grouped_runtime groups ints fb (initial_compile_state "__entry") = ((),fin) ==>
  ?last r. peak_region_with_scoped_extend_runs mods w (set labels) (set labels)
             (initial_compile_state "__entry") last /\
           shape_state last /\ compile_internal_fn_bodies ints last = (r,fin)
Proof
  CONV_TAC (REDEPTH_CONV BETA_CONV) >> strip_tac >>
  qabbrev_tac `start = initial_compile_state "__entry"` >>
  `compile_state_ok start` by
    (simp[Abbr `start`, compile_state_ok_def, initial_compile_state_def, bound_labels_def, DISJOINT_ALT] >>
     strip_tac >> drule runtime_future_label_prefix >> simp[]) >>
  Cases_on `fresh_label "fallback" start` >>
  rename1 `fresh_label "fallback" start = (fb_label,b)` >>
  Cases_on `compile_group_dispatch_linear groups fb_label b` >>
  rename1 `compile_group_dispatch_linear groups fb_label b = (jobs,cut)` >>
  Cases_on `compile_external_jobs jobs cut` >>
  rename1 `compile_external_jobs jobs cut = (x,jobs_end)` >> Cases_on `x` >>
  Cases_on `new_block fb_label jobs_end` >>
  rename1 `new_block fb_label jobs_end = (v,fb_start)` >>
  qabbrev_tac `action = case fb of NONE => compile_empty_revert
    | SOME (ce,pay,nr,key,tr,vw,fbody,rt) => compile_fallback_body ce pay nr key tr vw fbody rt` >>
  Cases_on `action fb_start` >> rename1 `action fb_start = (x,last)` >> Cases_on `x` >>
  Cases_on `compile_internal_fn_bodies ints last` >>
  rename1 `compile_internal_fn_bodies ints last = (outcome,tail)` >>
  `tail = fin` by
    (qpat_x_assum `compile_generate_grouped_runtime _ _ _ _ = _` mp_tac >>
     simp[compile_generate_grouped_runtime_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, LET_THM, pairTheory.ELIM_UNCURRY, Abbr `action`]) >>
  `compile_state_ok b /\ label_external b fb_label /\ peak_target_emit_step (set labels) start b /\
    fb_label IN compiler_labels_future start.cs_next_label` by
    (drule_all (Q.INST [`allowed` |-> `set labels`]
       (el 14 (CONJUNCTS peak_target_emit_step_rules))) >>
     disch_then (qspec_then `labels` mp_tac) >>
     simp[IN_DIFF, peak_target_emit_step_def]) >>
  drule_then (assume_tac o CONJUNCT1) compilerInstructionSuffixTheory.added_insts_fresh_label >>
  `shape_state b /\ start.cs_next_var = b.cs_next_var` by
    (qpat_x_assum `fresh_label "fallback" start = _`
       (strip_assume_tac o SIMP_RULE bool_ss [fresh_label_def, LET_THM, pairTheory.PAIR_EQ]) >>
     qpat_assum `(start with cs_next_label := _) = b` (SUBST1_TAC o SYM) >>
     conj_tac >- (irule loweringShapeRulesTheory.shape_state_same_code >> qexists_tac `start` >>
                   simp[Abbr `start`, shape_state_initial_compile_state]) >> simp[]) >>
  `jump_label_ok fb_label /\ ~label_sfx "dispatch" fb_label` by
    (drule_all emitHelperPropsTheory.fresh_label_produces_external >> strip_tac >>
     simp[jump_label_ok_def, compiler_label_def, emitHelperPropsTheory.fresh_label_output_in_future,
       label_sfx_def] >> rpt strip_tac >> drule emitHelperPropsTheory.fresh_label_output_inj >> simp[]) >>
  `!l. MEM l labels ==> label_external start l` by
    (rpt strip_tac >> simp_tac bool_ss [Abbr `start`] >> irule runtime_initial_external >>
     disj1_tac >> qpat_assum `EVERY _ labels`
       (match_mp_tac o REWRITE_RULE [EVERY_MEM]) >> first_assum ACCEPT_TAC) >>
  `!l. MEM l labels ==> label_external b l /\ l <> fb_label` by
    (drule_all_then strip_assume_tac emitHelperPropsTheory.fresh_label_produces_external >>
     `compiler_labels_future b.cs_next_label SUBSET compiler_labels_future start.cs_next_label` by
       (irule emitHelperPropsTheory.compiler_labels_future_antimono >> simp[]) >>
     gen_tac >> strip_tac >> qpat_assum `!l. MEM l labels ==> label_external start l`
       (qspec_then `l` (strip_assume_tac o REWRITE_RULE [label_external_def] o UNDISCH)) >>
     conj_tac >-
       (qpat_assum `bound_labels b = _` (fn th => asm_simp_tac bool_ss [label_external_def, th]) >>
        strip_tac >> qpat_assum `compiler_labels_future b.cs_next_label SUBSET _`
          (mp_tac o Q.SPEC `l` o REWRITE_RULE [SUBSET_DEF]) >> asm_simp_tac bool_ss []) >>
     strip_tac >> qpat_assum `l = fb_label` SUBST_ALL_TAC >>
     qpat_assum `fb_label IN compiler_labels_future start.cs_next_label` mp_tac >>
     asm_simp_tac bool_ss []) >>
  `peak_region_with_scoped_extend_runs mods w (fb_label INSERT set labels)
     (fb_label INSERT set labels) b last /\ shape_state last` by
    (qpat_x_assum `!allowed fb_label cut jobs_end v fb_start last. _`
       (qspecl_then [`fb_label INSERT set labels`,`fb_label`,`cut`,`jobs_end`,`v`,`fb_start`,`last`] assume_tac) >>
     mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) (Q.INST
       [`s` |-> `b`,`allowed` |-> `fb_label INSERT set labels`,`labels` |-> `fb_label::labels`]
       runtime_grouped_reserved_entry_scoped)) >>
     impl_tac >-
       (conj_tac >-
          (qpat_assum `Abbrev (action = _)` (fn eq =>
             qpat_assum `!mid dispatch_end first prev prior_labels rows jobs. _`
               (ACCEPT_TAC o REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] eq]))) >>
        asm_simp_tac bool_ss [Abbr `action`, ALL_DISTINCT, MEM, LIST_TO_SET, INSERT_SUBSET,
          SUBSET_DEF, IN_INSERT] >>
        `fb_label NOTIN set labels` by
          (strip_tac >> qpat_assum `!l. MEM l labels ==> label_external b l /\ l <> fb_label`
             (qspec_then `fb_label` (mp_tac o CONJUNCT2 o UNDISCH)) >>
           REWRITE_TAC [REFL_CLAUSE, NOT_CLAUSES, IMP_CLAUSES]) >>
        qpat_assum `labels = _` (SUBST1_TAC o SYM) >> conj_tac >- first_assum ACCEPT_TAC >>
        gen_tac >> strip_tac >- (gvs[]) >>
        qpat_assum `!l. MEM l labels ==> label_external b l /\ l <> fb_label`
          (qspec_then `l` (ACCEPT_TAC o CONJUNCT1 o UNDISCH))) >>
     simp_tac bool_ss [LIST_TO_SET]) >>
  `peak_target_region_step w (set labels) (set labels) start last` by
    (irule peak_target_region_step_fresh_label_scope >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`fb_label`,`b`,`"fallback"`] >> simp[]) >>
  `peak_region_with_scoped_extend_runs mods w (set labels) (set labels) start last` by
    (CONV_TAC (REDEPTH_CONV BETA_CONV) >>
     mp_tac (SIMP_RULE bool_ss [] (Q.INST [`a` |-> `start`,`b` |-> `b`,`c` |-> `last`,
      `t` |-> `set labels`,`p` |-> `set labels`,`more` |-> `fb_label INSERT set labels`,
      `binds` |-> `fb_label INSERT set labels`] peak_target_scoped_runs_after_plain_prefix)) >>
     impl_tac >-
       (conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
        conj_tac >- simp[] >> conj_tac >- simp[] >>
        conj_tac >- (conj_tac >> first_assum (ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV))) >>
        gen_tac >> Cases_on `lbl = fb_label` >>
        asm_simp_tac bool_ss [IN_INSERT] >> strip_tac >>
        qpat_assum `label_external b fb_label`
          (ACCEPT_TAC o CONJUNCT2 o REWRITE_RULE [label_external_def])) >>
     strip_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`last`,`outcome`] >>
  conj_tac >- (CONV_TAC (REDEPTH_CONV BETA_CONV) >>
    conj_tac >- asm_simp_tac bool_ss [] >>
    first_assum (ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV))) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `tail = fin` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC
QED

Theorem runtime_grouped_jobs_exit_names:
  shape_state s /\ k IN allowed /\
  es'.cs_next_var <= s.cs_next_var /\
  EVERY (external_job_shape_mode_ok (^outside es es') F s) jobs /\
  fallback_shape_mode_ok F fb /\
  emit_inst JMP [Label k] [] s = (u,cut) /\
  compile_external_jobs jobs cut = ((),jobs_end) /\ new_block k jobs_end = (v,fb_start) /\
  (case fb of NONE => compile_empty_revert | SOME (ce,pay,nr,key,tr,vw,fbody,rt) =>
    compile_fallback_body ce pay nr key tr vw fbody rt) fb_start = ((),last) ==>
  cs_extends s last /\ s.cs_next_var <= last.cs_next_var /\
  EVERY (shape_inst_names (^outside es es')) (added_insts s last)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  drule_all_then strip_assume_tac
    (BETA_RULE (Q.INST [`VP` |-> `^outside es es'`] runtime_grouped_closing_jump_shape)) >>
  drule compilerInstructionSuffixTheory.added_insts_emit_inst >> strip_tac >>
  `cs_extends s cut` by fs[exprLoweringPropsTheory.ci_mono_def] >>
  `state_insts cut = state_insts s ++ [mk_inst s.cs_next_id JMP [Label k] []]` by
    metis_tac[state_insts_cs_extends] >>
  `EVERY (external_job_shape_mode_ok (^outside es es') F cut) jobs` by
    (qpat_assum `EVERY (external_job_shape_mode_ok _ F s) jobs` mp_tac >>
     simp_tac bool_ss [EVERY_MEM] >> strip_tac >> gen_tac >> strip_tac >>
     rename1 `MEM job jobs` >> first_x_assum drule >>
     Cases_on `job` >> simp[external_job_shape_mode_ok_def, kwarg_vars_shape_mode_def,
       EVERY_MEM, pairTheory.FORALL_PROD, plain_operand_def, not_fresh_at_def,
       loweringShapeRulesTheory.opaque_out_snoc, mk_inst_def] >> tautLib.TAUT_TAC) >>
  `shape_fresh_names (^outside es es') cut` by
    (simp[shape_fresh_names_def] >> metis_tac[not_fresh_at_mono]) >>
  mp_tac (Q.INST [`s` |-> `cut`,`VP` |-> `^outside es es'`] grouped_jobs_shape) >>
  asm_simp_tac bool_ss [pairTheory.SND, shape_mode_extends_def] >> strip_tac >>
  `fb_start.cs_next_var = jobs_end.cs_next_var /\ shape_state fb_start /\
   cs_extends jobs_end fb_start /\ added_insts jobs_end fb_start = []` by
    metis_tac[shape_state_new_block, placeMemoryCodeLayoutTheory.new_block_next_var,
      exprLoweringPropsTheory.ci_mono_new_block, exprLoweringPropsTheory.ci_mono_def, compilerInstructionSuffixTheory.added_insts_new_block, pairTheory.SND] >>
  `shape_fresh_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v) fb_start` by
    (simp[shape_fresh_names_def] >> metis_tac[not_fresh_at_mono, arithmeticTheory.LESS_EQ_TRANS]) >>
  mp_tac (SIMP_RULE bool_ss [shape_mode_step_def]
     (Q.INST [`VP` |-> `^outside es es'`] runtime_fallback_action_shape)) >>
  asm_simp_tac bool_ss [] >> disch_then (qspecl_then [`fb_start`,`()`,`last`] mp_tac) >>
  asm_simp_tac bool_ss [shape_mode_extends_def] >> strip_tac >>
  `cs_extends cut fb_start /\ cs_extends fb_start last` by metis_tac[cs_extends_trans] >>
  `added_insts s last = added_insts s cut ++ added_insts cut jobs_end ++ added_insts fb_start last` by
    metis_tac[compilerInstructionSuffixTheory.added_insts_append, APPEND_ASSOC, APPEND_NIL, cs_extends_trans] >>
  conj_tac >- metis_tac[cs_extends_trans] >>
  simp[EVERY_APPEND, shape_inst_names_def, mk_inst_def] >> decide_tac
QED

Theorem runtime_grouped_single_prefix_scoped:
  compile_state_ok first /\ shape_state first /\ plain_operand (K T) first mid /\
  external_group_shape_mode_ok F (ExternalSingle (sel,k,tz) pkg) /\
  k IN allowed /\ label_external first k /\
  ^scoped_grouped_job mods w (ExternalLegacyJob pkg) (FST pkg) /\
  compile_external_groups mid [ExternalSingle (sel,k,tz) pkg] first = ([],done) ==>
  peak_region_with_scoped_extend_runs mods w allowed {k} first done /\
  shape_mode_extends (K T) F F jump_label_ok first done /\ shape_state done
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `shape_mode_extends (K T) F F jump_label_ok first done /\ shape_state done` by
    (mp_tac (Q.SPECL [`[ExternalSingle (sel,k,tz) pkg]`,`mid`]
       (Q.INST [`VP` |-> `K T`,`static` |-> `F`] compile_external_groups_shape_mode)) >>
     asm_simp_tac bool_ss [EVERY_DEF, shape_mode_step_def] >>
     disch_then (qspecl_then [`first`,`[]:external_job list`,`done`] mp_tac) >>
     asm_simp_tac bool_ss [shape_fresh_names_unrestricted]) >>
  asm_simp_tac bool_ss [] >> PairCases_on `pkg` >>
  `done = SND (compile_selector_case mid sel k
    (compile_external_fn_body (pkg1,pkg2,pkg3,pkg4,pkg5,pkg6,pkg7,pkg8,pkg9,pkg10)) first)` by
    (qpat_x_assum `compile_external_groups _ _ _ = _` mp_tac >>
     simp_tac bool_ss [compile_external_groups_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, LET_THM, pairTheory.ELIM_UNCURRY, pairTheory.PAIR_EQ] >> metis_tac[]) >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC (SIMP_RULE bool_ss [] runtime_region_selector_case_scoped) >>
  qpat_x_assum `external_group_shape_mode_ok F _`
    (strip_assume_tac o REWRITE_RULE [external_group_shape_mode_ok_def]) >>
  asm_simp_tac bool_ss [] >> conj_tac
  >- (gen_tac >> strip_tac >> MATCH_MP_TAC (SIMP_RULE bool_ss [] runtime_selector_package_scoped) >>
      fs[] >> metis_tac[]) >>
  simp[compile_external_fn_body_def] >>
  REWRITE_TAC [GSYM abiDecoderCountersTheory.abi_decoder_vars_mono_def] >>
  MATCH_MP_TAC abiDecoderCountersTheory.abi_decoder_vars_mono_ignore_bind >>
  simp[externalEntryChecksTheory.compile_entry_checks_vars_mono,
       externalEntryChecksTheory.compile_external_function_body_vars_mono]
QED

Triviality grouped_tail_with_single:
  (!sel pkg gs. ^grouped_tail_contract gs ==> ^grouped_tail_contract (ExternalSingle sel pkg::gs)) ==>
  ^grouped_tail_contract groups
Proof
  BETA_TAC >> strip_tac >> Induct_on `groups`
  >- (qpat_x_assum `!sel pkg gs. _` kall_tac >> rpt gen_tac >> Cases_on `rows` >>
      simp_tac bool_ss [compile_external_groups_def, comp_return_def, LIST_REL_def,
        EVERY_DEF, pairTheory.PAIR_EQ, MAP, FLAT, APPEND, APPEND_NIL] >> strip_tac >>
      qpat_assum `labels = _` SUBST_ALL_TAC >>
      qpat_assum `first = dispatch_end` (SUBST_ALL_TAC o SYM) >>
      qpat_assum `[] = jobs` (SUBST_ALL_TAC o SYM) >>
      match_mp_tac (SIMP_RULE bool_ss [] (Q.INST [`jobs` |-> `prev`,
        `k` |-> `fb_label`, `ls` |-> `prior_labels`] runtime_grouped_entry_scoped_empty)) >>
      RULE_ASSUM_TAC (CONV_RULE (REDEPTH_CONV ETA_CONV)) >> fs[MEM] >>
      conj_tac
      >- (gen_tac >> strip_tac >> qpat_assum `!lbl. _ ==> label_external first lbl` (qspec_then `l` mp_tac) >> fs[]) >>
      Cases_on `fb` >> fs[] >> PairCases_on `x` >> fs[]) >>
  Cases >> BETA_TAC
  >- (qpat_assum `!sel pkg gs. _` (qspecl_then [`p`,`p0`,`groups`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> disch_then (ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV))) >>
  match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) runtime_grouped_defaults_scoped_arm) >>
  first_assum (ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV))
QED

Triviality grouped_single_scope_compose:
  peak_region_with_scoped_extend_runs mods w allowed {k} first done /\
  peak_region_with_scoped_extend_runs mods w allowed pending done last /\
  first.cs_next_var <= done.cs_next_var /\ done.cs_next_var <= last.cs_next_var /\
  ^outside_code first done last ==>
  peak_region_with_scoped_extend_runs mods w allowed (k INSERT pending) first last
Proof
  simp_tac bool_ss [] >> strip_tac >>
  irule (SIMP_RULE bool_ss [] peak_target_region_step_compose_scoped_extend_runs) >>
  qexists_tac `done` >> asm_rewrite_tac[] >> conj_tac >>
  irule (el 4 (CONJUNCTS peak_target_region_step_rules))
  >- (qexistsl_tac [`allowed`,`{k}`] >> simp[]) >>
  qexistsl_tac [`allowed`,`pending`] >> simp[SUBSET_DEF]
QED

Triviality grouped_single_scope_compose_at_labels:
  peak_region_with_scoped_extend_runs mods w allowed {k} first cut /\
  peak_region_with_scoped_extend_runs mods w allowed (set (fb_label::rest)) cut last /\
  first.cs_next_var <= cut.cs_next_var /\ cut.cs_next_var <= last.cs_next_var /\
  (!es es'. first.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= cut.cs_next_var ==>
    EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
      (added_insts cut last)) ==>
  peak_region_with_scoped_extend_runs mods w allowed (set (fb_label::k::rest)) first last
Proof
  BETA_TAC >> strip_tac >>
  `k INSERT set (fb_label::rest) = set (fb_label::k::rest)` by
    (simp_tac bool_ss [LIST_TO_SET] >> MATCH_ACCEPT_TAC INSERT_COMM) >>
  mp_tac (Q.INST [`done` |-> `cut`, `pending` |-> `set (fb_label::rest)`]
    (BETA_RULE grouped_single_scope_compose)) >>
  asm_rewrite_tac[]
QED

Triviality grouped_single_split:
  compile_external_groups mid (ExternalSingle (sel,k,tz) pkg::gs) first =
    (jobs,dispatch_end) ==>
  ?done. compile_external_groups mid [ExternalSingle (sel,k,tz) pkg] first = ([],done) /\
         compile_external_groups mid gs done = (jobs,dispatch_end)
Proof
  Cases_on `pkg` >> simp[compile_external_groups_def, comp_bind_def,
    comp_ignore_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY]
QED

Triviality grouped_single_step:
  ^grouped_tail_contract groups ==> ^grouped_tail_contract (ExternalSingle (sel,k,tz) pkg::groups)
Proof
  simp_tac bool_ss [] >> strip_tac >> rpt gen_tac >>
  Cases_on `rows` >> simp_tac bool_ss [LIST_REL_def, EVERY_DEF, pairTheory.ELIM_UNCURRY] >>
  strip_tac >> gvs[] >> rename1 `LIST_REL _ groups rows` >>
  RULE_ASSUM_TAC (CONV_RULE (REDEPTH_CONV ETA_CONV)) >>
  qabbrev_tac `pending = fb_label :: (FLAT (MAP FST rows) ++ prior_labels ++ FLAT (MAP SND rows))` >>
  drule_then (qx_choose_then `done` strip_assume_tac) grouped_single_split >>
  `k IN allowed /\ fb_label IN allowed /\ label_external first k` by
    fs[Abbr `pending`, SUBSET_DEF] >>
  mp_tac (Q.INST [`pkg` |-> `pkg`,`k` |-> `k`,`done` |-> `done`,`first` |-> `first`]
    runtime_grouped_single_prefix_scoped) >> impl_tac >- fs[] >> strip_tac >>
  `compile_state_ok done /\ first.cs_next_var <= done.cs_next_var` by
    fs[peak_target_region_step_def, peak_target_emit_step_def, shape_mode_extends_def] >>
  `ALL_DISTINCT pending /\ set pending SUBSET allowed /\
    (!l. MEM l pending ==> label_external done l)` by
    (fs[Abbr `pending`, ALL_DISTINCT_APPEND, LIST_TO_SET_APPEND, UNION_SUBSET, MEM_APPEND] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     gen_tac >> disch_tac >>
     `l <> k /\ label_external first l` by
       (conj_tac >- (strip_tac >> gvs[]) >>
        qpat_assum `!x. _ ==> label_external first x` (qspec_then `l` match_mp_tac) >>
        pop_assum mp_tac >> tautLib.TAUT_TAC) >>
     mp_tac (Q.INST [`a` |-> `allowed`,`binds` |-> `{k}`,
       `s` |-> `first`,`t` |-> `done`] runtime_plain_region_label_external) >>
     asm_simp_tac bool_ss [IN_SING]) >>
  mp_tac (Q.INST [`groups` |-> `[ExternalSingle (sel,k,tz) pkg]`,
    `jobs` |-> `[]:external_job list`] grouped_cut_shape) >>
  asm_simp_tac bool_ss [EVERY_DEF, APPEND_NIL] >> strip_tac >>
  `plain_operand (not_fresh_at first) done mid` by fs[plain_operand_def] >>
  `peak_region_with_scoped_extend_runs mods w allowed (set pending) done last /\ shape_state last` by
    (qpat_assum `!first prev prior_labels rows jobs. _`
       (qspecl_then [`done`,`prev`,`prior_labels`,`rows`,`jobs`] mp_tac) >>
     impl_tac >- (CONV_TAC (REDEPTH_CONV ETA_CONV) >>
       fs[Abbr `pending`, pairTheory.ELIM_UNCURRY] >>
       rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp_tac bool_ss [Abbr `pending`, LIST_TO_SET, LIST_TO_SET_APPEND]) >>
  `done.cs_next_var <= last.cs_next_var /\ ^outside_code first done last` by
    (`!es es'. first.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= done.cs_next_var ==>
       done.cs_next_var <= last.cs_next_var /\
       EVERY (shape_inst_names (^outside es es')) (added_insts done last)` suffices_by
       (disch_then (fn th => conj_tac >- (mp_tac (Q.SPECL [`first`,`done`] th) >> simp[]) >>
         BETA_TAC >> rpt gen_tac >> strip_tac >>
         mp_tac (Q.SPECL [`es`,`es'`] th) >> simp[])) >>
     rpt gen_tac >> strip_tac >>
     mp_tac (CONV_RULE (REDEPTH_CONV ETA_CONV)
       (Q.INST [`p` |-> `first`,`q` |-> `done`,`cut` |-> `dispatch_end`]
         external_groups_scope_after_piece)) >>
     impl_tac >- (asm_simp_tac bool_ss [EVERY_MEM] >> rpt strip_tac >>
       irule grouped_job_shape_mono >> qexistsl_tac [`not_fresh_at first`,`first`] >>
       fs[EVERY_MEM]) >> strip_tac >>
     qpat_assum `!es es'. _ ==> EVERY _ (prev ++ jobs)` (qspecl_then [`es`,`es'`] mp_tac) >>
     impl_tac >- simp[] >> strip_tac >>
     `es'.cs_next_var <= dispatch_end.cs_next_var` by decide_tac >>
     mp_tac (CONV_RULE (REDEPTH_CONV ETA_CONV) (Q.INST [`s` |-> `dispatch_end`,
       `k` |-> `fb_label`, `jobs` |-> `prev ++ jobs`, `u` |-> `():unit`] runtime_grouped_jobs_exit_names)) >>
     impl_tac >- asm_simp_tac bool_ss [] >> strip_tac >>
     drule_all compilerInstructionSuffixTheory.added_insts_append >> fs[EVERY_APPEND] >> decide_tac) >>
  mp_tac (Q.INST [`cut` |-> `done`,
    `rest` |-> `FLAT (MAP FST rows) ++ prior_labels ++ FLAT (MAP SND rows)`]
    (BETA_RULE grouped_single_scope_compose_at_labels)) >>
  RULE_ASSUM_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  qpat_assum `Abbrev (pending = _)` (fn ab =>
    REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] ab)]) >>
  asm_simp_tac bool_ss [LIST_TO_SET, LIST_TO_SET_APPEND, INSERT_UNION_EQ, UNION_ASSOC]
QED

Theorem runtime_grouped_entry_scoped_tail:
  ^grouped_tail_statement
Proof
  mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) grouped_tail_with_single) >>
  impl_tac >- (qx_genl_tac [`selector`,`package`,`rest_groups`] >> PairCases_on `selector` >>
    ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (Q.INST
      [`sel` |-> `selector0`,`k` |-> `selector1`,`tz` |-> `selector2`,
       `pkg` |-> `package`,`groups` |-> `rest_groups`] grouped_single_step))) >>
  disch_then (qspecl_then [`first`,`prev`,`prior_labels`,`rows`,`labels`,`jobs`] mp_tac) >>
  simp_tac bool_ss []
QED
