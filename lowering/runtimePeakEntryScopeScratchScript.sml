Theory runtimePeakEntryScopeScratch
Ancestors
  runtimePeakMemoryPackage runtimePeakMemoryStmt runtimePeakMemoryCode
  loweringShapeDefs loweringShapeProps moduleLowering stmtLowering
  compileEnv emitHelper venomInst list pred_set supportedExprTraverse
  loweringStateRelDefs

val outside = ``\es es' v. not_fresh_at es v \/ ~not_fresh_at es' v``

val outside_code = ``\start cut finish.
  !es es'. start.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= cut.cs_next_var ==>
    EVERY (shape_inst_names (^outside es es')) (added_insts cut finish)``

val region = ``\track window allowed binds first last.
  if track then peak_region_with_scoped_extend_runs window allowed binds first last
  else peak_target_region_step window allowed binds first last``

val body_seam = ``\w targets start body_end.
  shape_state body_end /\ start.cs_next_var <= body_end.cs_next_var /\
  peak_region_with_scoped_extend_runs w targets {} start body_end``

Theorem runtime_entry_region_compose_scope_text:
  ^region track w t p a b /\ ^region track w t p b c /\
  (* Only use this name premise at a run-bearing cut. Attach a kwarg
     bind or dispatch prefix with peak_target_scoped_runs_after_plain_prefix. *)
  (track ==> a.cs_next_var <= b.cs_next_var /\ b.cs_next_var <= c.cs_next_var /\
    ^outside_code a b c) ==>
  ^region track w t p a c
Proof
  cheat
QED

Theorem runtime_entry_plain_scope_text:
  peak_target_region_step w t p b c /\ EVERY (\i. i.inst_opcode <> SETFMP) (added_insts b c) ==>
  ^region track w t p b c
Proof
  cheat
QED

Theorem runtime_entry_case_seam_text:
  (case stmt of
     For id fty (Array arr) bound ss => T
   | For id fty (Range lo hi) bound ss => T
   | If cond yes no => T
   | _ => F) /\
  compile_stmt ce lc ty stmt a = (u,b) /\
  ^body_seam w targets a b /\
  ^region T w targets {} b c /\ b.cs_next_var <= c.cs_next_var /\ ^outside_code a b c ==>
  ^region T w targets {} a c
Proof
  cheat
QED

Theorem runtime_entry_operands_scope_text:
  es'.cs_next_var <= b.cs_next_var /\
  shape_state b /\
  cenv_shape_mode_ok (^outside es es') F b ce /\
  EVERY (plain_operand (^outside es es') b) carried ==>
  shape_fresh_names (^outside es es') b /\
  cenv_shape_mode_ok (^outside es es') F b ce /\
  EVERY (plain_operand (^outside es es') b) carried
Proof
  cheat
QED

Theorem runtime_entry_epilogue_scope_text:
  shape_state b /\ es'.cs_next_var <= b.cs_next_var /\
  EVERY (plain_operand (^outside es es') b) carried /\
  shape_mode_step (^outside es es') F F compiler_label
    (\st. EVERY (plain_operand (^outside es es') st) carried) epilogue (\u st. T) /\
  epilogue b = (u,c) ==>
  b.cs_next_var <= c.cs_next_var /\
  EVERY (shape_inst_names (^outside es es')) (added_insts b c)
Proof
  cheat
QED

Theorem runtime_entry_control_suffix_scope_text:
  shape_state b /\ es'.cs_next_var <= b.cs_next_var /\
  plain_operand (^outside es es') b ret_pc /\ jump_label_ok target ==>
  EVERY (shape_inst_names (^outside es es'))
    (added_insts b (SND (emit_inst RET [ret_pc] [] b))) /\
  EVERY (shape_inst_names (^outside es es'))
    (added_insts b (SND (emit_jmp_if_not_terminated target b))) /\
  EVERY (shape_inst_names (^outside es es'))
    (added_insts b (SND
      ((if block_is_terminated b then comp_return ()
        else comp_ignore_bind
          (if nr then compile_nonreentrant_unlock key transient view else comp_return ())
          (emit_inst (case ret_ty of NONE => STOP | SOME _ => INVALID) [] [])) b)))
Proof
  cheat
QED

val job_seam = ``\es es' st job lbl.
  external_job_shape_mode_ok (^outside es es') F st job /\
  (case job of
     ExternalLegacyJob (k,ce,args,cds,pay,nr,key,trans,view,fbody,rt) => k = lbl
   | ExternalCommonJob common vars => common.ec_common_label = lbl)``

Theorem runtime_entry_deferred_job_scope_text:
  es'.cs_next_var <= st.cs_next_var /\
  LIST_REL (^job_seam es es' st) jobs labels /\
  MEM (ExternalCommonJob common vars) jobs ==>
  shape_fresh_names (^outside es es') st /\
  kwarg_vars_shape_mode (^outside es es') F st vars
Proof
  cheat
QED

Theorem runtime_entry_deferred_list_scope_text:
  e.cs_next_var <= cut.cs_next_var /\
  cs_extends e cut /\ ^outside_code a e cut /\
  LIST_REL (\job lbl. !es es'. a.cs_next_var <= es.cs_next_var /\
    es'.cs_next_var <= e.cs_next_var ==> ^job_seam es es' cut job lbl) jobs labels /\
  compile_external_jobs jobs cut = (u,fin) /\
  shape_state cut /\ compile_state_ok cut ==>
  cut.cs_next_var <= fin.cs_next_var /\ ^outside_code a e fin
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
  cheat
QED

val scoped_grouped_job = ``\w job lbl. case job of
    ExternalLegacyJob (k,ce,args,cds,pay,nr,key,trans,view,fbody,rt) =>
      k = lbl /\ (!st. compile_state_ok st ==>
        peak_region_with_scoped_extend_runs w {} {} st
          (SND (compile_external_function_body ce args nr key trans view fbody rt st)))
  | ExternalCommonJob c vars =>
      c.ec_common_label = lbl /\
      (!st. compile_state_ok st /\ kwarg_vars_shape_mode (K T) F st vars ==>
        peak_region_with_scoped_extend_runs w {} {} st
          (SND (compile_common_function_body c.ec_env c.ec_pos_args vars
            c.ec_nonreentrant c.ec_nkey c.ec_transient c.ec_view c.ec_body c.ec_return st)))``

Triviality grouped_open_job:
  compile_state_ok s /\ k IN a /\ label_external s k /\
  (!t. compile_state_ok t /\ t = SND (new_block k s) ==>
    peak_region_with_scoped_extend_runs w {} {} t (SND (action t))) ==>
  peak_region_with_scoped_extend_runs w a {k} s
    (SND (action (SND (new_block k s))))
Proof
  strip_tac >> Cases_on `new_block k s` >> rename1 `new_block k s = (old,t)` >>
  `compile_state_ok t` by metis_tac[emitHelperPropsTheory.compile_state_ok_new_block, pairTheory.SND] >>
  `peak_region_with_scoped_extend_runs w {} {} t (SND (action t))` by
    (qpat_assum `!t. compile_state_ok t /\ _ ==> _` (qspec_then `t` mp_tac) >>
     asm_simp_tac bool_ss [pairTheory.SND]) >>
  mp_tac (Q.INST [`u` |-> `old`, `fin` |-> `SND (action t)`] runtime_scoped_open_block) >>
  asm_simp_tac bool_ss [pairTheory.SND]
QED

Theorem runtime_deferred_job_scoped:
  compile_state_ok s /\ k IN a /\ label_external s k /\
  external_job_shape_mode_ok (K T) F s job /\ ^scoped_grouped_job w job k ==>
  peak_region_with_scoped_extend_runs w a {k} s (SND (compile_external_jobs [job] s))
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
     qpat_assum `!st. compile_state_ok st /\ kwarg_vars_shape_mode _ _ _ _ ==> _`
       (qspec_then `SND (new_block c.ec_common_label s)` mp_tac) >>
     fs[kwarg_vars_shape_mode_def, pairTheory.FORALL_PROD, plain_operand_def,
       new_block_def, state_insts_def, all_blocks_def, not_fresh_at_def]) >>
  simp_tac bool_ss []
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
    LIST_REL (^scoped_grouped_job w) jobs ls ==>
    peak_region_with_scoped_extend_runs w allowed (set ls) s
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
  `peak_region_with_scoped_extend_runs w allowed {k} s next` by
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
    (rpt strip_tac >> `label_external s l /\ l <> k` by metis_tac[MEM] >>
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
  `peak_region_with_scoped_extend_runs w allowed (set ls) next fin` by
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
  `peak_region_with_scoped_extend_runs w allowed (k INSERT set ls) s next` by
    (irule peak_target_region_mono_scoped_runs >>
     qexistsl_tac [`allowed`,`{k}`] >> fs[]) >>
  `peak_region_with_scoped_extend_runs w allowed (k INSERT set ls) next fin` by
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
  LIST_REL (^scoped_grouped_job w) jobs ls /\ fallback_shape_mode_ok F fb /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,tr,vw,fbody,rt) =>
    !t. compile_state_ok t ==> peak_region_with_scoped_extend_runs w {} {} t
      (SND (compile_fallback_body ce pay nr key tr vw fbody rt t))) /\
  emit_inst JMP [Label k] [] s = (u,cut) /\
  compile_external_jobs jobs cut = ((),jobs_end) /\ new_block k jobs_end = (v,fb_start) /\
  (case fb of NONE => compile_empty_revert | SOME (ce,pay,nr,key,tr,vw,fbody,rt) =>
    compile_fallback_body ce pay nr key tr vw fbody rt) fb_start = ((),last) ==>
  peak_region_with_scoped_extend_runs w allowed (set (k::ls)) s last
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
  `peak_region_with_scoped_extend_runs w allowed (set ls) cut jobs_end` by
    (mp_tac (Q.SPECL [`jobs`,`ls`,`cut`] (Q.INST [`origin` |-> `s`] runtime_deferred_jobs_scoped)) >>
     impl_tac >- fs[] >> fs[]) >>
  `shape_state jobs_end /\ cut.cs_next_var <= jobs_end.cs_next_var` by
    (mp_tac (Q.INST [`s` |-> `cut`,`VP` |-> `K T`] grouped_jobs_shape) >>
     asm_simp_tac (srw_ss()) [shape_mode_extends_def]) >>
  `peak_region_with_scoped_extend_runs w allowed (k INSERT set ls) cut last` by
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
  `peak_region_with_scoped_extend_runs w allowed {} s cut` by
    (mp_tac (Q.INST [`window` |-> `w`, `allowed` |-> `allowed`,
       `binds` |-> `{}:string set`, `st` |-> `s`, `st'` |-> `cut`]
       peak_target_region_step_no_restore_scoped_runs) >>
     RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> asm_simp_tac bool_ss []) >>
  `peak_region_with_scoped_extend_runs w allowed (k INSERT set ls) s cut` by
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
Theorem runtime_grouped_entry_scoped_tail:
  compile_state_ok first /\ shape_state first /\ plain_operand (K T) first mid /\
  EVERY (external_group_shape_mode_ok F) groups /\ fallback_shape_mode_ok F fb /\
  EVERY (external_job_shape_mode_ok (\v. not_fresh_at first v) F first) prev /\
  LIST_REL (^scoped_grouped_job w) prev prior_labels /\
  LIST_REL (\g row. case g of
      ExternalSingle (_,k,_) pkg => row = ([k],[])
    | ExternalDefaults common entries specs off =>
        row = (MAP (\(_,k,_,_). k) entries,[common.ec_common_label])) groups rows /\
  labels = fb_label :: (FLAT (MAP FST rows) ++ prior_labels ++ FLAT (MAP SND rows)) /\
  ALL_DISTINCT labels /\ set labels SUBSET allowed /\
  (!lbl. MEM lbl labels ==> label_external first lbl) /\
  EVERY (\g. case g of
      ExternalSingle sel pkg => ^scoped_grouped_job w (ExternalLegacyJob pkg) (FST pkg)
    | ExternalDefaults c entries specs off =>
        (!vars. ^scoped_grouped_job w (ExternalCommonJob c vars) c.ec_common_label) /\
        (!e ct st. MEM e (MAP (\(_,_,d). d) specs) /\ compile_state_ok st ==>
          peak_target_region_step w {} {} st (SND (compile_expr c.ec_env ct e st)))) groups /\
  (case fb of NONE => T | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
    !st. compile_state_ok st ==> peak_region_with_scoped_extend_runs w {} {} st
      (SND (compile_fallback_body ce pay nr key trans view fbody rt st))) /\
  compile_external_groups mid groups first = (jobs,dispatch_end) /\
  emit_inst JMP [Label fb_label] [] dispatch_end = (u,cut) /\
  compile_external_jobs (prev ++ jobs) cut = ((),jobs_end) /\
  new_block fb_label jobs_end = (v,fb_start) /\
  (case fb of NONE => compile_empty_revert | SOME (ce,pay,nr,key,trans,view,fbody,rt) =>
    compile_fallback_body ce pay nr key trans view fbody rt) fb_start = ((),last) ==>
  peak_region_with_scoped_extend_runs w allowed (set labels) first last
Proof
  cheat
QED
