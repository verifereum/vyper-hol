Theory firstRepeatDeploy
Ancestors
  firstRepeatModuleBodies firstRepeatPackageStep firstRepeatFunction guardedLoweringRegions
  guardedScalarRegions firstRepeatStmtScope firstRepeatTargetScope loweringFirstRepeatFragments
  runtimePeakMemoryCode loweringShapeDefs loweringStateRelDefs ctorDeployEntryLabels
  externalEntryShape moduleLowering stmtLowering compileEnv emitHelper emitHelperProps
  context fragFuel fragExec venomInst venomWf list pred_set pair
Libs
  monadsyntax

val () = monadsyntax.enable_monadsyntax ();

fun guarded ths = rpt (FIRST [
  CHANGED_TAC (simp (ths @ [LET_THM, fragFuelTheory.comp_bind_return,
    guarded_basic_actions, guarded_emit_inst, guarded_emit_op_void])),
  conj_tac, gen_tac,
  match_mp_tac guarded_lowering_region_action_bind >> conj_tac,
  match_mp_tac guarded_lowering_region_action_ignore_bind >> conj_tac,
  COND_CASES_TAC, BasicProvers.TOP_CASE_TAC]);

Triviality guarded_deploy_tail:
  guarded_lowering_region_action
    (do (if nr then compile_nonreentrant_unlock key tr view else return ());
        compile_constructor_epilogue sz cap imm
     od) /\
  guarded_lowering_region_action (compile_simple_deploy sz cap)
Proof
  guarded [compile_constructor_epilogue_def, compile_simple_deploy_def, guarded_function_checks]
QED

Triviality guarded_ctor_imm:
  guarded_lowering_region_action
    (if cap > 0 then
       do region <- compile_fixed_region_with_id cap; return (SND region).buf_operand od
     else return (Lit 0w))
Proof
  COND_CASES_TAC >> simp[] >>
  match_mp_tac guarded_lowering_region_action_bind >>
  simp[guarded_fixed_region]
QED

Triviality guarded_ctor_prefix:
  guarded_lowering_region_action
    (do (if ~pay then
          do cv <- emit_op CALLVALUE []; no_value <- emit_op ISZERO [cv];
             emit_void ASSERT [no_value] od
         else return ());
        imm <- (if cap > 0 then
                do region <- compile_fixed_region_with_id cap; return (SND region).buf_operand od
                else return (Lit 0w));
        env <- compile_register_constructor_args
          (ce with ce_imm_alloca := (if cap > 0 then SOME imm else NONE)) args 0 data_size;
        (if nr then
           compile_nonreentrant_lock key tr (SND (SND (SND ce.ce_nonreentrant)))
         else return ());
        return (imm,env)
     od)
Proof
  Cases_on `ce.ce_nonreentrant` >>
  PairCases_on `r` >>
  guarded [guarded_ctor_imm, guarded_function_args, guarded_function_checks]
QED

Triviality package_ctor_body:
  compile_state_ok a /\ label_external a k /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  stmt_code a = ((),b) /\
  stmt_code = compile_stmts (env with ce_ctor_exit_label := SOME k) NoLoop NoneT stmts /\
  EVERY inst_shape_ok (state_insts b) ==>
  package_loop_step {k} {} a b
Proof
  strip_tac >> gvs[] >>
  drule_all (cj 2 shaped_compile_stmt_targets) >>
  simp[peak_stmt_targets_def] >> strip_tac >>
  `scoped_lowering_region_action {k} (compile_stmts (env with ce_ctor_exit_label := SOME k)
       NoLoop NoneT stmts)` by (irule scoped_compile_stmts >> simp[peak_stmt_targets_def]) >>
  mp_tac (Q.INST
    [`allowed` |-> `{k}`, `m` |-> `compile_stmts (env with ce_ctor_exit_label := SOME k) NoLoop NoneT stmts`]
    (INST_TYPE [alpha |-> ``:unit``] scoped_body_package_loop_step)) >>
  simp[label_external_def, DISJOINT_ALT] >>
  fs[package_loop_step_def, peak_emit_step_def, SUBSET_DEF, EVERY_MEM, label_external_def] >> metis_tac[]
QED

Triviality package_ctor_scope:
  compile_state_ok a /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  guarded_lowering_region_action (tail : unit compiler) /\
  code = (do k <- fresh_label "ctor_exit";
              compile_stmts (env with ce_ctor_exit_label := SOME k) NoLoop NoneT stmts;
              st <- comp_get;
              (if block_is_terminated st then comp_return () else emit_inst JMP [Label k] []);
              new_block k;
              tail
           od) /\ EVERY inst_shape_ok (state_insts (SND (code a))) ==>
  package_loop_step {} {} a (SND (code a))
Proof
  strip_tac >> gvs[comp_ignore_bind_def, comp_bind_def, comp_get_def, pairTheory.UNCURRY] >>
  Cases_on `fresh_label "ctor_exit" a` >> rename1 `fresh_label "ctor_exit" a = (k,b)` >>
  gvs[] >>
  drule_all (cj 14 peak_target_emit_step_rules) >> strip_tac >>
  `compile_state_ok b /\ bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = []` by
    (fs[peak_target_emit_step_def] >> gvs[fresh_label_def]) >>
  Cases_on `compile_stmts (env with ce_ctor_exit_label := SOME k) NoLoop NoneT stmts b` >>
  rename1 `compile_stmts _ _ _ _ b = (u,c)` >> Cases_on `u` >> gvs[] >>
  qabbrev_tac `d = SND ((if block_is_terminated c then comp_return () else emit_inst JMP [Label k] []) c)` >>
  qabbrev_tac `start = SND (new_block k d)` >>
  `cs_extends c d` by
    (simp[Abbr `d`] >> COND_CASES_TAC >>
     simp[comp_return_def, cs_extends_refl, emit_inst_labels]) >>
  `cs_extends d start` by
    (simp[Abbr `start`] >> Cases_on `new_block k d` >> metis_tac[cs_extends_new_block, SND]) >>
  `cs_extends start (SND (tail start))` by fs[guarded_lowering_region_action_def] >>
  `EVERY inst_shape_ok (state_insts c)` by
    metis_tac[cs_extends_trans, first_repeat_state_shape_prefix] >>
  `package_loop_step {k} {} b c` by (irule package_ctor_body >> simp[] >> metis_tac[]) >>
  `label_external c k` by metis_tac[package_loop_current_scope, NOT_IN_EMPTY] >>
  `package_loop_step {k} {} b d` by
    (simp[Abbr `d`] >> IF_CASES_TAC >> simp[comp_return_def] >>
     mp_tac (Q.INST [`allowed` |-> `{k}`, `targets` |-> `{k}`,
       `opc` |-> `JMP`, `ops` |-> `[Label k]`, `outs` |-> `[] : string list`,
       `a` |-> `b`, `b` |-> `c`, `binds` |-> `{} : string -> bool`]
       package_loop_step_append_emit) >>
     fs[label_external_def, DISJOINT_ALT, get_successors_def, mk_inst_def, venomStateTheory.get_label_def, is_terminator_def]) >>
  `label_external d k` by metis_tac[package_loop_current_scope, NOT_IN_EMPTY] >>
  `package_loop_step {k} {k} b (SND (tail start))` by
    (mp_tac (Q.INST [`a` |-> `b`, `b` |-> `d`, `binds` |-> `{} : string -> bool`,
      `allowed` |-> `{k}`, `m` |-> `tail`] (INST_TYPE [alpha |-> ``:unit``] package_scoped_body_after_block)) >>
     fs[guarded_scoped_action, label_external_def, DISJOINT_ALT, Abbr `start`]) >>
  mp_tac (Q.INST [`allowed` |-> `{} : string -> bool`, `binds` |-> `{k}`,
    `s` |-> `"ctor_exit"`, `mid` |-> `b`, `b` |-> `SND ((tail : unit compiler) (start : compile_state))`]
    package_loop_step_fresh) >> simp[]
QED

Triviality package_ctor_entry:
  compile_state_ok a /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  EVERY inst_shape_ok (state_insts
    (SND (compile_generate_deploy T sz cap args data_size [] ce stmts pay nr key tr a))) ==>
  package_loop_step {} {} a
    (SND (compile_generate_deploy T sz cap args data_size [] ce stmts pay nr key tr a))
Proof
  strip_tac >>
  qabbrev_tac `prelude =
    (do (if ~pay then
          do cv <- emit_op CALLVALUE []; no_value <- emit_op ISZERO [cv];
             emit_void ASSERT [no_value] od
         else return ());
        imm <- (if cap > 0 then
                do region <- compile_fixed_region_with_id cap; return (SND region).buf_operand od
                else return (Lit 0w));
        env <- compile_register_constructor_args
          (ce with ce_imm_alloca := (if cap > 0 then SOME imm else NONE)) args 0 data_size;
        (if nr then
           let (_,_,_,view) = ce.ce_nonreentrant in compile_nonreentrant_lock key tr view
         else return ());
        return (imm,env)
     od)` >>
  Cases_on `prelude a` >> PairCases_on `q` >>
  rename1 `prelude a = ((imm,env),b)` >>
  qabbrev_tac `tail = (do
    (if nr then let (_,_,_,view) = ce.ce_nonreentrant in
      compile_nonreentrant_unlock key tr view else return ());
    compile_constructor_epilogue sz cap imm od)` >>
  qabbrev_tac `scope = (do k <- fresh_label "ctor_exit";
     compile_stmts (env with ce_ctor_exit_label := SOME k) NoLoop NoneT stmts;
     st <- comp_get;
     (if block_is_terminated st then comp_return () else emit_inst JMP [Label k] []);
     new_block k;
     tail
   od)` >>
  `guarded_lowering_region_action prelude` by
    simp[Abbr `prelude`, LET_THM, pairTheory.ELIM_UNCURRY, guarded_ctor_prefix] >>
  `guarded_lowering_region_action tail` by
    (simp[Abbr `tail`] >> Cases_on `ce.ce_nonreentrant` >> PairCases_on `r` >>
     simp[guarded_deploy_tail]) >>
  `SND (compile_generate_deploy T sz cap args data_size [] ce stmts pay nr key tr a) =
    SND (scope b)` by
    (Cases_on `ce.ce_nonreentrant` >> PairCases_on `r` >>
     Cases_on `cap > 0` >> Cases_on `nr` >>
     qpat_x_assum `prelude a = _` mp_tac >>
     simp[Abbr `prelude`, Abbr `scope`, Abbr `tail`, compile_generate_deploy_def, LET_THM,
          compile_internal_fn_bodies_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
          pairTheory.UNCURRY] >> strip_tac >> gvs[]) >>
  `cs_extends b (SND (scope b))` by
    (simp[Abbr `scope`] >>
     qpat_assum `guarded_lowering_region_action tail`
       (assume_tac o cj 1 o REWRITE_RULE [guarded_lowering_region_action_def]) >>
     simp[comp_bind_def, comp_ignore_bind_def, comp_get_def, pairTheory.UNCURRY] >>
     qabbrev_tac `k = FST (fresh_label "ctor_exit" b)` >>
     qabbrev_tac `r = SND (fresh_label "ctor_exit" b)` >>
     qabbrev_tac `c = SND (compile_stmts (env with ce_ctor_exit_label := SOME k) NoLoop NoneT stmts r)` >>
     qabbrev_tac `mid = SND ((if block_is_terminated c then comp_return () else emit_inst JMP [Label k] []) c)` >>
     `cs_extends b r /\ cs_extends r c` by
       (simp[Abbr `r`, Abbr `c`, compile_stmt_labels] >>
        Cases_on `fresh_label "ctor_exit" b` >> metis_tac[cs_extends_fresh_label, SND]) >>
     `cs_extends c mid` by
       (simp[Abbr `mid`] >> Cases_on `block_is_terminated c` >>
        simp[comp_return_def, cs_extends_refl, emit_inst_labels]) >>
     Cases_on `new_block k mid` >>
     simp[] >> metis_tac[cs_extends_new_block, cs_extends_trans]) >>
  `EVERY inst_shape_ok (state_insts b)` by metis_tac[first_repeat_state_shape_prefix] >>
  `package_loop_step {} {} a a` by simp[package_loop_step_refl] >>
  `package_loop_step {} {} a b /\
    bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = []` by
    (mp_tac (Q.INST [`b` |-> `a`, `a` |-> `a`,
       `allowed` |-> `{} : string -> bool`, `binds` |-> `{} : string -> bool`,
       `m` |-> `prelude`] (INST_TYPE [alpha |-> ``:operand # compile_env``]
         package_loop_step_append_guarded)) >> simp[]) >>
  `package_loop_step {} {} b (SND (scope b))` by
    (match_mp_tac (Q.INST [`tail` |-> `tail`, `env` |-> `env`, `stmts` |-> `stmts`] package_ctor_scope) >>
     fs[package_loop_step_def, Abbr `scope`]) >>
  qpat_assum `SND (compile_generate_deploy _ _ _ _ _ _ _ _ _ _ _ _ _) = _`
    (PURE_ONCE_REWRITE_TAC o single) >>
  mp_tac (Q.INST [`left` |-> `{} : string -> bool`, `right` |-> `{} : string -> bool`,
    `left_binds` |-> `{} : string -> bool`, `right_binds` |-> `{} : string -> bool`,
    `c` |-> `SND ((scope : unit compiler) (b : compile_state))`] package_loop_step_compose) >>
  simp[]
QED

Theorem package_generate_deploy:
  compile_state_ok a /\
  bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
  ALL_DISTINCT (MAP FST ints) /\
  EVERY (\p. (FST (SND p)).ce_ctor_exit_label = NONE) ints /\
  (!k. MEM k (MAP FST ints) ==> label_external a k) /\
  EVERY inst_shape_ok (state_insts
    (SND (compile_generate_deploy has sz cap args data_size ints ce stmts pay nr key tr a))) ==>
  package_loop_step {} (set (MAP FST ints)) a
    (SND (compile_generate_deploy has sz cap args data_size ints ce stmts pay nr key tr a))
Proof
  reverse (Cases_on `has`)
  >- (simp[compile_generate_deploy_def, comp_ignore_bind_def, comp_bind_def,
           comp_return_def, pairTheory.UNCURRY] >> strip_tac >>
      `package_loop_step {} {} a (SND (compile_simple_deploy sz cap a))` by
        (irule scoped_body_package_loop_step >>
         simp[guarded_scoped_action, guarded_deploy_tail]) >>
      irule package_loop_step_mono >> simp[] >> first_assum (irule_at Any) >> simp[]) >>
  simp[Once compile_deploy_internal_suffix] >> strip_tac >>
  qabbrev_tac `mid = SND (compile_generate_deploy T sz cap args data_size [] ce stmts pay nr key tr a)` >>
  `cs_extends mid (SND (compile_internal_fn_bodies ints mid))` by
    (mp_tac (Q.SPECL [`ints`, `K T : string -> bool`] compile_internal_fn_bodies_labels) >>
     simp[EVERY_MEM]) >>
  `EVERY inst_shape_ok (state_insts mid)` by metis_tac[first_repeat_state_shape_prefix] >>
  `package_loop_step {} {} a mid` by (simp[Abbr `mid`] >> match_mp_tac package_ctor_entry >> simp[]) >>
  PURE_ONCE_REWRITE_TAC [compile_deploy_internal_suffix] >>
  qpat_assum `Abbrev (mid = _)`
    (PURE_ONCE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  mp_tac (Q.SPECL [`ints`,`a`,`mid`,`{} : string -> bool`,`{} : string -> bool`]
    package_internal_function_bodies) >> simp[]
QED
