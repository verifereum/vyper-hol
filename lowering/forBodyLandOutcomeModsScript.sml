(* First land the raw body with a uniform target-side suffix, then clean up
   the source scope. The module table is unchanged through both steps. *)
Theory forBodyLandOutcomeMods
Ancestors
  bodyForCleanupMods gasOutcomeIfSuffixMods gasOutcomeFullBindMods
  gasOutcomeFullMods bodyPtrDefs fragGasOriginPtr vyperStorageFootprint
  bodyFullForHandlers haltExitProj exprSimDefs
  vyperState vyperInterpreter list

Theorem for_body_handle_with_exit_frame:
  eb.scopes <> [] /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_stmts cx stmts) (eb,s,G,tn)
    (\H raw ef GG tt t. ?sc rest b. ef.scopes = sc::rest /\
      (case raw of INL _ => INL F | INR ex =>
        if ex = BreakException then INL T else
        if ex = ContinueException then INL F else INR ex) = INL b /\
      Q H b (ef with scopes := rest) GG tt t)
    (\H raw ef gt r.
      (!tail. stmt_exit_ptr (RetQ H) (ef with gas_obs := tail) raw gt r) /\
      halt_exit H cx ef raw r /\
      (ctx_has_dalloca ctx ==> !u. (r = Halt u \/ ?ir. r = IntRet ir u) ==>
                                      allocas_below_fmp u) /\
      ExitFrame gt r) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (finally (try (ignore_bind (eval_stmts cx stmts) (return F))
                  handle_loop_exception) pop_scope) (eb,s,G,tn)
    (\H out ef GG tt t. ?b. out = INL b /\ Q H b ef GG tt t)
    (\H out ef gt r. ?ex. out = INR ex /\
      (!tail. stmt_exit_ptr (RetQ H) (ef with gas_obs := tail) (INR ex) gt r) /\
      halt_exit H cx ef (INR ex) r /\
      (ctx_has_dalloca ctx ==> !u. (r = Halt u \/ ?ir. r = IntRet ir u) ==>
                                      allocas_below_fmp u) /\
      ExitFrame gt r)
Proof
  strip_tac >> drule_all for_body_cleanup_full_mods >>
  disch_then (mp_then (Pat `gas_outcome_full_mods _ _ _ _ _ _ _ _ _`) mp_tac
    gas_outcome_full_mods_post_mono) >> disch_then irule >>
  conj_tac >- (rpt gen_tac >> BETA_TAC >> strip_tac >>
    gvs[evaluation_state_accfupds,evaluation_state_fupdfupds] >>
    goal_assum (drule_at Any) >> simp[]) >>
  map_every qx_gen_tac [`H`,`out`,`ef`,`gt`,`r`] >> BETA_TAC >>
  disch_then (qx_choose_then `raw` (qx_choose_then `sc` strip_assume_tac)) >>
  `?ex. raw = INR ex /\ out = INR ex` by
    (qpat_assum `!tail. stmt_exit_ptr _ _ _ _ _` (qspec_then `[]` mp_tac) >>
     qpat_assum `out = _` SUBST1_TAC >> Cases_on `raw` >>
     simp[NoAsms,stmt_exit_ptr_def,oneline expr_exit_def] >>
     rename1 `INR ex` >> Cases_on `ex` >> simp[NoAsms] >>
     Cases_on `r` >> simp[NoAsms]) >>
  qexists_tac `ex` >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `raw = INR ex` SUBST_ALL_TAC >>
  drule_all for_full_exit_scopes_gas_obs >>
  disch_then (qspecl_then [`ef.scopes`,`ef.gas_obs`] mp_tac) >>
  `!tail. (ef with <|scopes := ef.scopes; gas_obs := tail|>) =
          ef with gas_obs := tail` by
    simp[NoAsms,evaluation_state_component_equality] >>
  simp[evaluation_state_fupdfupds,halt_exit_INR_type] >> metis_tac[]
QED

Theorem for_body_cleanup_with_exit_frame[local]:
  eb.scopes <> [] /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_stmts cx stmts) (eb,s,G,tn) Qraw
    (\H raw ef gt r.
      (!tail. stmt_exit_ptr (RetQ H) (ef with gas_obs := tail) raw gt r) /\
      halt_exit H cx ef raw r /\
      (ctx_has_dalloca ctx ==>
       !u. r = Halt u \/ (?ir. r = IntRet ir u) ==> allocas_below_fmp u) /\ ExitFrame gt r) /\
  (!H raw ef G1 tn1 t.
    valid_horizon cx st0 H ef.storage_trace /\ Qraw H raw ef G1 tn1 t ==>
    ?sc rest b. ef.scopes = sc::rest /\
      (case raw of INL () => INL F
         | INR ex => FST (handle_loop_exception ex ef)) = INL b /\
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
        (t,G1,tn1) [] (OK (if raw = INL () then jump_to incr t else t),G1,tn1) /\
      (ef with scopes := rest).gas_obs = [] /\
      ~(if raw = INL () then jump_to incr t else t).vs_halted /\
      (b ==> Done H (ef with scopes := rest) G1 tn1
               (if raw = INL () then jump_to incr t else t)) /\
      (~b ==> Again H (ef with scopes := rest) G1 tn1
                (if raw = INL () then jump_to incr t else t))) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (finally (try (ignore_bind (eval_stmts cx stmts) (return F))
                  handle_loop_exception) pop_scope) (eb,s,G,tn)
    (\H res ee G1 tn1 t. ee.gas_obs = [] /\ ~t.vs_halted /\
      ?b. res = INL b /\ (b ==> Done H ee G1 tn1 t) /\
                         (~b ==> Again H ee G1 tn1 t))
    (\H res ee gt r. ?ex. res = INR ex /\
      (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) (INR ex) gt r) /\
      halt_exit H cx ee (INR ex) r /\
      (ctx_has_dalloca ctx ==>
       !u. r = Halt u \/ (?ir. r = IntRet ir u) ==> allocas_below_fmp u) /\ ExitFrame gt r)
Proof
  strip_tac >>
  qmatch_goalsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ _ Rdone` >>
  qabbrev_tac `Q = \H b (ee:evaluation_state) GG tt u.
    ee.gas_obs = [] /\ ~u.vs_halted /\
    (b ==> Done H ee GG tt u) /\ (~b ==> Again H ee GG tt u)` >>
  irule gas_outcome_full_mods_post_mono >>
  qexistsl [`\H res ee GG tt u. ?b. res = INL b /\ Q H b ee GG tt u`,
            `Rdone`] >>
  conj_tac >- simp[Abbr `Q`,PULL_EXISTS] >>
  conj_tac >- simp[] >>
  qunabbrev_tac `Rdone` >> ho_match_mp_tac for_body_handle_with_exit_frame >>
  simp[] >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ Qraw Rraw` >>
  irule gas_outcome_full_mods_zero_suffix_mono >>
  qexistsl [`Qraw`, `Rraw`] >> simp[Abbr `Rraw`] >>
  rpt gen_tac >> strip_tac >>
  qexistsl [`if res = INL () then jump_to incr t else t`,`G1`,`tn1`] >>
  qx_gen_tac `H` >> disch_tac >>
  first_x_assum (qspec_then `H` (drule_then assume_tac)) >>
  qpat_assum `!H raw ef G1 tn1 t. _` drule_all >>
  strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`sc`,`rest`,`b`] >> asm_rewrite_tac[] >> conj_tac
  >- (Cases_on `res` >> fs[handle_loop_exception_def,return_def,raise_def] >>
      rename1 `INR ex` >> Cases_on `ex` >> fs[return_def,raise_def]) >>
  simp[Abbr `Q`]
QED

Theorem for_body_cleanup_from_raw_landing_mods_kept:
  eb.scopes <> [] /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_stmts cx stmts) (eb,s,G,tn) Qraw
    (\H raw ef gt r.
      (!tail. stmt_exit_ptr (RetQ H) (ef with gas_obs := tail) raw gt r) /\
      halt_exit H cx ef raw r /\
      (ctx_has_dalloca ctx ==>
       !u. r = Halt u \/ (?ir. r = IntRet ir u) ==> allocas_below_fmp u) /\ (!ir u. r = IntRet ir u ==>
        ctor_immutable_kept lo accs cenv cx s tn u (SND gt))) /\
  (!H raw ef G1 tn1 t.
    valid_horizon cx st0 H ef.storage_trace /\ Qraw H raw ef G1 tn1 t ==>
    ?sc rest b. ef.scopes = sc::rest /\
      (case raw of INL () => INL F
         | INR ex => FST (handle_loop_exception ex ef)) = INL b /\
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
        (t,G1,tn1) [] (OK (if raw = INL () then jump_to incr t else t),G1,tn1) /\
      (ef with scopes := rest).gas_obs = [] /\
      ~(if raw = INL () then jump_to incr t else t).vs_halted /\
      (b ==> Done H (ef with scopes := rest) G1 tn1
               (if raw = INL () then jump_to incr t else t)) /\
      (~b ==> Again H (ef with scopes := rest) G1 tn1
                (if raw = INL () then jump_to incr t else t))) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (finally (try (ignore_bind (eval_stmts cx stmts) (return F))
                  handle_loop_exception) pop_scope) (eb,s,G,tn)
    (\H res ee G1 tn1 t. ee.gas_obs = [] /\ ~t.vs_halted /\
      ?b. res = INL b /\ (b ==> Done H ee G1 tn1 t) /\
                         (~b ==> Again H ee G1 tn1 t))
    (\H res ee gt r. ?ex. res = INR ex /\
      (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) (INR ex) gt r) /\
      halt_exit H cx ee (INR ex) r /\
      (ctx_has_dalloca ctx ==>
       !u. r = Halt u \/ (?ir. r = IntRet ir u) ==> allocas_below_fmp u) /\ (!ir u. r = IntRet ir u ==>
        ctor_immutable_kept lo accs cenv cx s tn u (SND gt)))
Proof
  strip_tac >>
  ho_match_mp_tac for_body_cleanup_with_exit_frame >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem for_body_cleanup_from_raw_landing_mods:
  eb.scopes <> [] /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_stmts cx stmts) (eb,s,G,tn) Qraw
    (\H raw ef gt r.
      (!tail. stmt_exit_ptr (RetQ H) (ef with gas_obs := tail) raw gt r) /\
      halt_exit H cx ef raw r /\
      (ctx_has_dalloca ctx ==>
       !u. r = Halt u \/ (?ir. r = IntRet ir u) ==> allocas_below_fmp u)) /\
  (!H raw ef G1 tn1 t.
    valid_horizon cx st0 H ef.storage_trace /\ Qraw H raw ef G1 tn1 t ==>
    ?sc rest b. ef.scopes = sc::rest /\
      (case raw of INL () => INL F
         | INR ex => FST (handle_loop_exception ex ef)) = INL b /\
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
        (t,G1,tn1) [] (OK (if raw = INL () then jump_to incr t else t),G1,tn1) /\
      (ef with scopes := rest).gas_obs = [] /\
      ~(if raw = INL () then jump_to incr t else t).vs_halted /\
      (b ==> Done H (ef with scopes := rest) G1 tn1
               (if raw = INL () then jump_to incr t else t)) /\
      (~b ==> Again H (ef with scopes := rest) G1 tn1
                (if raw = INL () then jump_to incr t else t))) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (finally (try (ignore_bind (eval_stmts cx stmts) (return F))
                  handle_loop_exception) pop_scope) (eb,s,G,tn)
    (\H res ee G1 tn1 t. ee.gas_obs = [] /\ ~t.vs_halted /\
      ?b. res = INL b /\ (b ==> Done H ee G1 tn1 t) /\
                         (~b ==> Again H ee G1 tn1 t))
    (\H res ee gt r. ?ex. res = INR ex /\
      (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) (INR ex) gt r) /\
      halt_exit H cx ee (INR ex) r /\
      (ctx_has_dalloca ctx ==>
       !u. r = Halt u \/ (?ir. r = IntRet ir u) ==> allocas_below_fmp u))
Proof
  strip_tac >>
  mp_tac (Q.INST [`ExitFrame` |-> `\gt r. T`]
    for_body_cleanup_with_exit_frame) >>
  BETA_TAC >> simp[] >> disch_then ho_match_mp_tac >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
