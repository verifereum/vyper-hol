(* First land the raw body with a uniform target-side suffix, then clean up
   the source scope. The module table is unchanged through both steps. *)
Theory forBodyLandOutcomeMods
Ancestors
  bodyForCleanupMods gasOutcomeIfSuffixMods gasOutcomeFullBindMods
  gasOutcomeFullMods bodyPtrDefs fragGasOriginPtr vyperStorageFootprint
  vyperState vyperInterpreter list

Theorem for_body_cleanup_from_raw_landing_mods:
  eb.scopes <> [] /\
  gas_outcome_full_mods (DF,lo,explicit,ctx,func,PG) mods cx st0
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
      gas_origin_ptr_path (DF H,lo,explicit,ctx,func,PG)
        (t,G1,tn1) [] (OK (if raw = INL () then jump_to incr t else t),G1,tn1) /\
      (ef with scopes := rest).gas_obs = [] /\
      ~(if raw = INL () then jump_to incr t else t).vs_halted /\
      (b ==> Done H (ef with scopes := rest) G1 tn1
               (if raw = INL () then jump_to incr t else t)) /\
      (~b ==> Again H (ef with scopes := rest) G1 tn1
                (if raw = INL () then jump_to incr t else t))) ==>
  gas_outcome_full_mods (DF,lo,explicit,ctx,func,PG) mods cx st0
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
  qmatch_goalsub_abbrev_tac `gas_outcome_full_mods _ _ _ _ _ _ _ Rdone` >>
  qabbrev_tac `Q = \H b (ee:evaluation_state) GG tt u.
    ee.gas_obs = [] /\ ~u.vs_halted /\
    (b ==> Done H ee GG tt u) /\ (~b ==> Again H ee GG tt u)` >>
  irule gas_outcome_full_mods_post_mono >>
  qexistsl [`\H res ee GG tt u. ?b. res = INL b /\ Q H b ee GG tt u`,
            `Rdone`] >>
  conj_tac >- simp[Abbr `Q`,PULL_EXISTS] >>
  conj_tac >- simp[] >>
  qunabbrev_tac `Rdone` >> ho_match_mp_tac for_nonslot_body_handle_mods >> simp[] >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods _ _ _ _ _ _ Qraw Rraw` >>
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
