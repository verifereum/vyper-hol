(* Scope cleanup for full outcomes over linked module tables. *)
Theory bodyForCleanupMods
Ancestors
  bodyFullForHandlers gasOutcomeFullMods gasOutcomeFullBindMods gasExemptCertMods
  gasSummary gasStorage fragGasOriginPtr fragGasOrigin createSizeExit staticWriteExit haltExitProj
  bodyPtrDefs exprSimDefs stmtSimForArrayLoop vyperState vyperInterpreter vyperEvalPreservesScopes
  vyperStorageFootprint
Libs monadsyntax
val _ = (Parse.hide "body"; Parse.hide "finish");


Theorem loop_body_cleanup_exempt_cert_mods:
  gas_exempt_cert_mods memory mods (ctx,func)
    (ignore_bind (body : evaluation_state -> unit evaluation_result) (return ()))
    (es,s) marks (err,ee) (leaf,finish) /\ ee.scopes = sc :: rest ==>
  gas_exempt_cert_mods memory mods (ctx,func)
    (ignore_bind
      (finally (try (do body; return F od) handle_loop_exception) pop_scope)
      (return ()))
    (es,s) marks (err,ee with scopes := rest) (leaf,finish)
Proof
  strip_tac >>
  rewrite_tac[ignore_bind_finally_unit, ignore_bind_try_unit,
              ignore_bind_return_twice] >>
  irule gas_exempt_cert_mods_cleanup >> qexists_tac `ee` >>
  conj_tac >- simp[pop_scope_def, return_def] >>
  irule gas_exempt_cert_mods_handler >> qexists_tac `ee` >>
  simp[handle_loop_exception_def, ignore_bind_def, bind_def, raise_def]
QED

Theorem for_body_cleanup_full_mods:
  es.scopes <> [] /\
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_stmts cx body) (es,s,G,tn) Q R ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (finally (try (do eval_stmts cx body; return F od)
      handle_loop_exception) pop_scope) (es,s,G,tn)
    (\H res' ee G tn t. ?res sc.
       res' = (case res of INL _ => INL F | INR ex =>
         if ex = BreakException then INL T else
         if ex = ContinueException then INL F else INR ex) /\
       Q H res (ee with scopes := sc::ee.scopes) G tn t)
    (\H res' ee gt r. ?res sc.
       res' = (case res of INL _ => INL F | INR ex =>
         if ex = BreakException then INL T else
         if ex = ContinueException then INL F else INR ex) /\
       R H res (ee with scopes := sc::ee.scopes) gt r)
Proof
  rewrite_tac[gas_outcome_full_mods_def] >> strip_tac >> qexists_tac `marks`
  >~ [`gas_bad_storage_at _ _ _ _ _ _`]
  >- (disj1_tac >> metis_tac[array_body_cleanup_bad])
  >- suspend "ordinary" >> suspend "exempt"
QED

Resume for_body_cleanup_full_mods[exempt]:
  drule gas_exempt_cert_execution_mods >> strip_tac >>
  qpat_x_assum `!tail. _` (qspec_then `[]` mp_tac) >>
  simp[ignore_bind_def, bind_def, return_def, AllCaseEqs()] >>
  strip_tac >> drule eval_stmts_preserves_scopes_len >> simp[] >> strip_tac >>
  Cases_on `ee.scopes` >> gvs[] >> rename1 `ee.scopes = sc :: rest` >>
  disj2_tac >> disj2_tac >>
  qexistsl_tac [`err`, `ee with scopes := rest`, `leaf`, `leaf_pg`,
                `leaf_g`, `leaf_tn`, `finish`] >>
  pure_rewrite_tac[GSYM ignore_bind_def] >>
  conj_tac >- (irule loop_body_cleanup_exempt_cert_mods >>
      goal_assum (drule_at Any) >> simp[]) >>
  qexists_tac `H` >> simp[]
QED

Resume for_body_cleanup_full_mods[ordinary]:
  qpat_assum `!tail. _` (qspec_then `[]` assume_tac) >>
  drule eval_stmts_preserves_scopes_len >> simp[] >> strip_tac >>
  Cases_on `ee.scopes` >> gvs[] >> rename1 `ee.scopes = sc :: rest` >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace)
     ee.storage_trace` by fs[storage_trace_domain_def] >>
  `gas_marked_exec T (ctx,func) (eval_stmts cx body)
     (es,s) marks res ee r` by
    (rewrite_tac[gas_marked_exec_def] >>
     metis_tac[gas_origin_ptr_path_projections, gas_origin_path_erase]) >>
  drule_all loop_body_cleanup_exec >> strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_marked_exec T _ _ _ _ mapped _ _` >>
  disj2_tac >> disj1_tac >>
  qexistsl_tac [`mapped`, `ee with scopes := rest`, `r`, `G'`, `tn'`] >>
  conj_tac >- fs[gas_marked_exec_def] >>
  simp[] >> rpt strip_tac >>
  `ee with <|scopes := sc :: rest; gas_obs := []|> =
   ee with gas_obs := []` by simp[evaluation_state_component_equality] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _ /\ _`
    (qspec_then `H` (drule_then strip_assume_tac)) >>
  simp[Abbr `mapped`]
  >- (disj1_tac >> qexistsl_tac [`res`, `sc`] >> fs[]) >>
  disj2_tac >> simp[] >> conj_tac
  >- (simp[create_size_exit_ok_def] >> strip_tac >>
      qpat_assum `create_size_exit_ok _ _ _`
        (mp_tac o REWRITE_RULE [create_size_exit_ok_def]) >>
      simp[] >> disch_then SUBST1_TAC >> simp[]) >>
  conj_tac
  >- (strip_tac >> simp[] >>
      rw[static_write_result_ok_def] >>
      qpat_assum `MEM func ctx.ctx_functions ==> _ /\ _`
        (drule_then (mp_tac o REWRITE_RULE [static_write_result_ok_def] o CONJUNCT1)) >>
      simp[] >> disch_then (drule_then SUBST1_TAC) >> simp[]) >>
  qexistsl_tac [`res`, `sc`] >> fs[]
QED

Finalise for_body_cleanup_full_mods

Theorem for_nonslot_body_handle_mods:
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
                                      allocas_below_fmp u)) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (finally (try (do eval_stmts cx stmts; return F od)
      handle_loop_exception) pop_scope) (eb,s,G,tn)
    (\H out ef GG tt t. ?b. out = INL b /\ Q H b ef GG tt t)
    (\H out ef gt r. ?ex. out = INR ex /\
      (!tail. stmt_exit_ptr (RetQ H) (ef with gas_obs := tail) (INR ex) gt r) /\
      halt_exit H cx ef (INR ex) r /\
      (ctx_has_dalloca ctx ==> !u. (r = Halt u \/ ?ir. r = IntRet ir u) ==>
                                      allocas_below_fmp u))
Proof
  strip_tac >> drule_all for_body_cleanup_full_mods >>
  disch_then (mp_then (Pat `gas_outcome_full_mods _ _ _ _ _ _ _ _ _`) mp_tac
    gas_outcome_full_mods_post_mono) >> disch_then irule >>
  conj_tac >- (rpt gen_tac >> BETA_TAC >> strip_tac >>
    gvs[evaluation_state_accfupds, evaluation_state_fupdfupds] >>
    goal_assum (drule_at Any) >> simp[]) >>
  map_every qx_gen_tac [`H`, `out`, `ef`, `gt`, `r`] >> BETA_TAC >>
  disch_then (qx_choose_then `raw` (qx_choose_then `sc` strip_assume_tac)) >>
  `?ex. raw = INR ex /\ out = INR ex` by
    (qpat_assum `!tail. stmt_exit_ptr _ _ _ _ _`
      (qspec_then `[]` mp_tac) >>
     qpat_assum `out = _` SUBST1_TAC >>
     Cases_on `raw` >>
     simp[NoAsms, stmt_exit_ptr_def, oneline exprSimDefsTheory.expr_exit_def] >>
     rename1 `INR ex` >> Cases_on `ex` >> simp[NoAsms] >>
     Cases_on `r` >> simp[NoAsms]) >>
  qexists_tac `ex` >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `raw = INR ex` SUBST_ALL_TAC >>
  drule_all for_full_exit_scopes_gas_obs >>
  disch_then (qspecl_then [`ef.scopes`, `ef.gas_obs`] mp_tac) >>
  `!tail. (ef with <|scopes := ef.scopes; gas_obs := tail|>) =
          ef with gas_obs := tail` by
    simp[NoAsms, evaluation_state_component_equality] >>
  simp[evaluation_state_fupdfupds, halt_exit_INR_type] >> metis_tac[]
QED

Theorem gas_outcome_full_mods_path_post:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q R ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) (\H res ee Gf tf t. Q H res ee Gf tf t /\
      ?marks. gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
        (s,G,tn) marks (OK t,Gf,tf)) R
Proof
  pure_rewrite_tac [gas_outcome_full_mods_def] >> strip_tac >> qexists_tac `marks`
  >- (disj1_tac >> asm_rewrite_tac[] >>
      qexistsl [`H`,`leaf`,`leaf_pg`,`leaf_g`,`leaf_tn`,`finish`] >> asm_rewrite_tac[])
  >- (disj2_tac >> disj1_tac >> qexistsl [`res`,`ee`,`r`,`G'`,`tn'`] >>
      asm_rewrite_tac[] >> rpt strip_tac >>
      qpat_assum `!H. valid_horizon cx st0 H _ ==> _` drule >>
      strip_tac >> asm_rewrite_tac[] >> metis_tac[]) >>
  disj2_tac >> disj2_tac >> qexistsl
    [`err`,`ee`,`leaf`,`leaf_pg`,`leaf_g`,`leaf_tn`,`finish`] >>
  asm_rewrite_tac[] >> qexists_tac `H` >> asm_rewrite_tac[]
QED
