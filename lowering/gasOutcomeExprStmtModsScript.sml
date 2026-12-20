(* Discard an expression result without changing the linked run or its marks. *)
Theory gasOutcomeExprStmtMods
Ancestors
  gasOutcomeFullMods gasExemptCertMods gasStorage staticWriteExit
  fragGasOriginPtr fragGasOrigin fragGasPath fragGasPathMem fragExec
  stmtSimExpr vyperInterpreter vyperState vyperStorageTrace
  vyperStorageFootprint list

Theorem gas_outcome_full_mods_expr_stmt:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_expr cx e) (es,s,G,tn) Q R /\
  (!gs tv ee. eval_expr cx e (es with gas_obs := gs) = (INL tv,ee) ==>
              ~is_HashMapRef tv) /\
  (!H res ee G' tn' t marks.
    Q H res ee G' tn' t /\
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) marks (OK t,G',tn') ==>
    ?tv. res = INL tv /\ Q' H (INL ()) ee G' tn' t) /\
  (!H res ee gt r. R H res ee gt r ==> ?exc. res = INR exc /\ R' H (INR exc) ee gt r) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_stmt cx (Expr e)) (es,s,G,tn) Q' R'
Proof
  strip_tac >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ (eval_expr _ _) _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [gas_outcome_full_mods_def]) >>
  once_rewrite_tac[gas_outcome_full_mods_def] >> qexists_tac `marks`
  >- (disj1_tac >> conj_tac >- (
        `eval_stmt cx (Expr e) = bind (eval_expr cx e)
          (\tv. type_check (~is_HashMapRef tv) "Expr HashMapRef")` by
          simp[Once evaluate_def] >>
        pop_assum SUBST1_TAC >> irule gas_bad_storage_at_bind_left >>
        simp[storage_trace_frame_checks]) >>
      qexistsl_tac [`H`,`leaf`,`leaf_pg`,`leaf_g`,`leaf_tn`,`finish'`] >> simp[])
  >- (disj2_tac >> disj1_tac >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace`
    by fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> _`
    (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> gvs[]
  >- (`?tv. res = INL tv` by metis_tac[] >> gvs[] >>
      qexistsl_tac [`INL ()`,`ee`,`OK t`,`G'`,`tn'`] >> simp[] >> conj_tac
      >- (gen_tac >> irule eval_expr_stmt_success >> metis_tac[]) >>
      rpt strip_tac >> res_tac >> gvs[exit_result_def] >> metis_tac[]) >>
  `?exc. res = INR exc` by metis_tac[] >> gvs[] >>
  qexistsl_tac [`INR exc`,`ee`,`r`,`G'`,`tn'`] >> simp[] >> conj_tac
  >- (gen_tac >> irule eval_expr_stmt_exception >> simp[]) >>
  rpt strip_tac >> res_tac >> gvs[exit_result_def] >> disj2_tac >>
  qpat_assum `!H res ee gt r. R _ _ _ _ _ ==> _`
    (drule_then strip_assume_tac) >> gvs[static_write_result_ok_inr]) >>
  disj2_tac >> disj2_tac >>
  qexistsl_tac [`err`,`ee`,`leaf`,`leaf_pg`,`leaf_g`,`leaf_tn`,`finish'`] >>
  conj_tac >- (irule gas_exempt_cert_mods_source_cong >>
    qexists_tac `ignore_bind (eval_expr cx e) (return ())` >> simp[] >>
    qx_gen_tac `gs` >>
    Cases_on `eval_expr cx e (es with gas_obs := gs)` >> Cases_on `q`
    >- (qpat_assum `!gs tv ee. eval_expr _ _ _ = _ ==> _`
          (drule_then assume_tac) >>
        drule_all_then assume_tac eval_expr_stmt_success >>
        simp[ignore_bind_def, bind_def, return_def]) >>
    drule_then assume_tac eval_expr_stmt_exception >>
    simp[ignore_bind_def, bind_def]) >>
  qexists_tac `H` >> simp[]
QED
