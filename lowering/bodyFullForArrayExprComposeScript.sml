(* Compose the array For source cut without narrowing the module table. *)
Theory bodyFullForArrayExprCompose
Ancestors
  bodyFullForExprCut gasOutcomeFullBindMods gasExemptCertMods
  gasContext stmtSimForRounds stmtSimProps vyperStorageTrace
  vyperStorageFootprint vyperInterpreter vyperState haltExitProj exprSimDefs bodyPtrDefs

Theorem for_array_expr_finish_mods:
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    mods cx st0 (eval_expr cx e) (es,s0,G0,tn0)
    (\H res em G tn u. ?rv. res = INL rv /\
       for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
         (vv,se) H rv em G tn u /\ ghost_sites_placed ctx G u)
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
       (ctx_has_dalloca ctx ==> !t. r = Halt t ==> allocas_below_fmp t)) /\
  gas_admissible (eval_stmt cx (For id typ (Array e) n loop_body)) (stmt_res_ok lctx) es /\
  (!marks rv em G tn u.
    (!tail. eval_expr cx e (es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail) =
                            (INL rv,em with gas_obs := tail)) /\
    storage_trace_domain cx st0 em.storage_trace /\
    (!H. valid_horizon cx st0 H em.storage_trace ==>
       for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
         (vv,se) H rv em G tn u /\ ghost_sites_placed ctx G u) /\
    (!H. valid_horizon cx st0 H em.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
         (s0,G0,tn0) marks (OK u,G,tn)) /\
    gas_admissible
      (bind (array_iterator_results cx (expr_type e) rv)
        (\vs. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long")
                         (eval_for cx tyv id loop_body
                           (if for_rereads_length cx loop_body then
                              OPTION_MAP (λa. (a,LENGTH vs)) (storage_dynarray_source rv)
                            else NONE) vs))) (stmt_res_ok lctx) em ==>
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      mods cx st0
      (bind (array_iterator_results cx (expr_type e) rv)
        (\vs. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long")
                         (eval_for cx tyv id loop_body
                           (if for_rereads_length cx loop_body then
                              OPTION_MAP (λa. (a,LENGTH vs)) (storage_dynarray_source rv)
                            else NONE) vs)))
      (em,u,G,tn) Q (\H res ee gt r. for_array_loop_exit ctx cx RetQ H res ee gt r /\
      (!ir t. r = IntRet ir t ==>
        ctor_immutable_kept lo (stmts_accesses c.ce_modules [For id typ (Array e) n loop_body])
          c cx s0 tn0 t (SND gt)))) ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    mods cx st0 (eval_stmt cx (For id typ (Array e) n loop_body))
    (es,s0,G0,tn0) Q (\H res ee gt r. for_array_loop_exit ctx cx RetQ H res ee gt r /\
      (!ir t. r = IntRet ir t ==>
        ctor_immutable_kept lo (stmts_accesses c.ce_modules [For id typ (Array e) n loop_body])
          c cx s0 tn0 t (SND gt)))
Proof
  strip_tac >>
  `eval_stmt cx (For id typ (Array e) n loop_body) =
    bind (eval_expr cx e)
      (\rv. bind (array_iterator_results cx (expr_type e) rv)
        (\vs. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long")
                         (eval_for cx tyv id loop_body
                           (if for_rereads_length cx loop_body then
                              OPTION_MAP (λa. (a,LENGTH vs)) (storage_dynarray_source rv)
                            else NONE) vs)))` by
    (simp[Once evaluate_def, lift_option_type_def, bind_return] >>
     simp[Once evaluate_def, bind_assoc, bind_return, pairTheory.UNCURRY]) >>
  pop_assum SUBST_ALL_TAC >>
  irule gas_outcome_full_mods_bind_all_path >> BETA_TAC >>
  conj_tac >-
    (gen_tac >> irule storage_trace_frame_bind >>
     simp[storage_trace_frame_array_iterator_results,storage_trace_frame_ignore_bind,
          storage_trace_frame_checks,cj 4 evaluate_storage_trace_frame]) >>
  conj_tac >-
    (rpt strip_tac >> irule gas_exempt_cert_mods_bind_result >>
     goal_assum (drule_at (Pat `gas_marked_exec _ _ _ _ _ _ _ _`)) >> simp[]) >>
  conj_tac >-
    (rpt strip_tac >> irule gas_exempt_cert_mods_error_result >> first_assum ACCEPT_TAC) >>
  conj_tac >- simp[cj 5 evaluate_storage_trace_frame] >>
  qexists_tac `\H res em G tn u. ?rv. res = INL rv /\
      for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
        (vv,se) H rv em G tn u /\ ghost_sites_placed ctx G u` >> BETA_TAC >>
  reverse conj_tac >-
    (irule gas_outcome_full_mods_post_mono >>
     qpat_assum `gas_outcome_full_mods F _ _ _ _ (eval_expr _ _) _ _ _` (irule_at Any) >>
     simp[NoAsms] >> rpt gen_tac >> Cases_on `res` >>
     simp[for_array_loop_exit_def,expr_exit_INL] >> strip_tac >> conj_tac
     >- (simp[stmt_exit_ptr_def] >> metis_tac[expr_exit_INR_type]) >>
     conj_tac >- metis_tac[halt_exit_INR_type] >>
     rpt strip_tac >> gvs[expr_exit_def]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `storage_trace_domain cx st0 em.storage_trace` >>
  `valid_horizon cx st0 (storage_trace_horizon em.storage_trace) em.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon cx st0 H em.storage_trace ==> ?rv. _`
    (qspec_then `storage_trace_horizon em.storage_trace` (drule_then strip_assume_tac)) >>
  qpat_x_assum `res = INL _` SUBST_ALL_TAC >>
  disj1_tac >> qexists_tac `rv` >> simp[] >>
  qpat_assum `!marks rv em G tn u. _ ==> gas_outcome_full_mods F _ _ _ _ _ _ _ _` irule >>
  conj_tac >-
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> ?rv'. _` mp_tac >>
     simp[NoAsms] >> disch_then (qspec_then `H` mp_tac) >>
     simp[] >> first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists_tac `marks` >> simp[]) >>
  qpat_assum `gas_admissible (bind (eval_expr cx e) _) _ es`
    (mp_then (Pat `gas_admissible _ _ _`) mp_tac gas_admissible_bind_tail) >>
  disch_then (qspecl_then [`gas_explicit marks s0.vs_gas_readings`,`rv`,`em`] mp_tac) >>
  simp[]
QED
