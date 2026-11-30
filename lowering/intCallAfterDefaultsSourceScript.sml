(* Source administration between completed defaults and the internal body. *)
Theory intCallAfterDefaultsSource
Ancestors
  bodyIntCallSeams gasContext exprSimDefs
  vyperState vyperInterpreter pair sum

Theorem intcall_rest_at_ok_left[local]:
  intcall_rest_at cx src name mut nr ss prev rtv st = (INL v,t) ==>
  expr_vv_res_ok (INL v)
Proof
  simp[intcall_rest_at_def, ignore_bind_def, bind_def, return_def,
       CaseEq "prod", CaseEq "sum", expr_vv_res_ok_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem intcall_rest_at_admissible_head[local]:
  gas_admissible (bind (intcall_rest_at cx src name mut nr ss prev rtv) f) P st /\
  (!e. P (INR e) ==> expr_vv_res_ok (INR e)) ==>
  gas_admissible (intcall_rest_at cx src name mut nr ss prev rtv) expr_vv_res_ok st
Proof
  simp[gas_admissible_def] >> strip_tac >>
  map_every qx_gen_tac [`tail`,`res`,`out`] >> strip_tac >> Cases_on `res`
  >- metis_tac[intcall_rest_at_ok_left] >>
  first_x_assum irule >>
  qpat_assum `!tail res res_es. bind _ _ _ = _ ==> _`
    (qspec_then `tail` mp_tac) >>
  asm_simp_tac std_ss [bind_def,pair_case_thm,sum_case_def,PAIR_EQ]
QED

Theorem gas_admissible_by_result[local]:
  gas_admissible (a : evaluation_state -> 'r # evaluation_state) P s /\
  (!tail. FST (a (s with gas_obs := tail)) = FST (b (t with gas_obs := tail))) ==>
  gas_admissible b P t
Proof
  simp[gas_admissible_def] >> strip_tac >>
  map_every qx_gen_tac [`tail`,`res`,`out`] >> strip_tac >>
  Cases_on `a (s with gas_obs := tail)` >>
  qpat_assum `!tail. FST (a _) = FST (b _)`
    (qspec_then `tail` mp_tac) >> simp[] >>
  (gvs[pairTheory.PAIR_FST_SND_EQ])
QED

Theorem intcall_after_defaults_lock_transport[local]:
  lock_if_nr cx nr view (st with <|scopes := sc; gas_obs := obs|>) =
    (FST (lock_if_nr cx nr view st),
     SND (lock_if_nr cx nr view st) with <|scopes := sc; gas_obs := obs|>)
Proof
  Cases_on `nr` >> simp[lock_if_nr_def, return_def] >>
  Cases_on `cx.nonreentrant_slot` >> simp[raise_def] >>
  simp[acquire_nonreentrant_lock_def, ignore_bind_def, bind_def,
       record_storage_event_def, get_transient_storage_def,
       update_transient_def, return_def, raise_def,
       check_not_static_def, check_def, assert_def, COND_RATOR] >>
  rpt IF_CASES_TAC >>
  simp[bind_def, return_def, raise_def, update_transient_def, assert_def] >>
  Cases_on `view` >> simp[]
QED

Theorem intcall_after_defaults_administration:
  evaluate_type (get_tenv cx) ret = SOME rtv /\
  (!e. P (INR e) ==> expr_vv_res_ok (INR e)) /\
  after_defaults = (\prev dvs.
    bind
      (bind (lift_option_type (bind_arguments (get_tenv cx) args (xs ++ dvs))
                "IntCall bind_arguments") (\penv.
       bind (lift_option_type (evaluate_type (get_tenv cx) ret)
                "IntCall eval ret") (\rtv.
       ignore_bind (lock_if_nr cx nr (is_view_mut mut))
         (bind (push_function (src,name) penv cx) (\cxf.
          bind (finally_unless_halt
            (finally
              (try (ignore_bind (eval_stmts cxf ss) (return NoneV)) handle_function)
              (pop_function prev))
            (unlock_if_nr cx nr (is_view_mut mut))) (\rv.
          bind (lift_option_type (safe_cast rtv rv) "IntCall cast ret")
               (\crv. return (Value crv)))))))) f) /\
  gas_admissible ((\dvs src. after_defaults src.scopes dvs src) dvs) P ed ==>
  ?penv.
    bind_arguments (get_tenv cx) args (xs ++ dvs) = SOME penv /\
    (!locked. lock_if_nr cx nr (is_view_mut mut) ed = (INL (),locked) ==>
      !tail. after_defaults ed.scopes dvs (ed with gas_obs := tail) =
        bind (intcall_rest_at cx src name mut nr ss ed.scopes rtv) f
          ((ed with scopes := [penv]) with gas_obs := tail)) /\
    (!err failed. lock_if_nr cx nr (is_view_mut mut) ed = (INR err,failed) ==>
      !tail. after_defaults ed.scopes dvs (ed with gas_obs := tail) =
        (INR err,failed with <|scopes := ed.scopes; gas_obs := tail|>)) /\
    gas_admissible (intcall_rest_at cx src name mut nr ss ed.scopes rtv)
      expr_vv_res_ok (ed with scopes := [penv]) /\
    gas_admissible (bind (intcall_rest_at cx src name mut nr ss ed.scopes rtv) f)
      P (ed with scopes := [penv])
Proof
  strip_tac >>
  `?penv. bind_arguments (get_tenv cx) args (xs ++ dvs) = SOME penv` by
    (Cases_on `bind_arguments (get_tenv cx) args (xs ++ dvs)` >> simp[] >>
     `after_defaults ed.scopes dvs (ed with gas_obs := []) =
       (INR (Error (TypeError "IntCall bind_arguments")),ed with gas_obs := [])` by
       simp[lift_option_type_def, bind_def, raise_def] >>
     qpat_assum `gas_admissible _ _ _`
       (qspecl_then [`[]`,`INR (Error (TypeError "IntCall bind_arguments"))`,
                     `ed with gas_obs := []`] mp_tac o
        SIMP_RULE (srw_ss()) [gas_admissible_def]) >>
     qpat_assum `after_defaults _ _ _ = _` (fn th => simp[NoAsms,th]) >>
     strip_tac >> first_x_assum drule >> simp[NoAsms,expr_vv_res_ok_def]) >>
  qexists_tac `penv` >>
  `!tail sc. lock_if_nr cx nr (is_view_mut mut)
      (ed with <|scopes := sc; gas_obs := tail|>) =
      (FST (lock_if_nr cx nr (is_view_mut mut) ed),
       SND (lock_if_nr cx nr (is_view_mut mut) ed) with
           <|scopes := sc; gas_obs := tail|>)` by
    simp[NoAsms, intcall_after_defaults_lock_transport] >>
  `!tail. ed with <|scopes := ed.scopes; gas_obs := tail|> =
          ed with gas_obs := tail` by simp[evaluation_state_component_equality] >>
  `!tail. ((ed with scopes := [penv]) with gas_obs := tail) =
           ed with <|scopes := [penv]; gas_obs := tail|>` by simp[] >>
  `!locked. lock_if_nr cx nr (is_view_mut mut) ed = (INL (),locked) ==>
      !tail. after_defaults ed.scopes dvs (ed with gas_obs := tail) =
        bind (intcall_rest_at cx src name mut nr ss ed.scopes rtv) f
          ((ed with scopes := [penv]) with gas_obs := tail)` by
    (rpt gen_tac >> disch_tac >> gen_tac >>
     `lock_if_nr cx nr (is_view_mut mut) (ed with gas_obs := tail) =
       (INL (),locked with <|scopes := ed.scopes; gas_obs := tail|>)` by
       (qpat_assum `!tail sc. lock_if_nr _ _ _ _ = _`
          (qspecl_then [`tail`,`ed.scopes`] mp_tac) >>
        qpat_assum `!tail. ed with <|scopes := ed.scopes; gas_obs := tail|> = _`
          (fn th => pure_rewrite_tac[th]) >>
        qpat_assum `lock_if_nr _ _ _ ed = (INL (),_)`
          (fn th => simp_tac std_ss [th,pairTheory.FST,pairTheory.SND])) >>
     `lock_if_nr cx nr (is_view_mut mut) ((ed with scopes := [penv]) with gas_obs := tail) =
       (INL (),locked with <|scopes := [penv]; gas_obs := tail|>)` by
       (qpat_assum `!tail sc. lock_if_nr _ _ _ _ = _`
          (qspecl_then [`tail`,`[penv]`] mp_tac) >> asm_simp_tac std_ss [pairTheory.FST, pairTheory.SND]) >>
     pure_rewrite_tac[intcall_rest_at_def, ignore_bind_def] >>
     asm_simp_tac std_ss [lift_option_type_def, bind_return] >>
     pure_rewrite_tac[ignore_bind_def,bind_def] >>
     asm_simp_tac std_ss [bind_def,pair_case_thm,sum_case_def,push_function_def,return_def] >>
     simp[NoAsms,evaluation_state_component_equality]) >>
  `!err failed. lock_if_nr cx nr (is_view_mut mut) ed = (INR err,failed) ==>
      !tail. after_defaults ed.scopes dvs (ed with gas_obs := tail) =
        (INR err,failed with <|scopes := ed.scopes; gas_obs := tail|>) /\
      bind (intcall_rest_at cx src name mut nr ss ed.scopes rtv) f
        ((ed with scopes := [penv]) with gas_obs := tail) =
        (INR err,failed with <|scopes := [penv]; gas_obs := tail|>)` by
    (rpt gen_tac >> disch_tac >> gen_tac >>
     `lock_if_nr cx nr (is_view_mut mut) (ed with gas_obs := tail) =
       (INR err,failed with <|scopes := ed.scopes; gas_obs := tail|>)` by
       (qpat_assum `!tail sc. lock_if_nr _ _ _ _ = _`
          (qspecl_then [`tail`,`ed.scopes`] mp_tac) >>
        qpat_assum `!tail. ed with <|scopes := ed.scopes; gas_obs := tail|> = _`
          (fn th => pure_rewrite_tac[th]) >>
        qpat_assum `lock_if_nr _ _ _ ed = (INR _,_)`
          (fn th => simp_tac std_ss [th,pairTheory.FST,pairTheory.SND])) >>
     `lock_if_nr cx nr (is_view_mut mut) ((ed with scopes := [penv]) with gas_obs := tail) =
       (INR err,failed with <|scopes := [penv]; gas_obs := tail|>)` by
       (qpat_assum `!tail sc. lock_if_nr _ _ _ _ = _`
          (qspecl_then [`tail`,`[penv]`] mp_tac) >> asm_simp_tac std_ss [pairTheory.FST, pairTheory.SND]) >>
     pure_rewrite_tac[intcall_rest_at_def, ignore_bind_def] >>
     asm_simp_tac std_ss [lift_option_type_def, bind_return] >>
     asm_simp_tac std_ss [ignore_bind_def,bind_def,pair_case_thm,sum_case_def]) >>
  `!tail. FST (after_defaults ed.scopes dvs (ed with gas_obs := tail)) =
          FST (bind (intcall_rest_at cx src name mut nr ss ed.scopes rtv) f
           ((ed with scopes := [penv]) with gas_obs := tail))` by
    (qpat_assum `!locked. lock_if_nr _ _ _ _ = (INL (),_) ==> _` mp_tac >>
     qpat_assum `!err failed. lock_if_nr _ _ _ _ = (INR err,failed) ==> _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `lock_if_nr cx nr (is_view_mut mut) ed` >>
     rename1 `lock_if_nr _ _ _ _ = (lr,locked)` >>
     Cases_on `lr` >> simp_tac std_ss [oneTheory.one, PAIR_EQ, sumTheory.INL_11, sumTheory.INR_11, sumTheory.INR_INL_11] >>
     metis_tac[pairTheory.FST]) >>
  `gas_admissible (bind (intcall_rest_at cx src name mut nr ss ed.scopes rtv) f)
      P (ed with scopes := [penv])` by
    (irule gas_admissible_by_result >>
     qexistsl [`(\dvs st. after_defaults st.scopes dvs st) dvs`,`ed`] >>
     reverse conj_tac >- first_assum ACCEPT_TAC >>
     simp_tac std_ss [evaluation_state_accessors,evaluation_state_accfupds] >>
     qpat_assum `!tail. ((ed with scopes := [penv]) with gas_obs := tail) = _`
       (fn th => pure_rewrite_tac[GSYM th]) >> first_assum ACCEPT_TAC) >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- (rpt gen_tac >> disch_tac >>
      qpat_assum `!err failed. lock_if_nr _ _ _ _ = (INR err,failed) ==> _`
        (drule_then mp_tac) >> metis_tac[])
  >- (drule_all_then ACCEPT_TAC intcall_rest_at_admissible_head)
  >> first_assum ACCEPT_TAC
QED
