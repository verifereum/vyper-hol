(* Reading a StructLit needs no additional code: its result is already
   a materialized value and its compiled pointer already points to memory. *)
Theory bodyFullStructLitRead
Ancestors
  bodyFullPostsMods bodySimFull exprSimAggregateLayout exprSimAggregateSource
  exprSimUnwrapProps exprSimMemDefs exprSimDefs exprLowering compileEnv bodyPtrDefs context
  gasOutcomeFullMapMods gasOutcomeFullBindMods gasContext
  gasShadow gasShadowCompile gasShadowState haltExitProj stmtSimProps
  vyperInterpreter vyperState vyperAST

Theorem structlit_eval_value[local]:
  eval_expr cx (StructLit ann nsid fields) es = (INL raw,ee) ==>
  ?v. raw = Value v
Proof
  Cases_on `eval_exprs cx (MAP SND fields) es` >>
  Cases_on `q` >> drule aggregate_eval_struct >>
  disch_then (qspecl_then [`nsid`,`ann`] assume_tac) >> simp[] >> strip_tac >> gvs[]
QED

Theorem structlit_read_source_map[local]:
  bind (eval_expr cx (StructLit ann nsid fields)) (read_result cx) es =
  ((\res. case res of INL v => INL (case v of Value a => a | _ => StructV [])
                    | INR exc => INR exc)
     (FST (eval_expr cx (StructLit ann nsid fields) es)),
   SND (eval_expr cx (StructLit ann nsid fields) es))
Proof
  Cases_on `eval_exprs cx (MAP SND fields) es` >>
  Cases_on `q` >> drule aggregate_eval_struct >>
  disch_then (qspecl_then [`nsid`,`ann`] assume_tac) >>
  simp[bind_def, read_result_def, return_def]
QED

Theorem structlit_read_admissible[local]:
  gas_admissible (bind (eval_expr cx (StructLit ann nsid fields)) (read_result cx))
    expr_res_ok es ==>
  gas_admissible (eval_expr cx (StructLit ann nsid fields)) expr_vv_res_ok es
Proof
  simp[gas_admissible_def, structlit_read_source_map] >>
  rpt strip_tac >>
  first_x_assum (qspec_then `gs` mp_tac) >>
  simp[] >> Cases_on `res` >> simp[expr_res_ok_def, expr_vv_res_ok_def] >>
  drule structlit_eval_value >> strip_tac >> gvs[]
QED

Theorem structlit_lower_value_inv[local]:
  lower_value compile_expr cenv ty (StructLit (StructT nsid) nsid fields) sa = (op,sb) ==>
  ?ba. compile_expr cenv ty (StructLit (StructT nsid) nsid fields) sa =
    (LocatedValue (StructT nsid) (base_ptr ba),sb) /\ op = ba.buf_operand
Proof
  Cases_on `compile_expr cenv ty (StructLit (StructT nsid) nsid fields) sa` >>
  drule compile_struct_literal_inv >> strip_tac >> gvs[expr_type_def] >>
  simp[lower_value_def, comp_bind_def, unwrap_value_def, comp_return_def,
       contextTheory.base_ptr_def, compileEnvTheory.is_word_type_def] >> metis_tac[]
QED

Theorem structlit_value_post[local]:
  vv_post H ctx func cenv cx (StructLit (StructT nsid) nsid fields) es sa sb s0 ee
    (Value v) (LocatedValue (StructT nsid) p) s /\
  vv_store_bound cx (StructT nsid) (StructT nsid) ee (Value v)
    (LocatedValue (StructT nsid) p) s /\
  ptr_vv_ok cx (StructT nsid) (Value v) (LocatedValue (StructT nsid) p) ee G tn s /\
  p.ptr_location = LocMemory ==>
  expr_post H ctx func cenv cx (StructLit (StructT nsid) nsid fields) es sa sb s0 ee
    v p.ptr_operand s /\
  expr_store_bound cx (StructT nsid) v p.ptr_operand s /\
  ptr_val_ok cx (StructT nsid) v p.ptr_operand G tn s
Proof
  strip_tac >> conj_tac
  >- (irule expr_post_of_vv_post_memory >> simp[] >> qexists `StructT nsid` >> simp[is_word_type_def]) >>
  conj_tac
  >- (qpat_x_assum `vv_store_bound _ _ _ _ _ _ _` mp_tac >>
      simp[vv_store_bound_def, expr_store_bound_def, read_result_def, return_def] >>
      metis_tac[]) >>
  fs[ptr_vv_ok_def, ptr_val_ok_def, compileEnvTheory.is_word_type_def,
     read_result_def, return_def]
QED

Theorem structlit_read_exit[local]:
  raw = (case orig of INL v => INL (case v of Value a => a | _ => StructV [])
                     | INR exc => INR exc) /\
  expr_exit orig r /\ halt_exit H cx ee orig r ==>
  expr_exit raw r /\ halt_exit H cx ee raw r
Proof
  Cases_on `orig` >> simp[expr_exit_def] >>
  disch_then (CONJUNCTS_THEN2 SUBST1_TAC strip_assume_tac) >>
  simp[Once (INST_TYPE [``:'a`` |-> ``:value``, ``:'b`` |-> ``:eval_result``] expr_exit_INR_type),
       Once (INST_TYPE [``:'a`` |-> ``:value``, ``:'b`` |-> ``:eval_result``] halt_exit_INR_type)]
QED

Theorem structlit_value_read_full:
  expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty
    (StructLit (StructT nsid) nsid fields) es ==>
  expr_sim_full_mods F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty
    (StructLit (StructT nsid) nsid fields) es
Proof
  rewrite_tac[expr_sim_full_mods_widened, expr_sim_full_def, expr_vv_sim_full_def] >>
  disch_tac >> rpt gen_tac >> strip_tac >>
  drule structlit_lower_value_inv >> strip_tac >> gvs[] >>
  `compile_expr (gas_shadow_env T cenv) ty
     (gas_shadow_expr (StructLit (StructT nsid) nsid fields)) shadow_sa =
       (LocatedValue (StructT nsid) (base_ptr ba),shadow_sb)` by
    (mp_tac (Q.SPECL [`cenv`,`ty`,`StructLit (StructT nsid) nsid fields`,`T`]
         (cj 1 (Q.INST [`sd` |-> `T`] gas_shadow_compile_expr_env))) >>
     simp[gas_shadow_compiles_def] >>
     disch_then (qspecl_then [`sa`,`shadow_sa`] mp_tac) >>
     Cases_on `compile_expr (gas_shadow_env T cenv) ty
       (gas_shadow_expr (StructLit (StructT nsid) nsid fields)) shadow_sa` >>
     simp[] >> strip_tac >> gvs[] >>
     qpat_x_assum `lower_value _ _ _ (gas_shadow_expr _) _ = _` mp_tac >>
     simp[lower_value_def, comp_bind_def, unwrap_value_def, comp_return_def,
          base_ptr_def, is_word_type_def]) >>
  drule_then assume_tac structlit_read_admissible >>
  qpat_x_assum `!_ _ _ _ _ _ _ _ _. _` (qspecl_then
    [`st0`,`sa`,`sb`,`shadow_sa`,`shadow_sb`,
     `LocatedValue (StructT nsid) (base_ptr ba)`,`s0`,`G0`,`tn0`] mp_tac) >>
  simp[] >> (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qmatch_assum_abbrev_tac `gas_outcome_full_mods F _ _ _ _ src _ Q R` >>
  `gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     cenv.ce_modules cx st0 src (es,s0,G0,tn0)
     (\H res ee G tn t. (?v. res = INL (Value v)) /\ Q H res ee G tn t) R` by
    (irule gas_outcome_full_mods_post_source >>
     qexistsl [`Q`,`R`] >> simp[] >> rpt strip_tac >>
     qpat_x_assum `!tail. _` (qspec_then `[]` mp_tac) >>
     Cases_on `res` >> simp[Abbr `src`]
     >- (strip_tac >> drule structlit_eval_value >> simp[]) >>
     fs[Abbr `Q`]) >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ src _ Q R` kall_tac >>
  qabbrev_tac `f = (\res : eval_result + exception. case res of
    INL v => INL (case v of Value a => a | _ => StructV [])
    | INR exc => INR exc)` >>
  `gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     cenv.ce_modules cx st0 (bind src (read_result cx)) (es,s0,G0,tn0)
     (\H raw ee G tn t. ?res. raw = f res /\ (?v. res = INL (Value v)) /\ Q H res ee G tn t)
     (\H raw ee gt r. ?res. raw = f res /\ R H res ee gt r)` by
    (ho_match_mp_tac (GEN_ALL gas_outcome_full_mods_source_map) >>
     qexists `src` >> simp[] >> simp[Abbr `src`, Abbr `f`, structlit_read_source_map]) >>
  irule gas_outcome_full_mods_post_mono >> goal_assum (drule_at Any) >>
  simp[Abbr `src`, Abbr `f`, Abbr `Q`, Abbr `R`] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      gvs[expr_type_def, lowered_value_type_def, is_word_type_def] >>
      `(base_ptr ba).ptr_location = LocMemory` by simp[base_ptr_def] >>
      drule_all_then strip_assume_tac structlit_value_post >>
      fs[base_ptr_def]) >>
  rpt gen_tac >>
  disch_then (qx_choose_then `orig` strip_assume_tac) >>
  drule_all_then strip_assume_tac structlit_read_exit >> simp[]
QED
