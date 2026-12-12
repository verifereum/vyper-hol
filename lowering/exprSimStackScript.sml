(* Stack results retain the raw-expression counted judgment. *)
Theory exprSimStack
Ancestors
  exprSimDefs exprSimMemDefs loweringPosts gasOutcome gasContext gasSummary gasSummaryCompose
  gasExemptCert fragExec exprLowering emitHelper compileEnv vyperInterpreter vyperState

Theorem eval_expr_force_value:
  (!s tv s'. eval_expr cx e s = (INL tv,s') ==> ?v. tv = Value v) ==>
  !s res ee. bind (eval_expr cx e) (read_result cx) s = (res,ee) ==>
    eval_expr cx e s =
      ((case res of INL v => INL (Value v) | INR ex => INR ex),ee)
Proof
  strip_tac >> rpt gen_tac >>
  Cases_on `eval_expr cx e s` >> rename1 `_ = (raw,st)` >>
  Cases_on `raw`
  >- (rename1 `eval_expr cx e s = (INL tv,st)` >>
      `?v. tv = Value v` by metis_tac[] >> gvs[] >>
      simp[bind_def, read_result_def, return_def] >> strip_tac >> gvs[]) >>
  simp[bind_def] >> strip_tac >> gvs[]
QED


Theorem eval_expr_force_ignore:
  (!s tv s'. eval_expr cx e s = (INL tv,s') ==> ?v. tv = Value v) ==>
  ignore_bind (bind (eval_expr cx e) (read_result cx)) (return ()) =
  ignore_bind (eval_expr cx e) (return ())
Proof
  strip_tac >> simp[FUN_EQ_THM] >> qx_gen_tac `s` >>
  Cases_on `eval_expr cx e s` >> rename1 `_ = (raw,st)` >>
  Cases_on `raw` >> simp[ignore_bind_def, bind_def] >>
  rename1 `eval_expr cx e s = (INL tv,st)` >>
  `?v. tv = Value v` by metis_tac[] >> gvs[] >>
  simp[read_result_def, return_def]
QED

Theorem eval_expr_force_admissible:
  (!s tv s'. eval_expr cx e s = (INL tv,s') ==> ?v. tv = Value v) /\
  gas_admissible (eval_expr cx e) expr_vv_res_ok es ==>
  gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es
Proof
  rw[gas_admissible_def] >>
  drule_all eval_expr_force_value >> strip_tac >>
  first_x_assum drule >>
  Cases_on `res` >> simp[expr_vv_res_ok_def, expr_res_ok_def]
QED

Theorem expr_value_outcome:
  (!s tv s'. eval_expr cx e s = (INL tv,s') ==> ?v. tv = Value v) /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (bind (eval_expr cx e) (read_result cx)) (es,s0)
    (\H res ee u. ?v. res = INL v /\ Q H v ee u)
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r) ==>
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_expr cx e) (es,s0)
    (\H res ee u. ?v. res = INL (Value v) /\ Q H v ee u)
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  rw[gas_outcome_def] >> qexists_tac `marks`
  >- (disj1_tac >>
      gvs[gasStorageTheory.gas_bad_storage_at_def] >> gen_tac >>
      Cases_on `bind (eval_expr cx e) (read_result cx)
        (es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail)` >>
      drule_all eval_expr_force_value >> strip_tac >> gvs[] >>
      first_x_assum (qspec_then `tail` mp_tac) >> simp[])
  >- (disj2_tac >> disj1_tac >>
      qpat_x_assum `gas_summary_at _ _ _ _ _ _ _` mp_tac >>
      rewrite_tac[gas_summary_at_def] >>
      disch_then (qx_choose_then `res` (qx_choose_then `es_end`
        (qx_choose_then `r` (CONJUNCTS_THEN2 assume_tac assume_tac)))) >>
      qexistsl_tac [`case res of INL v => INL (Value v) | INR ex => INR ex`,
                   `es_end`, `r`] >> conj_tac
      >- (gvs[gas_marked_exec_def] >> gen_tac >>
          drule eval_expr_force_value >>
          disch_then (qspec_then `es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail` mp_tac) >>
          simp[]) >>
      gvs[]
      >- (disj1_tac >> rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[]) >>
      disj2_tac >> simp[expr_exit_success_map] >>
      Cases_on `res` >> gvs[halt_exit_def] >> metis_tac[]) >>
  disj2_tac >> disj2_tac >> drule eval_expr_force_ignore >>
  disch_then (fn th => fs[th]) >> metis_tac[]
QED

Theorem expr_stack_outcome:
  (!s tv s'. eval_expr cx e s = (INL tv,s') ==> ?v. tv = Value v) /\
  gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (bind (eval_expr cx e) (read_result cx)) (es,s0)
    (\H res ee u. ?v. res = INL v /\
      expr_post H ctx func cenv cx e es sa sb s0 ee v op u /\
      u.vs_current_bb = sb.cs_current_bb /\
      u.vs_inst_idx = LENGTH sb.cs_current_insts)
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r) ==>
  gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_expr cx e) (es,s0)
    (\H res ee u. ?tv. res = INL tv /\
      vv_post H ctx func cenv cx e es sa sb s0 ee tv (StackValue t op) u /\
      u.vs_current_bb = sb.cs_current_bb /\
      u.vs_inst_idx = LENGTH sb.cs_current_insts)
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  strip_tac >>
  mp_tac (Q.INST [`Q` |-> `\H v ee u.
    expr_post H ctx func cenv cx e es sa sb s0 ee v op u /\
    u.vs_current_bb = sb.cs_current_bb /\ u.vs_inst_idx = LENGTH sb.cs_current_insts`]
    expr_value_outcome) >> simp[] >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  irule gas_outcome_post_mono >> goal_assum (drule_at Any) >>
  rpt strip_tac >> gvs[expr_post_def, vv_post_def, vv_holds_def, vv_at_def,
                       vv_own_def, read_result_def, return_def] >>
  first_assum ACCEPT_TAC
QED

Theorem expr_vv_sim_stack:
  !ctx func cenv cx ty e es.
    expr_sim ctx func cenv cx ty e es /\
    (!sa. ?t op sb. compile_expr cenv ty e sa = (StackValue t op, sb)) /\
    (!s tv s'. eval_expr cx e s = (INL tv,s') ==> ?v. tv = Value v) ==>
    expr_vv_sim ctx func cenv cx ty e es
Proof
  rw[expr_vv_sim_def] >>
  first_x_assum (qspec_then `sa` strip_assume_tac) >> gvs[] >>
  `lower_value compile_expr cenv ty e sa = (op, sb)` by
    simp[lower_value_def, comp_bind_def, unwrap_value_def, comp_return_def] >>
  irule expr_stack_outcome >> conj_tac
  >- (first_assum ACCEPT_TAC) >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    metis_tac[eval_expr_force_admissible] >>
  gvs[expr_sim_def] >> first_x_assum irule >> simp[]
QED

Theorem vv_post_stack_as_memory:
  ~is_word_type (post_value_type cenv e) /\
  vv_post H ctx func cenv cx e es sa sb s0 ee (Value v) (StackValue t op) s ==>
  vv_post H ctx func cenv cx e es sa sb s0 ee (Value v)
    (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) s
Proof
  strip_tac >>
  gvs[vv_post_def, vv_holds_def, vv_at_def, vv_own_def, contextTheory.mk_ptr_def,
      read_result_def, return_def, expr_val_rel_def, expr_val_at_def,
      expr_val_own_def, local_place_at_def] >>
  first_assum ACCEPT_TAC
QED

Theorem expr_vv_sim_memory_value:
  !ctx func cenv cx ty e es.
    expr_sim ctx func cenv cx ty e es /\
    ~is_word_type (post_value_type cenv e) /\
    (!sa. ?op sb. compile_expr cenv ty e sa =
      (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory),sb)) /\
    (!s tv s'. eval_expr cx e s = (INL tv,s') ==> ?v. tv = Value v) ==>
    expr_vv_sim ctx func cenv cx ty e es
Proof
  rw[expr_vv_sim_def] >>
  first_x_assum (qspec_then `sa` strip_assume_tac) >> gvs[] >>
  `lower_value compile_expr cenv ty e sa = (op,sb)` by
    simp[lower_value_def, comp_bind_def, unwrap_value_def, comp_return_def,
         contextTheory.mk_ptr_def] >>
  irule gas_outcome_post_mono >>
  qexists_tac `\H res ee u. ?tv. res = INL tv /\
    vv_post H ctx func cenv cx e es sa sb s0 ee tv
      (StackValue (post_value_type cenv e) op) u /\
    u.vs_current_bb = sb.cs_current_bb /\
    u.vs_inst_idx = LENGTH sb.cs_current_insts` >>
  reverse conj_tac
  >- (irule expr_stack_outcome >> conj_tac >- first_assum ACCEPT_TAC >>
      `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
        metis_tac[eval_expr_force_admissible] >>
      gvs[expr_sim_def] >> first_x_assum irule >> simp[]) >>
  BETA_TAC >> rpt strip_tac >>
  `?v. tv = Value v` by
    (Cases_on `tv` >>
     gvs[vv_post_def, vv_holds_def, vv_at_def, read_result_def, raise_def] >>
     metis_tac[]) >>
  gvs[] >> metis_tac[vv_post_stack_as_memory]
QED

