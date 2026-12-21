(* Linked value judgments for stack expressions with no source success. *)
Theory bodyFullTerminalStack
Ancestors
  bodyFullPostsMods exprLowering compileEnv gasShadow gasShadowState exprSimStack
  exprSimDefs gasOutcomeFullMapMods gasOutcomeFullBindMods vyperInterpreter

Theorem expr_vv_sim_full_mods_of_terminal_stack:
  (!sa. ?a op sb. compile_expr cenv ty e sa = (StackValue a op,sb)) /\
  (!s tv t. eval_expr cx e s <> (INL tv,t)) /\
  expr_sim_full_mods F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty e es ==>
  expr_vv_sim_full_mods F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty e es
Proof
  strip_tac >> rw[expr_vv_sim_full_mods_def] >>
  qpat_x_assum `!sa. ?a op sb. _` (qspec_then `sa` strip_assume_tac) >> gvs[] >>
  `lower_value compile_expr cenv ty e sa = (op,sb)` by
    simp[lower_value_def, comp_bind_def, unwrap_value_def, comp_return_def] >>
  `lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e)
      shadow_sa = (op,shadow_sb)` by
    simp[lower_value_def, comp_bind_def, unwrap_value_def, comp_return_def] >>
  `!s tv t. eval_expr cx e s = (INL tv,t) ==> ?v. tv = Value v` by simp[] >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    (drule_all eval_expr_force_admissible >> simp[]) >>
  qpat_x_assum `expr_sim_full_mods F _ _ _ _ _ _` mp_tac >>
  simp[expr_sim_full_mods_def] >> disch_then drule_all >> disch_tac >>
  drule_all gas_outcome_full_mods_force_value >> strip_tac >>
  irule gas_outcome_full_mods_post_source >> goal_assum (drule_at Any) >>
  simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> gvs[AllCaseEqs()] >>
      first_x_assum (qspec_then `[]` assume_tac) >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> gvs[expr_exit_success_map, halt_exit_def] >>
  rename1 `expr_exit src_res r` >> Cases_on `src_res` >> gvs[]
QED
