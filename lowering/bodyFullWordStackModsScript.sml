(* A linked value judgment for word-valued stack expressions. *)
Theory bodyFullWordStackMods
Ancestors
  bodyFullPostsMods exprLowering compileEnv exprSimStack exprSimDefs
  gasOutcomeFullMapMods gasOutcomeFullBindMods loweringPosts vyperInterpreter
  bodyPtrDefs context vyperState exprSimMemDefs

Theorem expr_vv_sim_full_mods_of_word_stack:
  is_word_type (post_value_type cenv e) /\
  (!sa. ?tp op sb. compile_expr cenv ty e sa = (StackValue tp op,sb)) /\
  (!s tv s'. eval_expr cx e s = (INL tv,s') ==> ?v. tv = Value v) /\
  expr_sim_full_mods F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty e es ==>
  expr_vv_sim_full_mods F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty e es
Proof
  strip_tac >> rw[expr_vv_sim_full_mods_def] >>
  qpat_x_assum `!sa. ?tp op sb. _` (qspec_then `sa` strip_assume_tac) >> gvs[] >>
  `lower_value compile_expr cenv ty e sa = (op,sb)` by
    simp[lower_value_def, comp_bind_def, unwrap_value_def, comp_return_def] >>
  `lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e)
     shadow_sa = (op,shadow_sb)` by
    simp[lower_value_def, comp_bind_def, unwrap_value_def, comp_return_def] >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    (drule_all eval_expr_force_admissible >> simp[]) >>
  qpat_x_assum `expr_sim_full_mods F _ _ _ _ _ _` mp_tac >>
  simp[expr_sim_full_mods_def] >> disch_then drule_all >> disch_tac >>
  drule_all gas_outcome_full_mods_force_value >> strip_tac >>
  irule gas_outcome_full_mods_post_mono >> goal_assum (drule_at Any) >>
  simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> gvs[] >>
      rpt (qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` kall_tac) >>
      simp[ptr_vv_ok_def, vv_location_def, read_result_def, return_def] >>
      conj_tac
      >- (gvs[expr_post_mods_def, expr_post_def, vv_post_mods_def,
              vv_holds_mods_def, vv_place_ptr_mods_def, vv_place_ptr_def,
              vv_holds_def, vv_at_def, vv_own_def, read_result_def, return_def] >>
          first_assum ACCEPT_TAC) >>
      irule vv_store_bound_stack_value >> simp[]) >>
  rpt gen_tac >> strip_tac >> gvs[expr_exit_success_map, halt_exit_def] >>
  rename1 `expr_exit src_res r` >> Cases_on `src_res` >> gvs[]
QED
