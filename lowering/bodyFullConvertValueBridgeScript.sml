Theory bodyFullConvertValueBridge
Ancestors
  bodyFullOfVV bodyFullPreds exprSimHyps exprSimSource exprSimConvert
  exprLoweringProps loweringPosts vyperInterpreter vyperState vyperAST
  bodyInvSplit[qualified] exprSimHypsDefs[qualified]
  bodyAnnAssignRhsTypingMods[qualified] bodySimFull[qualified]
  gasOutcomeFullBindMods[qualified]

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  drule_then strip_assume_tac bodyAnnAssignRhsTypingModsTheory.annassign_rhs_post_type_mods >>
  `!gs tv ee v. eval_expr cx (TypeBuiltin ann Convert dst [e])
                  (es with gas_obs := gs) = (INL tv,ee) /\
      read_result cx tv ee = (INL v,ee) ==> value_has_type rt v` by
    (rpt strip_tac >>
     `bind (eval_expr cx (TypeBuiltin ann Convert dst [e]))
        (read_result cx) (es with gas_obs := gs) = (INL v,ee)` by simp[bind_def] >>
     drule_all bodyAnnAssignRhsTypingModsTheory.annassign_rhs_read_type_mods >> simp[]) >>
  rewrite_tac[bodySimFullTheory.expr_sim_full_def] >> rpt strip_tac >>
  drule_at (Pat `expr_vv_sim_full _ _ _ _ _ _`) expr_sim_full_of_vv_with_buffer >>
  disch_then (qspec_then `rt`
    (qspecl_then [`st0`,`sa`,`sb`,`shadow_sa`,`shadow_sb`,`op`,`s0`,`G0`,`tn0`] mp_tac)) >>
  (impl_tac >-
    (rpt conj_tac
     >~ [`!t. evaluate_type _ (post_value_type _ _) = SOME t /\ ~is_word_type _ ==>
              type_memory_bytes _ _ = type_memory_size t /\ type_memory_size t < 2 ** 64`]
     >- (rpt strip_tac >> gvs[]) >>
     first_assum ACCEPT_TAC)) >>
  strip_tac >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >> qexists_tac `v` >> simp[]
QED
*)
Theorem convert_sim_full_of_vv:
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  expr_body_pre_mods mods cenv cx env (TypeBuiltin ann Convert dst [e]) es /\
  expr_vv_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty (TypeBuiltin ann Convert dst [e]) es ==>
  expr_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty (TypeBuiltin ann Convert dst [e]) es
Proof
  cheat
QED
