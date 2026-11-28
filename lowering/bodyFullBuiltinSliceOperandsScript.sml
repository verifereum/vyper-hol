(* Full child judgments for the actual tail-first code Slice operands. *)
Theory bodyFullBuiltinSliceOperands
Ancestors
  bodyFullShadowBodyInv
  bodyFullPreds bodySimFull exprSimSliceSource exprSimSource exprSimHypsDefs
  exprLowering vyperInterpreter vyperAST list
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  bodySimFullMainWidenedScratch[qualified,ignore_grammar]

Theorem slice_code_child_full:
  expr_body_pre_mods mods cenv cx env
    (Builtin a (Slice n) [Builtin ct (Acc Code) [addr]; start; len]) es /\
  body_const_cells_agree mods cx env ee /\
  expr_sim_inv_mods mods cenv cx env ee /\
  (e = start \/ e = len \/ e = addr) /\
  body_expr_full_ok_mods mods exps cx e /\ (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx ==>
  expr_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty e ee /\
  expr_vv_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty e ee
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `expr_body_pre_mods mods cenv cx env e ee` by
    (qpat_x_assum `expr_body_pre_mods _ _ _ _ _ _` mp_tac >>
     simp[expr_body_pre_mods_def] >> strip_tac >>
     qpat_x_assum `alloc_limits_expr _ (Builtin _ (Slice _) _)` mp_tac >>
     simp[Once allocLimitsTheory.alloc_limits_expr_def, is_extcode_def,
          extcode_addr_expr_def] >> simp[allocLimitsTheory.alloc_limits_expr_def] >>
     strip_tac >>
     gvs[vyperTypeSystemTheory.well_typed_expr_def,
         vyperTypeCallGraphTheory.int_calls_expr_def, byte_widths_expr_def,
         supportedExprTraverseTheory.supported_expr_exists_def,
         supportedExprTraverseTheory.expr_has_evm_run_thm] >>
     rpt (irule vyperTypeCallStackSoundnessTheory.call_evaluation_safe_mono >>
          goal_assum (drule_at Any) >> simp[])) >>
  `cenv_module_pins_mods mods cenv` by fs[bodyInvSplitTheory.contract_inv_def] >>
  drule_all bodySimFullMainWidenedScratchTheory.expr_vv_sim_full_mods_wide >>
  disch_then (fn th => rewrite_tac [GSYM th, GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened]) >>
  qpat_assum `body_expr_full_ok_mods _ _ _ _`
    (irule o CONJUNCT1 o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
  metis_tac[]
QED
