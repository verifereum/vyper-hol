Theory guardedExpressionRegions
Ancestors
  guardedBuiltinRegions guardedIfExpRegions boolChainFirstRepeat guardedLoweringRegions
  externalEntryShape exprCallBounds exprLowering compileEnv vyperAST list pair

val guarded_callback_tac =
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  PURE_REWRITE_TAC [expr_child_callback_def, builtin_child_callback_def, type_child_callback_def] >>
  PURE_REWRITE_TAC [GSYM COND_RATOR] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  COND_CASES_TAC >> fs[];

Triviality guarded_expr_mutual:
  (!ce ty e (st:compile_state). guarded_lowering_region_action (compile_expr ce ty e)) /\
  (!ce rt ty bi args (st:compile_state).
    guarded_lowering_region_action (compile_builtin_dispatch ce rt ty bi args)) /\
  (!ce vt ty tb rt args (st:compile_state).
    guarded_lowering_region_action (compile_type_builtin_dispatch ce vt ty tb rt args))
Proof
  ho_match_mp_tac compile_expr_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >>
  all_tac >~ [`guarded_lowering_region_action (compile_expr ce ty e)`] >-
    (Cases_on `?ann c t f. e = IfExp ann c t f` >-
      (gvs[] >> irule compile_ifexp_guarded_region_action >>
       simp[expr_size_def]) >>
     CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
     PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >>
     irule guarded_compile_expr_body >> simp[] >>
     rpt strip_tac >>
     all_tac >~ [`guarded_lowering_region_action (compile_expr_body _ _ _ _ _ (IfExp _ _ _ _))`]
     >- metis_tac[] >>
     guarded_callback_tac) >>
  all_tac >~ [`guarded_lowering_region_action (compile_builtin_dispatch ce rt ty bi args)`] >-
    (CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
     PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >>
     irule guarded_builtin_dispatch_from_bool_chain >> conj_tac
     >- (rpt strip_tac >> gvs[] >> irule guarded_bool_chain_dispatch >>
         simp[expr_child_callback_labels, compile_expr_labels] >>
         rpt strip_tac >>
         all_tac >~ [`cs_extends _ _`] >-
           (COND_CASES_TAC >> simp[compile_expr_labels, invalid_expr_call_labels]) >>
         guarded_callback_tac) >>
     rpt gen_tac >> guarded_callback_tac) >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  PURE_REWRITE_TAC [COND_CLAUSES] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule guarded_type_builtin_dispatch >> rpt gen_tac >> guarded_callback_tac
QED

Theorem guarded_compile_expression:
  guarded_lowering_region_action (compile_expr ce ty e)
Proof
  simp[guarded_expr_mutual]
QED
