(* A word-valued unary builtin inherits the operand's local and memory frame
   when its suffix leaves memory and allocations unchanged. *)
Theory bodyFullBuiltinEnvHashPost
Ancestors loweringPosts exprSimProps loweringShapeDefs vyperAST list

Theorem unary_word_builtin_suffix_expr_post:
  expr_post H ctx func ce cx e es sa sm s0 mid u arg t /\
  is_word_type ann /\
  stmt_state_rel H ctx func ce cx mid q /\
  expr_val_rel cx ann v op q /\
  sa.cs_next_var <= sm.cs_next_var /\
  (!p. not_fresh_at sm p ==> lookup_var p q = lookup_var p t) /\
  q.vs_memory = t.vs_memory /\ q.vs_allocas = t.vs_allocas ==>
  expr_post H ctx func ce cx (Builtin ann bt [e]) es sa sb s0 mid v op q
Proof
  simp[expr_post_def, vyperASTTheory.expr_type_def, expr_val_at_def] >>
  strip_tac >> simp[] >>
  conj_tac
  >- (rpt strip_tac >>
      `not_fresh_at sm x` by metis_tac[loweringShapeDefsTheory.not_fresh_at_mono] >>
      metis_tac[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (irule locals_kept_mem_tail >> qexists `t` >> simp[]) >>
  disch_tac >> irule pure_frame_mem_tail >> qexists `t` >> simp[]
QED
