(* Source-side physical layout resources for the joint StructLit case. *)
Theory bodyFullStructLitPhysical
Ancestors
  immutableDeployPhysicalSource bodyPtrDefs
  loweringPosts valueCopyBytes bodyCopyReadPhysicalTypeMods
  exprBodyPreProps exprSimLayoutTransport
  exprSimHypsDefs[qualified]
Libs monadsyntax

Theorem structlit_child_physical_robust:
  expr_body_pre_mods mods ce cx env e es /\
  (do pv <- eval_expr cx e; read_result cx pv od) es = (INL v,ee) /\
  expr_post H ctx func ce cx e es sa sb s0 ee v op s /\
  ptr_val_ok cx (post_value_type ce e) v op G tn s /\
  evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME stv /\
  ~is_word_type (lowered_value_type ce e) ==>
  ?w. eval_operand op s = SOME w /\
      !mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
            val_in_memory stv v (w2n w) mem
Proof
  strip_tac >>
  `arg_type_fits (lowered_value_type ce e) (expr_type e)` by
    (irule copy_lowered_fits_mods >>
     metis_tac[expr_body_pre_mods_inv, expr_body_pre_mods_well_typed]) >>
  `~is_word_type (expr_type e)` by metis_tac[compatible_word_type] >>
  qpat_x_assum `bind _ _ _ = _` (assume_tac o REWRITE_RULE[ETA_AX]) >>
  `?w. eval_operand op s = SOME w` by
    (qhdtm_x_assum `expr_post` mp_tac >>
     simp[expr_post_def, expr_val_rel_def] >> metis_tac[]) >>
  qexists_tac `w` >> simp[] >> rpt strip_tac >>
  drule_all copy_read_physical_type_mods >> strip_tac >> gvs[] >>
  fs[ptr_val_ok_def, ptr_mem_ok_def] >>
  metis_tac[bytestring_val_in_memory_transfer]
QED
