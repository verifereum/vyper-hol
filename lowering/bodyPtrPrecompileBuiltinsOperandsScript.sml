Theory bodyPtrPrecompileBuiltinsOperands
Ancestors bodyPtrPrecompileBuiltinsGhost exprSimAttributeFields exprSimProps
          exprSimDefs loweringPosts valueEncoding compileEnv vyperTyping
          vyperValue bodyPtrDefs representationCleanPtr vyperABI contractABI

Theorem word_ptr_val_ok_kept:
  is_word_type ty /\ ptr_val_ok cx ty v op G0 tn0 t /\
  ghost_kept cenv es sa G0 tn0 t G tn /\
  (!p. op = Var p ==> not_fresh_at sa p) ==>
  ptr_val_ok cx ty v op G tn u
Proof
  strip_tac >> drule_all ghost_kept_operand_taint >> strip_tac >>
  Cases_on `op` >> gvs[ptr_val_ok_def, ptrDisciplineTheory.op_prov_def] >>
  drule_all ghost_kept_provenance >> simp[]
QED

Theorem ec_point_covers_kept:
  expr_post H ctx func cenv cx e1 es sa s1 s0 es1 v1 x t /\
  expr_type e1 = ArrayT (BaseT (UintT 256)) (Fixed 2) /\
  ptr_val_ok cx (expr_type e1) v1 x G0 tn0 t /\
  ghost_kept cenv es1 s1 G0 tn0 t G tn /\
  (!p. x = Var p ==> not_fresh_at s1 p) /\
  (!w. eval_operand x t = SOME w ==> eval_operand x u = SOME w) ==>
  ?p. x = Var p /\ ptr_covers G tn p u 64
Proof
  strip_tac >>
  `?w. eval_operand x t = SOME w` by
    fs[expr_post_def, expr_val_rel_def] >>
  `val_footprint (ArrayTV (BaseTV (UintT 256)) (Fixed 2)) v1 = 64` by
    (Cases_on `v1` >> simp[val_footprint_def, type_memory_size_def]) >>
  `?p. x = Var p /\ ptr_covers G0 tn0 p t 64` by
    (drule ptr_val_ok_read_covers >>
     simp[is_word_type_def, evaluate_type_def, type_slot_size_def,
          wordsTheory.dimword_def] >> metis_tac[]) >>
  qexists_tac `p` >> simp[] >>
  irule ghost_kept_ptr_covers >> metis_tac[]
QED
