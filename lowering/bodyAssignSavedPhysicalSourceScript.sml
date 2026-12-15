(* A retained expression is read at its physical type, even after a target
   changes the source state used by its postcondition. *)
Theory bodyAssignSavedPhysicalSource
Ancestors
  loweringPosts exprValAtBytestringRetag assignBasePtrBoundary
  vyperTypeArgFits valueCopyBytes exprLowering venomState
  annassignRelayoutSource bodyPtrEnvBuiltinsLen bodyPtrDefs compileEnv
  loweringStateRelDefs finite_map arithmetic words vyperTypeSystem ptrDiscipline
  exprSimIfExpCompat[qualified]

Theorem saved_nonword_physical_post:
  ~is_word_type (lowered_value_type ce e) /\
  (post_value_type ce e = lowered_value_type ce e \/
    is_bytestring_type (post_value_type ce e) /\ is_bytestring_type (lowered_value_type ce e)) /\
  type_widens_to (get_tenv cx) (lowered_value_type ce e) (post_value_type ce e) /\
  evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME tv /\ value_has_type tv v /\
  type_memory_bytes ce (lowered_value_type ce e) = type_memory_size tv /\
  0 < type_memory_size tv /\
  expr_val_at ce cx (post_value_type ce e) sa su ee v op z /\
  ptr_val_ok cx (post_value_type ce e) v op G tn z /\
  (~is_word_type (post_value_type ce e) ==> ptr_buf_ok ce e op G z) ==>
  expr_val_at ce cx (lowered_value_type ce e) sa su ee v op z /\
  ?p (w:256 word). op = Var p /\ eval_operand op z = SOME w /\
    ptr_covers G tn p z (type_memory_size tv) /\
    (!m. mem_agree_outside tn.t_mem z.vs_memory m ==> val_in_memory tv v (w2n w) m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~is_word_type (post_value_type ce e)` by metis_tac[is_bytestring_word_type] >>
  drule_all_then (qx_choose_then `pt` strip_assume_tac) type_widens_to_value_has_type >>
  `expr_val_at ce cx (lowered_value_type ce e) sa su ee v op z` by
    (Cases_on `post_value_type ce e = lowered_value_type ce e` >- fs[] >>
     irule expr_val_at_bytestring_retag >> fs[] >>
     qexistsl [`post_value_type ce e`,`pt`] >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `?w. eval_operand op z = SOME w` by
    (qpat_assum `expr_val_at ce cx (lowered_value_type ce e) _ _ _ _ _ _`
      (qspec_then `tv` mp_tac o REWRITE_RULE[expr_val_at_def]) >> simp[] >> metis_tac[]) >>
  `!m. mem_agree_outside tn.t_mem z.vs_memory m ==> val_in_memory pt v (w2n w) m` by
    fs[ptr_val_ok_def,ptr_mem_ok_def] >>
  `op_taint tn op = {}` by fs[ptr_val_ok_def] >>
  `?p. op = Var p /\ ptr_covers G tn p z (type_memory_size tv)` by
    (irule assignBasePtrBoundaryTheory.ptr_buf_ok_read_covers >>
     simp[] >> qexistsl [`ce`,`e`] >> simp[]) >>
  qexistsl [`p`,`w`] >> simp[] >>
  Cases_on `post_value_type ce e = lowered_value_type ce e` >- gvs[] >>
  rpt strip_tac >> irule bytestring_val_in_memory_transfer >> fs[] >>
  qexistsl [`post_value_type ce e`,`lowered_value_type ce e`,`get_tenv cx`,`pt`] >> fs[]
QED

Theorem assigned_nonword_source_floor:
  expr_val_at ce cx ty sa sb es v op s /\ evaluate_type (get_tenv cx) ty = SOME tv /\
  ~is_word_type ty /\ eval_operand op s = SOME w /\ 0 < type_memory_size tv /\
  allocas_from lo s /\
  (!n b cap. local_region ce es.scopes s n b cap /\ 0 < cap ==> lo <= b) ==>
  lo <= w2n w
Proof
  strip_tac >>
  `0 < val_footprint tv v` by
    (Cases_on `is_bytestring_type ty`
     >- (`is_sized_type ty` by
           (qpat_x_assum `is_bytestring_type _` mp_tac >> Cases_on `ty` >>
            simp[is_bytestring_type_def] >> Cases_on `b` >>
            simp[is_bytestring_type_def,is_sized_type_def] >> Cases_on `b'` >>
            simp[is_bytestring_type_def,is_sized_type_def]) >>
         drule_all_then (qspec_then `v` mp_tac) sized_val_footprint_header >> decide_tac) >>
     drule_all_then (qspec_then `v` SUBST1_TAC) exprSimIfExpCompatTheory.nonbytes_evaluated_val_footprint >> simp[]) >>
  qpat_assum `expr_val_at _ _ _ _ _ _ _ _ _`
    (qspec_then `tv` mp_tac o REWRITE_RULE[expr_val_at_def]) >>
  simp[] >> disch_then strip_assume_tac
  >- (qpat_assum `allocas_from lo s` (drule_then mp_tac o REWRITE_RULE[allocas_from_def]) >>
      decide_tac) >>
  `0 < sz` by decide_tac >>
  qpat_assum `!n b cap. local_region ce es.scopes s n b cap /\ _ ==> _`
    (drule_all_then mp_tac) >> decide_tac
QED
