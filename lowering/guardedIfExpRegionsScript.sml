Theory guardedIfExpRegions
Ancestors
  guardedLoweringRegions exprValueFirstRepeat ifExpFirstRepeat firstRepeatStmtScope
  loweringCopyLoopRegions loweringFirstRepeatFragments loweringFirstRepeatCompose
  externalEntryShape exprCallBounds exprLowering context compileEnv emitHelper
  loweringCallBudgetHistory fragExec loweringShapeDefs runtimePeakMemoryCode
  vyperAST venomInst venomState unitShapeDefs list pair arithmetic

Triviality merge_else_extends:
  !xs ys a. cs_extends a (SND (merge_else_edge xs ys a))
Proof
  Induct >> Cases_on `ys` >> simp[merge_else_edge_def, comp_return_def, cs_extends_refl] >>
  rpt gen_tac >> COND_CASES_TAC >>
  fs[comp_return_def, comp_bind_def, comp_ignore_bind_def, fresh_var_def]
  >- (first_x_assum (mp_tac o Q.SPECL [`t`,`a`]) >> Cases_on `merge_else_edge xs t a` >> simp[]) >>
  Cases_on `emit_inst ASSIGN [h] [STRING #"%" (toString a.cs_next_var)]
    (a with cs_next_var := a.cs_next_var + 1)` >>
  rename1 `emit_inst ASSIGN _ _ (a with cs_next_var := a.cs_next_var + 1) = (_,b)` >> simp[] >>
  `cs_extends a (a with cs_next_var := a.cs_next_var + 1)` by
    (irule cs_extends_same_block >> simp[]) >>
  imp_res_tac cs_extends_emit_inst >>
  `cs_extends b (SND (merge_else_edge xs t b))` by simp[] >>
  Cases_on `merge_else_edge xs t b` >> fs[] >> metis_tac[cs_extends_trans]
QED

Triviality merge_then_extends:
  !xs ys a. cs_extends a (SND (merge_then_edge xs ys a))
Proof
  Induct >> Cases_on `ys` >> simp[merge_then_edge_def, comp_return_def, cs_extends_refl] >>
  rpt gen_tac >> rename1 `merge_then_edge (slot::xs) (x::ys) a` >>
  Cases_on `slot` >> simp[merge_then_edge_def, comp_bind_def, comp_ignore_bind_def] >>
  pairarg_tac >> fs[] >>
  imp_res_tac cs_extends_emit_inst >> metis_tac[cs_extends_trans]
QED

Triviality actual_ifexp_body:
  compile_expr ce ty (IfExp ann c t e) =
    compile_expr_body compile_expr bf tf ce ty (IfExp ann c t e)
Proof
  simp[FUN_EQ_THM] >> gen_tac >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  PURE_REWRITE_TAC [compile_expr_body_def, expr_type_def] >>
  simp[LET_THM, lower_value_def, comp_bind_def, expr_child_callback_def]
QED

Theorem compile_ifexp_guarded_region_action:
  guarded_lowering_region_action (compile_expr ce (BaseT BoolT) c) /\
  guarded_lowering_region_action (compile_expr ce ty t) /\
  guarded_lowering_region_action (compile_expr ce ty e) ==>
  guarded_lowering_region_action (compile_expr ce ty (IfExp ann c t e))
Proof
  strip_tac >> simp[guarded_lowering_region_action_def, compile_expr_labels] >>
  gen_tac >> strip_tac >>
  Cases_on `compile_expr ce ty (IfExp ann c t e) a` >>
  rename1 `compile_expr ce ty (IfExp ann c t e) a = (out,z)` >>
  fs[] >> drule_all shaped_compile_expr_targets >> strip_tac >> simp[] >>
  `compile_expr_body compile_expr compile_builtin_dispatch compile_type_builtin_dispatch
     ce ty (IfExp ann c t e) a = (out,z)` by metis_tac[actual_ifexp_body] >>
  drule ifexp_body_emission_split >> strip_tac >>
  Cases_on `compile_expr ce (BaseT BoolT) c a` >>
  rename1 `compile_expr ce (BaseT BoolT) c a = (cond_vv,cond_end)` >>
  `unwrap_value ce cond_vv cond_end = (cond_op,scope)` by
    fs[lower_value_def, comp_bind_def] >>
  `cs_extends cond_end scope /\ cs_extends scope reserve /\ cs_extends reserve head /\
   cs_extends head then_start /\ cs_extends then_start then_value /\
   cs_extends then_value then_adapted /\ cs_extends then_adapted then_move /\
   cs_extends then_move then_reserved /\ cs_extends then_reserved then_closed /\
   cs_extends then_closed else_start /\ cs_extends else_start else_value /\
   cs_extends else_value else_adapted /\ cs_extends else_adapted else_move /\
   cs_extends else_move else_merge /\ cs_extends else_merge else_closed /\
   cs_extends else_closed merged /\ cs_extends merged z` by
    (rpt conj_tac
     >- metis_tac[unwrap_value_labels, pairTheory.SND]
     >- (irule cs_extends_same_block >> simp[])
     >- metis_tac[cs_extends_emit_inst]
     >- metis_tac[cs_extends_new_block, pairTheory.PAIR]
     >- metis_tac[compile_expr_labels, pairTheory.SND]
     >- metis_tac[compile_ifexp_arm_labels, pairTheory.SND]
     >- metis_tac[cs_extends_emit_inst]
     >- (Cases_on `is_word_type ann` >> fs[fresh_label_def, cs_extends_refl] >>
         irule cs_extends_same_block >> gvs[])
     >- metis_tac[cs_extends_emit_inst]
     >- metis_tac[cs_extends_new_block, pairTheory.PAIR]
     >- metis_tac[compile_expr_labels, pairTheory.SND]
     >- metis_tac[compile_ifexp_arm_labels, pairTheory.SND]
     >- metis_tac[cs_extends_emit_inst]
     >- metis_tac[merge_else_extends, pairTheory.SND]
     >- metis_tac[cs_extends_emit_inst]
     >- (Cases_on `is_word_type ann` >> fs[cs_extends_refl] >>
         irule cs_extends_trans >> qexists_tac `SND (new_block then_exit else_closed)` >>
         conj_tac >- metis_tac[cs_extends_new_block, pairTheory.PAIR] >>
         irule cs_extends_trans >>
         metis_tac[merge_then_extends, cs_extends_emit_inst]) >>
     metis_tac[cs_extends_new_block, pairTheory.PAIR]) >>
  `cs_extends else_closed z /\ cs_extends else_value else_closed /\
   cs_extends then_value then_closed /\ cs_extends scope then_value` by
    metis_tac[cs_extends_trans] >>
  `cs_extends else_value z /\ cs_extends then_closed z /\ cs_extends then_value z /\
   cs_extends scope z /\ cs_extends cond_end z` by metis_tac[cs_extends_trans] >>
  `EVERY inst_shape_ok (state_insts cond_end) /\ EVERY inst_shape_ok (state_insts then_value) /\
    EVERY inst_shape_ok (state_insts else_value)` by metis_tac[first_repeat_state_shape_prefix] >>
  qabbrev_tac `cb = \env t exp st.
    if EVERY inst_shape_ok (state_insts (SND (compile_expr env t exp st)))
    then compile_expr env t exp st else (FST (compile_expr env t exp st),st)` >>
  `lowering_copy_region_action (cb ce (BaseT BoolT) c) /\
   lowering_copy_region_action (cb ce ty t) /\ lowering_copy_region_action (cb ce ty e)` by
    (simp[Abbr `cb`] >> metis_tac[guarded_lowering_region_action_on_shaped_output]) >>
  `lower_value cb ce (BaseT BoolT) c a = (cond_op,scope) /\
   cb ce ty t then_start = (then_vv,then_value) /\ cb ce ty e else_start = (else_vv,else_value)` by
    simp[Abbr `cb`, lower_value_def, comp_bind_def] >>
  `!ops. emit_void JMP ops = emit_inst JMP ops []` by simp[emit_void_def, emit_inst_def] >>
  `compile_expr_body cb compile_builtin_dispatch compile_type_builtin_dispatch
     ce ty (IfExp ann c t e) a = (out,z)` by
    (qpat_x_assum `compile_expr_body compile_expr _ _ _ _ _ _ = _` mp_tac >>
     PURE_REWRITE_TAC [compile_expr_body_def, expr_type_def] >>
     Cases_on `is_word_type ann` >>
     gvs[LET_THM, fresh_var_def, fresh_label_def, comp_return_def, comp_bind_def,
         comp_ignore_bind_def] >>
     rpt (pairarg_tac >> gvs[])) >>
  drule_all ifexp_shaped_body_regions_with_targets >> strip_tac >> gvs[] >>
  qpat_assum `!fn. compile_state_ok _ /\ _`
    (strip_assume_tac o Q.SPEC `outfn : ir_function`) >>
  `peak_emit_step {} a scope /\
   bb_succs <|bb_label := scope.cs_current_bb; bb_instructions := scope.cs_current_insts|> = [] /\
   !fn. lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
     (fn with fn_blocks := lowering_fragment_blocks a scope)` by
    (imp_res_tac lower_value_region_action >> fs[lowering_copy_region_action_def] >>
     metis_tac[pairTheory.SND]) >>
  simp[bb_succs_def] >>
  gen_tac >> qpat_x_assum `!fn. compile_state_ok _ /\ _`
    (strip_assume_tac o Q.SPEC `fn : ir_function`) >>
  irule (SIMP_RULE (srw_ss()) []
    (Q.INST [`allowed` |-> `{} : string -> bool`] lowering_open_regions_compose)) >>
  simp[] >> qexists_tac `scope` >> simp[] >>
  fs[peak_emit_step_def, EVERY_MEM] >>
  conj_tac
  >- (rpt strip_tac >>
      `MEM bb (lowering_fragment_blocks a scope)` by
        simp[lowering_fragment_blocks_def, MEM_APPEND, MEM_REVERSE] >>
      mp_tac (Q.INST [`a` |-> `a`, `b` |-> `scope`, `bb` |-> `bb`, `q` |-> `q`]
        lowering_fragment_edge_origin) >>
      impl_tac >- simp[] >> strip_tac >> gvs[] >> metis_tac[]) >>
  rpt strip_tac >>
  qpat_assum `!bb q. MEM bb (lowering_fragment_blocks scope _) /\ _ ==> _`
    (mp_tac o Q.SPECL [`bb`,`q`]) >> simp[]
QED
