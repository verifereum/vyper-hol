Theory guardedLoweringRegions
Ancestors
  loweringCopyLoopRegions loweringFirstRepeatFragments loweringFirstRepeatCompose firstRepeatTargetScope
  loweringShapeDefs runtimePeakMemoryCode loweringCallBudgetHistory compileEnv emitHelper emitHelperProps fragExec
  venomInst venomState unitShapeDefs arithmetic pred_set list pair

Definition guarded_lowering_region_action_def:
  guarded_lowering_region_action m <=>
    (!a. cs_extends a (SND (m a))) /\
    !a. compile_state_ok a /\
        bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] /\
        EVERY inst_shape_ok (state_insts (SND (m a))) ==>
      peak_emit_step {} a (SND (m a)) /\
      bb_succs <|bb_label := (SND (m a)).cs_current_bb;
                 bb_instructions := (SND (m a)).cs_current_insts|> = [] /\
      !fn. lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
        (fn with fn_blocks := lowering_fragment_blocks a (SND (m a)))
End

Theorem lowering_copy_region_action_guarded:
  lowering_copy_region_action m /\ (!a. cs_extends a (SND (m a))) ==>
  guarded_lowering_region_action m
Proof
  simp[lowering_copy_region_action_def, guarded_lowering_region_action_def] >> metis_tac[]
QED

Theorem guarded_lowering_region_action_bind:
  guarded_lowering_region_action m /\ (!x. guarded_lowering_region_action (f x)) ==>
  guarded_lowering_region_action (comp_bind m f)
Proof
  PURE_REWRITE_TAC [guarded_lowering_region_action_def, comp_bind_def] >>
  strip_tac >> conj_tac >> gen_tac >>
  Cases_on `m a` >> rename1 `m a = (x,b)` >> simp[]
  >- metis_tac[cs_extends_trans, pairTheory.SND] >>
  strip_tac >> qabbrev_tac `c = SND (f x b)` >>
  `cs_extends b c` by simp[Abbr `c`] >>
  `EVERY inst_shape_ok (state_insts b)` by
    (drule state_insts_cs_extends >> strip_tac >> fs[]) >>
  `peak_emit_step {} a b /\
    bb_succs <|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts|> = [] /\
    !fn. lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks a b)` by metis_tac[pairTheory.SND] >>
  `compile_state_ok b` by fs[peak_emit_step_def] >>
  `peak_emit_step {} b c /\
    bb_succs <|bb_label := c.cs_current_bb; bb_instructions := c.cs_current_insts|> = [] /\
    !fn. lowering_loop_regions (COMPL (compiler_labels_future b.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks b c)` by
    metis_tac[markerTheory.Abbrev_def] >>
  `!fn. peak_emit_step {} a c /\ lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks a c)` by
    (gen_tac >> irule lowering_copy_region_compose >> simp[] >> qexists_tac `b` >> simp[]) >>
  metis_tac[]
QED

Theorem guarded_lowering_region_action_ignore_bind:
  guarded_lowering_region_action m /\ guarded_lowering_region_action n ==>
  guarded_lowering_region_action (comp_ignore_bind m n)
Proof
  simp[comp_ignore_bind_def, guarded_lowering_region_action_bind]
QED

Theorem guarded_lowering_region_action_on_shaped_output:
  guarded_lowering_region_action m ==>
  lowering_copy_region_action (\a. if EVERY inst_shape_ok (state_insts (SND (m a)))
    then m a else (FST (m a),a))
Proof
  simp[guarded_lowering_region_action_def, lowering_copy_region_action_def] >>
  strip_tac >> gen_tac >> strip_tac >>
  Cases_on `EVERY inst_shape_ok (state_insts (SND (m a)))` >> simp[] >>
  mp_tac (Q.SPEC `a` (REWRITE_RULE [lowering_copy_region_action_def, comp_return_def]
    lowering_copy_region_action_return)) >> simp[]
QED

Theorem guarded_lowering_region_action_emit_inst:
  (!id. extend_window_targets (mk_inst id opc ops outs) = []) ==>
  guarded_lowering_region_action (emit_inst opc ops outs)
Proof
  strip_tac >> simp[guarded_lowering_region_action_def] >> conj_tac
  >- (gen_tac >> irule cs_extends_same_block >>
      simp[emit_inst_def, comp_bind_def, fresh_id_def, emit_def]) >>
  gen_tac >> strip_tac >>
  qabbrev_tac `z = SND (emit_inst opc ops outs a)` >>
  `emit_inst opc ops outs a = ((),z)` by
    (simp[Abbr `z`] >> Cases_on `emit_inst opc ops outs a` >>
     simp[oneTheory.one]) >>
  drule emit_inst_extends >> strip_tac >>
  `state_insts z = state_insts a ++ [mk_inst a.cs_next_id opc ops outs]` by
    simp[state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC] >>
  `inst_shape_ok (mk_inst a.cs_next_id opc ops outs)` by fs[EVERY_APPEND] >>
  `get_successors (mk_inst 0 opc ops []) = []` by
    (drule inst_shape_ok_full_targets >> simp[get_successors_def, mk_inst_def]) >>
  drule lowering_copy_region_action_emit_inst >>
  simp[lowering_copy_region_action_def] >>
  disch_then (qspecl_then [`outs`,`a`] mp_tac) >> simp[Abbr `z`]
QED
