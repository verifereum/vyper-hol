Theory shapedLoweringRegions
Ancestors
  loweringCopyLoopRegions loweringFirstRepeatFragments loweringFirstRepeatCompose
  loweringShapeDefs runtimePeakMemoryCode compileEnv emitHelperProps fragExec
  venomInst venomState unitShapeDefs arithmetic pred_set list pair

Definition shaped_lowering_region_action_def:
  shaped_lowering_region_action m <=>
    !a. compile_state_ok a /\
        bb_succs <|bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts|> = [] ==>
      cs_extends a (SND (m a)) /\ compile_state_ok (SND (m a)) /\
      a.cs_next_label <= (SND (m a)).cs_next_label /\
      EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a (SND (m a))) /\
      bb_succs <|bb_label := (SND (m a)).cs_current_bb;
                 bb_instructions := (SND (m a)).cs_current_insts|> = [] /\
      (EVERY inst_shape_ok (state_insts (SND (m a))) ==>
        peak_emit_step {} a (SND (m a)) /\
        !fn. lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
          (fn with fn_blocks := lowering_fragment_blocks a (SND (m a))))
End

Theorem lowering_copy_region_action_shaped:
  lowering_copy_region_action m ==> shaped_lowering_region_action m
Proof
  simp[lowering_copy_region_action_def, shaped_lowering_region_action_def] >>
  fs[peak_emit_step_def, EVERY_MEM, IN_DIFF] >> metis_tac[]
QED

Theorem shaped_lowering_region_action_bind:
  shaped_lowering_region_action m /\ (!x. shaped_lowering_region_action (f x)) ==>
  shaped_lowering_region_action (comp_bind m f)
Proof
  PURE_REWRITE_TAC [shaped_lowering_region_action_def, comp_bind_def] >>
  strip_tac >> gen_tac >> strip_tac >>
  Cases_on `m a` >> rename1 `m a = (x,b)` >>
  qpat_x_assum `!a. _ ==> cs_extends a (SND (m a)) /\ _` (qspec_then `a` mp_tac) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!x a. _ ==> _` (qspecl_then [`x`,`b`] mp_tac) >> simp[] >> strip_tac >>
  qabbrev_tac `c = SND (f x b)` >>
  `cs_extends a c` by metis_tac[cs_extends_trans] >>
  `a.cs_next_label <= c.cs_next_label /\
   EVERY (\lbl. lbl IN compiler_labels_future a.cs_next_label) (added_labels a c)` by
    (qpat_assum `cs_extends a b` (fn ab => qpat_assum `cs_extends b c` (fn bc =>
      assume_tac (MATCH_MP peak_added_labels_append (CONJ ab bc)))) >>
     simp[EVERY_APPEND] >> imp_res_tac compiler_labels_future_antimono >>
     fs[EVERY_MEM, SUBSET_DEF] >> metis_tac[LESS_EQ_TRANS]) >>
  simp[] >> strip_tac >>
  `EVERY inst_shape_ok (state_insts b)` by
    (qpat_assum `cs_extends b c` (strip_assume_tac o MATCH_MP state_insts_cs_extends) >> gvs[]) >>
  `!fn. peak_emit_step {} a c /\ lowering_loop_regions (COMPL (compiler_labels_future a.cs_next_label))
      (fn with fn_blocks := lowering_fragment_blocks a c)` by
    (gen_tac >> irule lowering_copy_region_compose >> simp[] >> qexists_tac `b` >> simp[]) >>
  metis_tac[]
QED

Theorem shaped_lowering_region_action_ignore_bind:
  shaped_lowering_region_action m /\ shaped_lowering_region_action n ==>
  shaped_lowering_region_action (comp_ignore_bind m n)
Proof
  simp[comp_ignore_bind_def, shaped_lowering_region_action_bind]
QED

Theorem shaped_lowering_region_action_on_shaped_output:
  shaped_lowering_region_action m ==>
  lowering_copy_region_action (\a. if EVERY inst_shape_ok (state_insts (SND (m a)))
    then m a else (FST (m a),a))
Proof
  simp[shaped_lowering_region_action_def, lowering_copy_region_action_def] >>
  strip_tac >> gen_tac >> strip_tac >>
  Cases_on `EVERY inst_shape_ok (state_insts (SND (m a)))` >> simp[] >>
  mp_tac (Q.SPEC `a` (REWRITE_RULE [lowering_copy_region_action_def, comp_return_def]
    lowering_copy_region_action_return)) >> simp[]
QED
