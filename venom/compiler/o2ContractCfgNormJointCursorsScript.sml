Theory o2ContractCfgNormJointCursors
Ancestors
  o2DataLabelRefs
  o2CfgNormShape o2DataLayout
  o2ContractCfgNormCursors
  o1ContractCfgNorm o1PassContract o1PassLift
  cfgNormSupplySim cfgNormDefs frameJointTransition frameOriginHistory
  venomExecSemantics venomExecProofs venomStepProps venomInst venomState
  venomWf venomWfProps unitShapeDefs unitTransformDefs stateFrame
  ptrDiscipline contextCodegenRel ctxLookupAgreeHelpers
  list rich_list finite_map arithmetic pair option

Theorem cfg_norm_schedule_list_o2[local]:
  LIST_REL (\sf tf. ?s t rows.
    o2_cfg_split_trace P (s,sf) cs.vs_labels rows (t,tf) v.vs_labels /\
    sf.fn_name = tf.fn_name /\ fn_entry_label sf = fn_entry_label tf /\
    LENGTH (cfg_rows_rounds (s,sf) rows) = SUC (LENGTH tf.fn_blocks - LENGTH sf.fn_blocks) /\
    (?s0 t0. cfg_norm_function_supply s0 sf =
       SOME (tf,cfg_rounds_relabels (cfg_rows_rounds (s,sf) rows),t0)) /\
    (!l. MEM l (fn_labels tf) ==>
      relabel_label rels l = relabel_label (cfg_rounds_relabels (cfg_rows_rounds (s,sf) rows)) l))
    fs gs ==>
  ?schedules.
    MAP FST schedules = fs /\ MAP (FST o SND) schedules = gs /\
    EVERY (\(sf,tf,rs).
      ?s t rows.
        o2_cfg_split_trace P (s,sf) cs.vs_labels rows (t,tf) v.vs_labels /\
        rs = cfg_rows_rounds (s,sf) rows /\
        (?s0 t0. cfg_norm_function_supply s0 sf = SOME (tf,cfg_rounds_relabels rs,t0)) /\
        (!l. MEM l (fn_labels tf) ==>
             relabel_label rels l = relabel_label (cfg_rounds_relabels rs) l) /\
        sf.fn_name = tf.fn_name /\ fn_entry_label sf = fn_entry_label tf /\
        LENGTH rs = SUC (LENGTH tf.fn_blocks - LENGTH sf.fn_blocks) /\
        !C seed v' inst.
          fn_entry_state sf seed /\ seed.vs_labels = cs.vs_labels /\
          enters_block tf (seed with vs_labels := v.vs_labels) v' /\
          active_inst tf inst v' ==>
          ?cur first a w.
            cfg_norm_cursors_o2 P C rs cur /\
            LAST cur = ((inst,w),NONE) /\ w = v' with vs_labels := w.vs_labels /\
            o2_cfg_maps P (o2_cfg_djmp_targets tf) I w.vs_labels v.vs_labels /\
            HD cur = ((first,a),NONE) /\ enters_block sf seed a)
      schedules
Proof
  qid_spec_tac `gs` >> Induct_on `fs` >> Cases_on `gs` >>
  simp[] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  rename1 `o2_cfg_split_trace P (s,sf) cs.vs_labels rows (dst,tf) v.vs_labels` >>
  qexists_tac `(sf,tf,cfg_rows_rounds (s,sf) rows)::schedules` >>
  simp[] >> qexistsl_tac [`s`,`dst`,`rows`] >> simp[] >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `v'.vs_labels = v.vs_labels` by (drule o1FrameLockstepTheory.enters_block_labels >> simp[]) >>
  `o2_cfg_split_trace P (s,sf) seed.vs_labels rows (dst,tf) v'.vs_labels` by simp[] >>
  `enters_block tf (seed with vs_labels := v'.vs_labels) v'` by simp[] >>
  qpat_assum `o2_cfg_split_trace _ _ seed.vs_labels _ _ v'.vs_labels`
    (mp_then Any mp_tac cfg_norm_function_supply_cursors_o2) >>
  simp[] >> metis_tac[]
QED

Theorem cfg_norm_joint_cursors_initial_o2:
  cfg_norm_stage_step unit8 relss unit9.cu_context /\ unit_data_refs_ok unit8 /\
  EVERY wf_ssa unit8.cu_context.ctx_functions /\
  EVERY fn_inst_wf unit8.cu_context.ctx_functions /\
  EVERY wf_function unit8.cu_context.ctx_functions /\
  EVERY first_block_no_preds unit8.cu_context.ctx_functions /\
  ALL_DISTINCT (MAP (\fn. fn.fn_name) unit8.cu_context.ctx_functions) /\
  cfg_entry_pair_at ShapeO2 (unit8,unit9) (FLAT relss)
    unit8.cu_context unit9.cu_context vs8 vs9 /\
  vs8.vs_vars = FEMPTY /\ ~vs8.vs_halted /\
  vs9.vs_vars = FEMPTY /\ ~vs9.vs_halted /\
  joint_initial vs8 unit8.cu_context q8 /\ joint_initial vs9 unit9.cu_context q9 ==>
  ?schedules current.
    cfg_norm_joint_cursors_o2 unit8 (FLAT relss) unit9.cu_context
      (schedules,current,[]) q8 q9
Proof
  strip_tac >>
  fs[cfg_entry_pair_at_def, unit_data_layout_def] >>
  `unit9.cu_context.ctx_entry = unit8.cu_context.ctx_entry /\
   LENGTH unit9.cu_context.ctx_functions = LENGTH unit8.cu_context.ctx_functions` by
    fs[cfg_norm_stage_step_def] >>
  `LIST_REL (\sf tf. ?s t rows.
    o2_cfg_split_trace (o2_cfg_protected unit8) (s,sf) vs8.vs_labels rows
      (t,tf) vs9.vs_labels /\
    sf.fn_name = tf.fn_name /\ fn_entry_label sf = fn_entry_label tf /\
    LENGTH (cfg_rows_rounds (s,sf) rows) = SUC (LENGTH tf.fn_blocks - LENGTH sf.fn_blocks) /\
    (?s0 t0. cfg_norm_function_supply s0 sf =
       SOME (tf,cfg_rounds_relabels (cfg_rows_rounds (s,sf) rows),t0)) /\
    (!l. MEM l (fn_labels tf) ==>
      relabel_label (FLAT relss) l = relabel_label (cfg_rounds_relabels (cfg_rows_rounds (s,sf) rows)) l))
    unit8.cu_context.ctx_functions unit9.cu_context.ctx_functions` by
    (simp[LIST_REL_EL_EQN] >> qx_gen_tac `i` >> strip_tac >>
     drule_all o2_cfg_norm_stage_cursor_rounds >> strip_tac >>
     `?s0 t0. cfg_norm_function_supply s0 (EL i unit8.cu_context.ctx_functions) =
       SOME (EL i unit9.cu_context.ctx_functions, EL i relss,t0)` by
       (qpat_assum `cfg_norm_stage_step _ _ _`
          (mp_tac o REWRITE_RULE [cfg_norm_stage_step_def]) >>
        strip_tac >> first_x_assum (qspec_then `i` mp_tac) >> simp[] >> metis_tac[]) >>
     qexistsl_tac [`s`,`t`,`rows`] >> simp[] >>
     drule cfg_norm_function_supply_identity >> strip_tac >> simp[] >>
     conj_tac >- metis_tac[] >>
     rpt strip_tac >> irule cfg_norm_stage_step_relabel_owner >>
     qexistsl_tac [`unit9.cu_context`,`unit8`] >> simp[]) >>
  dxrule cfg_norm_schedule_list_o2 >> strip_tac >>
  gvs[joint_initial_cases] >>
  `LIST_REL (\sf tf. ?rs. MEM (sf,tf,rs) schedules)
     unit8.cu_context.ctx_functions unit9.cu_context.ctx_functions` by
    (qpat_assum `MAP FST schedules = _` (SUBST1_TAC o SYM) >>
     qpat_assum `MAP (FST o SND) schedules = _` (SUBST1_TAC o SYM) >>
     simp[LIST_REL_EL_EQN, EL_MAP] >> qx_gen_tac `idx` >> strip_tac >>
     qexists_tac `SND (SND (EL idx schedules))` >>
     simp[] >> metis_tac[EL_MEM]) >>
  qpat_assum `LIST_REL (\sf tf. ?rs. MEM (sf,tf,rs) schedules) _ _`
    (mp_then Any mp_tac list_rel_lookup_function) >>
  (impl_tac >- (simp[] >> rpt strip_tac >>
    qpat_assum `EVERY _ schedules` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
    disch_then drule >> simp[] >> metis_tac[])) >>
  disch_then (qspec_then `name` mp_tac) >> simp[] >> strip_tac >>
  qpat_assum `EVERY _ schedules` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then drule >> simp[] >> strip_tac >>
  suspend "entry"
QED

Resume cfg_norm_joint_cursors_initial_o2[entry]:
  qpat_x_assum `lbl = lbl'` (SUBST_ALL_TAC o SYM) >>
  qabbrev_tac `seed8 = vs8 with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `fn_entry_state fn seed8 /\ seed8.vs_labels = vs8.vs_labels` by
    simp[Abbr `seed8`, fn_entry_state_def] >>
  `enters_block fn' (seed8 with vs_labels := vs9.vs_labels) s1'` by
    (`vs9 = vs8 with vs_labels := vs9.vs_labels` by fs[labels_relabeled_def] >>
     qpat_x_assum `enters_block fn' _ s1'` mp_tac >>
     pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[Abbr `seed8`]) >>
  first_x_assum (qspecl_then [`unit8.cu_context`,`seed8`,`s1'`,`inst'`] mp_tac) >>
  simp[] >> strip_tac >>
  `a = s1` by gvs[enters_block_def] >>
  `active_inst fn first s1` by
    (`?m tl. cfg_rows_rounds (s,fn) rows = (s,fn,m)::tl` by
       (namedCases_on `rows` ["", "row rest"] >- simp[cfg_rows_rounds_def] >>
        PairCases_on `row` >> simp[cfg_rows_rounds_def]) >>
     qpat_x_assum `cfg_norm_cursors_o2 _ _ _ cur` mp_tac >>
     simp[Once cfg_norm_cursors_o2_cases] >> rpt strip_tac >> gvs[]) >>
  `wf_function fn` by
    (qpat_assum `lookup_function name unit8.cu_context.ctx_functions = SOME fn`
       (mp_then Any assume_tac lookup_function_MEM) >> fs[EVERY_MEM]) >>
  `first = inst` by
    (gvs[active_inst_def, wf_function_def, fn_labels_def] >>
     imp_res_tac MEM_lookup_block >> gvs[]) >>
  `s1.vs_labels = vs8.vs_labels /\ s1'.vs_labels = vs9.vs_labels` by
    (imp_res_tac o1FrameLockstepTheory.enters_block_labels >> fs[Abbr `seed8`]) >>
  qexistsl_tac [`schedules`,`(rs,cur)`] >>
  simp[cfg_norm_joint_cursors_o2_def] >>
  fs[labels_relabeled_def]
QED

Finalise cfg_norm_joint_cursors_initial_o2
