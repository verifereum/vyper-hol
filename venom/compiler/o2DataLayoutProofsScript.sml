Theory o2DataLayoutProofs
Ancestors
  o2DataLayout o1PassLift o1PassContract finite_map unitTransformDefs
  stateEquiv venomExecSemantics venomState passSimulationDefs
  unitLabelMap venomFnScheduleRunnerProps venomCompilerTypes venomInst
  alist list pair pred_set rich_list

Theorem unit_result_rel_with_labels[local]:
  unit_result_rel r (result_with_labels labels r') <=> unit_result_rel r r'
Proof
  Cases_on `r` >> Cases_on `r'` >>
  simp[unit_result_rel_def, result_with_labels_def, observable_equiv_def]
QED

Theorem fold_data_relabels_section[local]:
  !rels ds.
    FOLDL (\section entry. map_unit_data_section [entry] section) ds rels =
    ds with ds_items := MAP
      (\item. case item of
         DataBytes bytes => DataBytes bytes
       | DataLabel l => DataLabel (relabel_label rels l)) ds.ds_items
Proof
  Induct
  >- (simp[relabel_label_def] >>
      `(\item. case item of DataBytes bytes => DataBytes bytes
                         | DataLabel l => DataLabel l) = I`
        by (simp[FUN_EQ_THM] >> Cases >> simp[]) >>
      simp[]) >>
  Cases_on `h` >>
  simp[map_unit_data_section_def, MAP_MAP_o, combinTheory.o_DEF,
       data_section_component_equality] >>
  gen_tac >> irule MAP_CONG >> simp[] >>
  Cases >> simp[map_unit_data_item_def, relabel_label_def, ALOOKUP_def] >>
  Cases_on `q = s` >> simp[]
QED

Theorem apply_unit_data_relabels_items:
  (apply_unit_data_relabels rels unit).cu_data_segment =
  MAP (\ds. ds with ds_items := MAP
        (\item. case item of
           DataBytes bytes => DataBytes bytes
         | DataLabel l => DataLabel (relabel_label rels l)) ds.ds_items)
      unit.cu_data_segment
Proof
  simp[apply_unit_data_relabels_segment, fold_data_relabels_section]
QED

Theorem relabel_label_append[local]:
  relabel_label (xs ++ ys) l = relabel_label ys (relabel_label xs l)
Proof
  simp[relabel_label_def, FOLDL_APPEND]
QED

Theorem relabel_label_in_set[local]:
  !rels l.
    EVERY (\entry. FST entry IN labels /\ SND entry IN labels) rels ==>
    (relabel_label rels l IN labels <=> l IN labels) /\
    (l NOTIN labels ==> relabel_label rels l = l)
Proof
  Induct >> simp[relabel_label_def] >>
  Cases_on `h` >>
  simp[GSYM relabel_label_def] >> metis_tac[]
QED

Theorem relabel_label_commute[local]:
  EVERY (\entry. FST entry IN A /\ SND entry IN A) xs /\
  EVERY (\entry. FST entry IN B /\ SND entry IN B) ys /\
  DISJOINT A B ==>
  relabel_label (xs ++ ys) l = relabel_label (ys ++ xs) l
Proof
  simp[relabel_label_append, DISJOINT_DEF, EXTENSION] >>
  rpt strip_tac >>
  Cases_on `l IN A`
  >- metis_tac[relabel_label_in_set] >>
  Cases_on `l IN B` >> metis_tac[relabel_label_in_set]
QED

Theorem apply_unit_data_relabels_commute:
  EVERY (\entry. FST entry IN A /\ SND entry IN A) xs /\
  EVERY (\entry. FST entry IN B /\ SND entry IN B) ys /\
  DISJOINT A B ==>
  apply_unit_data_relabels (xs ++ ys) unit =
  apply_unit_data_relabels (ys ++ xs) unit
Proof
  simp[compilation_unit_component_equality, apply_unit_data_relabels_context,
       apply_unit_data_relabels_items] >>
  rpt strip_tac >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
  simp[data_section_component_equality] >>
  irule MAP_CONG >> simp[] >> Cases >> simp[] >>
  metis_tac[relabel_label_commute]
QED

Theorem labels_relabeled_entry[local]:
  labels_relabeled unit rels s t ==>
  labels_relabeled unit rels
    (s with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
    (t with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
Proof
  simp[labels_relabeled_def] >> strip_tac >>
  qpat_assum `t = s with vs_labels := t.vs_labels`
    (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp[]
QED

Theorem ctx_relabel_bisim_ctx_sim_fuel:
  ctx_relabel_bisim f unit rels C' /\
  C'.ctx_entry = unit.cu_context.ctx_entry /\
  (!fuel v t. run_context fuel unit.cu_context s <> IntRet v t) /\
  s.vs_vars = FEMPTY /\ ~s.vs_halted /\
  labels_relabeled unit rels s s' /\
  djmp_targets_resolve s.vs_labels unit.cu_context /\
  djmp_targets_resolve s'.vs_labels C' ==>
  ctx_sim_fuel f D unit.cu_context C' s s'
Proof
  strip_tac >> simp[ctx_sim_fuel_def] >> rpt strip_tac >>
  Cases_on `unit.cu_context.ctx_entry` >>
  gvs[run_context_def, terminates_def] >>
  rename1 `unit.cu_context.ctx_entry = SOME name` >>
  Cases_on `lookup_function name unit.cu_context.ctx_functions` >>
  gvs[terminates_def] >>
  rename1 `lookup_function name unit.cu_context.ctx_functions = SOME fn` >>
  fs[ctx_relabel_bisim_def] >> first_x_assum drule >> strip_tac >>
  Cases_on `fn_entry_label fn` >> gvs[run_function_def, terminates_def] >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  qabbrev_tac `entry = s with
    <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  qabbrev_tac `entry' = s' with
    <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `fn_entry_state fn entry` by simp[Abbr`entry`, context_fn_entry_state] >>
  `labels_relabeled unit rels entry entry'` by
    simp[Abbr`entry`, Abbr`entry'`, labels_relabeled_entry] >>
  `entry.vs_labels = s.vs_labels /\ entry'.vs_labels = s'.vs_labels` by
    simp[Abbr`entry`, Abbr`entry'`] >>
  first_x_assum (qspecl_then [`entry`, `entry'`] mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `!n. _ ==> frame_result_rel (run_blocks n _ _ _) _`
    (qspec_then `fuel` mp_tac) >>
  asm_simp_tac std_ss [] >> strip_tac >>
  irule unit_result_rel_dead_result_rel >>
  drule frame_result_rel_unit >> simp[unit_result_rel_with_labels]
QED
