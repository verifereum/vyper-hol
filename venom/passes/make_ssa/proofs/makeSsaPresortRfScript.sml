Theory makeSsaPresortRf
Ancestors
  makeSsaRfPipeline makeSsaRfWitness makeSsaRfDomDistinct makeSsaCurrentTreeTrace
  makeSsaCurrentSourceCuts makeSsaCurrentProps makeSsaDefs
  venomInst venomWf venomFnScheduleRunner irSupply list

Theorem make_ssa_presort_rf_certificate:
  wf_function fn /\ all_reachable fn /\ fn_inst_wf fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  current_structural_certificate s fn fn0 s' A H events /\
  lookup_block q fn.fn_blocks = SOME bb /\
  lookup_block q fn0.fn_blocks = SOME final ==>
  ?V d. rf_phase_certificate V bb final d
Proof
  strip_tac >> Cases_on `fn_entry_label fn`
  >- (fs[fn_entry_label_def, entry_block_def, AllCaseEqs()] >>
      Cases_on `fn.fn_blocks` >> fs[wf_function_def, fn_has_entry_def]) >>
  `ALL_DISTINCT (dom_tree_labels
     (current_dom_tree_aux (dom_analyze (cfg_analyze fn) fn)
       (LENGTH (fn_labels fn)) x))` by
    (drule_all rf_current_actual_tree_labels_distinct >>
     simp[current_dom_tree_def]) >>
  fs[current_structural_certificate_def] >>
  qpat_x_assum `fn0 = _` SUBST_ALL_TAC >> fs[] >>
  drule (cj 1 current_tree_trace_projection) >> strip_tac >>
  qmatch_asmsub_abbrev_tac `add_phi_nodes_supply _ _ _ _ _ defs = _` >>
  `ssa_vars_covered s (MAP FST defs)` by
    (simp[Abbr `defs`] >> irule compute_defs_lookup_blocks_vars_covered >>
     fs[ir_supply_covers_fn_def, list_subset_def, ssa_vars_covered_def, fn_ir_vars_def]) >>
  `ALL_DISTINCT (MAP basic_block_bb_label fn.fn_blocks) /\
   ALL_DISTINCT (FLAT (MAP block_ir_inst_ids fn.fn_blocks)) /\
   EVERY (\bb. EVERY inst_wf bb.bb_instructions) fn.fn_blocks /\
   EVERY (\id. MEM id s.irs_used_inst_ids)
     (FLAT (MAP block_ir_inst_ids fn.fn_blocks)) /\
   ssa_vars_covered s (FLAT (MAP block_ir_vars fn.fn_blocks))` by
    (fs[wf_function_def, fn_labels_def, fn_inst_ids_distinct_def,
       lambdify block_ir_inst_ids_def, fn_inst_wf_def, EVERY_MEM,
       ir_supply_covers_fn_def, list_subset_def, fn_ir_inst_ids_def,
       fn_ir_vars_def, ssa_vars_covered_def] >> metis_tac[]) >>
  drule_at (Pat `add_phi_nodes_supply _ _ _ _ _ _ = _`)
    rf_insert_rename_cleanup_certificate >>
  disch_then irule >> simp[] >>
  qexistsl [`renamed`, `ctrs`, `blocks_have_leading_phi fn.fn_blocks`, `q`,
            `s'`, `current_succ_map fn`, `current_dom_tree fn`] >>
  simp[] >> fs[current_dom_tree_def]
QED
