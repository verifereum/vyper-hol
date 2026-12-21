Theory firstRepeatCarry
Ancestors
  firstRepeatCfg firstRepeatPhi simplifyCfgDataflow simplifyCfgMergeStatic cfgTransform
  venomInst venomWf list rich_list arithmetic

Triviality num_preds_filter_edges:
  ALL_DISTINCT (fn_labels func) ==>
  num_preds func lbl = LENGTH (FILTER (\src. fn_cfg_edge func src lbl) (fn_labels func))
Proof
  rw[num_preds_def, block_preds_def, fn_labels_def, FILTER_MAP, combinTheory.o_DEF] >>
  AP_TERM_TAC >> simp[FILTER_EQ, fn_cfg_edge_def] >>
  rpt strip_tac >> eq_tac >> strip_tac
  >- metis_tac[] >>
  qpat_x_assum `ALL_DISTINCT _` mp_tac >>
  simp[EL_ALL_DISTINCT_EL_EQ, EL_MAP] >>
  rpt strip_tac >>
  qpat_x_assum `MEM _ func.fn_blocks` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  qpat_x_assum `MEM _ func.fn_blocks` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  gvs[] >> metis_tac[]
QED

Theorem num_preds_same_labels_mono:
  fn_labels func' = fn_labels func /\ ALL_DISTINCT (fn_labels func) /\
  (!src. fn_cfg_edge func' src lbl ==> fn_cfg_edge func src lbl) ==>
  num_preds func' lbl <= num_preds func lbl
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels func')` by simp[] >>
  simp[num_preds_filter_edges] >> irule LENGTH_FILTER_LEQ_MONO >> simp[]
QED

Theorem fn_first_repeat_label_edge_mono:
  fn_entry_label func' = fn_entry_label func /\
  (!src dst. fn_cfg_edge func' src dst ==> fn_cfg_edge func src dst) /\
  fn_first_repeat_label func' lbl ==>
  fn_first_repeat_label func lbl
Proof
  rw[fn_first_repeat_label_def] >> metis_tac[is_fn_path_edge_mono]
QED

Theorem fn_first_repeat_carry:
  fn_labels func' = fn_labels func /\ ALL_DISTINCT (fn_labels func) /\
  (!src dst. fn_cfg_edge func' src dst ==> fn_cfg_edge func src dst) /\
  (!bb' inst'.
     MEM bb' func'.fn_blocks /\ MEM inst' bb'.bb_instructions /\
     inst'.inst_opcode = PHI ==>
     ?bb inst.
       MEM bb func.fn_blocks /\ bb.bb_label = bb'.bb_label /\
       MEM inst bb.bb_instructions /\ inst.inst_opcode = PHI /\
       inst.inst_operands = inst'.inst_operands /\
       inst.inst_outputs = inst'.inst_outputs) /\
  fn_first_repeat_preds_bounded func /\
  fn_first_repeat_phis_non_degenerate func ==>
  fn_first_repeat_preds_bounded func' /\
  fn_first_repeat_phis_non_degenerate func'
Proof
  strip_tac >>
  `fn_entry_label func' = fn_entry_label func` by simp[scfg_entry_labels] >>
  `!lbl. fn_first_repeat_label func' lbl ==> fn_first_repeat_label func lbl` by
    metis_tac[fn_first_repeat_label_edge_mono] >>
  conj_tac
  >- (fs[fn_first_repeat_preds_bounded_def] >>
      metis_tac[num_preds_same_labels_mono, LESS_EQ_TRANS]) >>
  fs[fn_first_repeat_phis_non_degenerate_def] >> rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  metis_tac[]
QED
