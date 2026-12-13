Theory concretizePtrPairedEntry
Ancestors
  concretizePtrPairedFields concretizePtrLedgerAlignment
  concretizePtrPairedPrefixProbe concretizePtrMixedPhi
  concretizeStepStructure concretizeStepShape
  concretizeStepRetpc concretizeStageShape venomExecProofs venomExecSemantics venomWf
  concretizePtrPrefixLedger analysisSimProofsBase
  frameHistoryInstructions frameCfgBoundary contextCodegenRel passSimulationDefs
  venomInst unitLabelMapIdentity
  list rich_list arithmetic finite_map

Theorem ptr_ledger_entry_indices:
  ptr_ledger_block_alignment p src tgt indices /\
  (!i j. i < j /\ j < LENGTH src /\ (EL j src).inst_opcode = PHI ==>
    (EL i src).inst_opcode = PHI) ==>
  phi_prefix_length tgt = phi_prefix_length src /\
  (!q. q < phi_prefix_length src ==> EL q indices = q)
Proof
  simp[ptr_ledger_block_alignment_def] >> strip_tac >> conj_tac
  >- (POP_ASSUM_LIST (K ALL_TAC) >> Induct_on `src` >>
      simp[phi_prefix_length_def, concretize_positions_phi]) >>
  rpt strip_tac >> irule EL_COUNT_LIST >>
  metis_tac[phi_prefix_length_le, LESS_LESS_EQ_TRANS]
QED

Theorem ptr_paired_entry_cursor:
  ptr_paired_code R lp positions f g /\
  ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g) /\
  fn_inst_wf f /\ EVERY bb_well_formed f.fn_blocks /\
  (!inst. MEM inst (fn_insts f) /\ inst.inst_opcode = ALLOCA ==>
    IS_SOME (FLOOKUP (lp f) (Allocation inst.inst_id))) /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb /\
  enters_block f s s' /\ enters_block g t t' /\
  a.po_fn = f /\ a.po_state = s' /\
  at.po_fn = g /\ at.po_state = t' /\ active_inst g at.po_inst t' ==>
  ?i. active_inst f i s' /\ ptr_paired_cursor lp (a with po_inst := i) at
Proof
  strip_tac >>
  `s'.vs_current_bb = t'.vs_current_bb /\ s'.vs_prev_bb = t'.vs_prev_bb` by
    metis_tac[enters_block_control_labels] >>
  qpat_assum `enters_block f s s'` (mp_then Any strip_assume_tac enters_block_entry_index) >>
  drule ptr_ledger_alignment_function >>
  disch_then (qspec_then `lp f` strip_assume_tac) >>
  `MEM bbt g.fn_blocks` by fs[ptr_paired_code_def] >>
  `lookup_block s'.vs_current_bb f.fn_blocks = SOME bb /\
   lookup_block t'.vs_current_bb g.fn_blocks = SOME bbt` by
    (conj_tac >> irule MEM_lookup_block >> gvs[fn_labels_def]) >>
  `t'.vs_inst_idx = phi_prefix_length bbt.bb_instructions` by
    (qpat_assum `enters_block g t t'` (mp_then Any strip_assume_tac enters_block_entry_index) >>
     `lookup_block t'.vs_current_bb g.fn_blocks = SOME bb'` by
       (irule MEM_lookup_block >> gvs[fn_labels_def]) >> gvs[]) >>
  `bb_well_formed bb` by fs[EVERY_MEM] >>
  drule ptr_ledger_entry_indices >>
  impl_tac >- fs[bb_well_formed_def] >> strip_tac >>
  `t'.vs_inst_idx < LENGTH bbt.bb_instructions /\
   at.po_inst = EL t'.vs_inst_idx bbt.bb_instructions` by
    (fs[active_inst_def] >>
     `lookup_block t'.vs_current_bb g.fn_blocks = SOME bb'` by
       (irule MEM_lookup_block >> gvs[fn_labels_def]) >> gvs[]) >>
  `s'.vs_inst_idx = t'.vs_inst_idx` by simp[] >>
  `LENGTH indices = LENGTH bb.bb_instructions /\
   LENGTH bbt.bb_instructions = LENGTH bb.bb_instructions` by
    fs[concretizePtrPrefixLedgerTheory.ptr_ledger_block_alignment_def,
       rich_listTheory.LENGTH_COUNT_LIST] >>
  qexists_tac `EL s'.vs_inst_idx bb.bb_instructions` >>
  conj_tac
  >- (simp[active_inst_def] >> qexists_tac `bb` >> simp[]) >>
  simp[ptr_paired_cursor_def] >>
  qexistsl_tac [`bb`, `indices`] >> simp[] >> metis_tac[]
QED
