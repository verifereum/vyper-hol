Theory makeSsaPresortNamedCertificate
Ancestors
  makeSsaCurrentWfSsa makeSsaPresortCertificate makeSsaPresortShape
  makeSsaCurrentSourceCuts makeSsaCurrentTreeTrace makeSsaCurrentAllocation
  makeSsaCurrentCleanupShape makeSsaCurrentCertificate makeSsaCurrentProps makeSsaDefs venomWf venomInst irSupply list
  makeSsaCurrentPlacementDefs

Theorem make_ssa_presort_named_certificate:
  wf_function fn /\ all_reachable fn /\ entry_block fn = SOME eb /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') ==>
  ?fn0 A H events V.
    current_structural_certificate s fn fn0 s' A H events /\
    fn' = fn0 with fn_blocks := MAP make_ssa_order_block fn0.fn_blocks /\
    current_history_valid V H /\ current_annotation_separation A /\
    ALL_DISTINCT (MAP current_event_label events) /\
    EVERY (current_event_valid A V) events /\
    EVERY (current_event_names H V) events /\
    EVERY (current_event_trace A H) events /\
    (!ev k j. MEM ev events /\
      k < LENGTH (A (current_event_label ev)) /\
      j < LENGTH (EL k (A (current_event_label ev))) ==>
      current_wf_output_at A H ev k
        (FST (EL j (EL k (A (current_event_label ev))))))
Proof
  strip_tac >> drule_all make_ssa_presort_certificate_exists >> strip_tac >>
  drule_all current_wf_certificate_labels >> strip_tac >>
  qpat_assum `current_structural_certificate _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [current_wf_precleanup_certificate_stages]) >>
  drule_all current_wf_precleanup_names >> strip_tac >>
  `current_annotation_separation A` by
    (qpat_assum `current_wf_precleanup_certificate _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [current_wf_precleanup_certificate_def]) >>
     `LENGTH fn.fn_blocks = LENGTH ins'` by
       metis_tac[add_phi_nodes_supply_labels, LENGTH_MAP] >>
     gvs[] >> irule current_annotation_map_separation >> conj_tac
     >- (irule current_provenance_global_distinct >>
         qexistsl_tac [`fn`,`fn.fn_blocks`] >> conj_tac
         >- fs[wf_function_def, fn_labels_def] >>
         fs[LIST_REL_EL_EQN] >> rpt strip_tac >>
         qexists_tac `EL n ins` >>
         first_x_assum (qspec_then `n` mp_tac) >> gvs[EL_ZIP]) >>
     metis_tac[LIST_REL_LENGTH, LENGTH_ZIP]) >>
  qexistsl_tac [`fn0`,`A`,`H`,`events`,`FLAT (MAP block_ir_vars ins)`] >>
  simp[] >>
  rpt strip_tac >> irule current_wf_precleanup_output_sites >> metis_tac[]
QED

Theorem make_ssa_current_fn_presort_wf_ssa:
  fn_defs_reach_uses fn /\ fn_phi_operands_single_def fn /\
  fn_phis_cover_preds fn /\
  (!bb inst. MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
     inst.inst_opcode = PHI ==>
     ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)) /\
     !l v. MEM (l,v) (phi_pairs inst.inst_operands) ==>
       fn_cfg_edge fn l bb.bb_label) /\
  fn_phi_outputs_single_def fn /\ make_ssa_retained_phis_non_degenerate fn /\
  all_reachable fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') ==>
  ?fn0 A H events.
    fn' = fn0 with fn_blocks := MAP make_ssa_order_block fn0.fn_blocks /\
    wf_function fn0 /\ fn_inst_wf fn0 /\ wf_ssa fn0 /\
    current_structural_certificate s fn fn0 s' A H events
Proof
  strip_tac >>
  `?eb. entry_block fn = SOME eb` by
    (Cases_on `fn.fn_blocks` >> gvs[wf_function_def, fn_has_entry_def, entry_block_def]) >>
  pop_assum strip_assume_tac >>
  drule_all make_ssa_presort_named_certificate >> strip_tac >>
  drule_all current_structural_certificate_wf >> strip_tac >>
  qexistsl_tac [`fn0`, `A`, `H`, `events`] >> simp[] >>
  rewrite_tac[wf_ssa_def] >> conj_tac
  >- (`ALL_DISTINCT (FLAT (MAP (\ev. FLAT (MAP instruction_inst_outputs
        (current_event_renamed_block ev).bb_instructions)) events))` by
       (irule (SRULE [SF ETA_ss] current_wf_events_outputs_distinct) >>
        metis_tac[]) >>
      irule current_wf_certificate_ssa_form >> metis_tac[]) >>
  qpat_x_assum `current_structural_certificate _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[current_wf_precleanup_certificate_stages] >> strip_tac >>
  `current_wf_phi_context s fn renamed s' A H events` by
    (irule current_wf_phi_context_intro >> asm_rewrite_tac[]) >>
  Cases_on `blocks_have_leading_phi fn.fn_blocks` >>
  gvs[simplify_current_phis_if_def]
  >- (irule current_wf_phi_context_cleanup_dominates >> simp[current_cleanup_phis_map] >> metis_tac[]) >>
  irule current_wf_phi_context_no_cleanup_dominates >> metis_tac[]
QED
