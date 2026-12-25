Theory loadElimRoundWf
Ancestors
  loadElimDefs loadElimOriginHelpers loadElimPhiCapture loadElimActionFreshness
  loadElimRoundStructure loadElimTargetWrites venomWf venomInst venomExecSemantics passSharedDefs passTransform list rich_list

Theorem le_phi_ops_well_formed:
  !pairs. phi_well_formed (mk_phi_ops_from_pairs pairs)
Proof
  Induct >> simp[mk_phi_ops_from_pairs_def, phi_well_formed_def] >>
  Cases_on `h` >> simp[mk_phi_ops_from_pairs_def, phi_well_formed_def]
QED

Theorem le_computed_phi_inst_wf:
  compute_phi_action visit_supply m g r k lbl i = SOME (pa,visit_supply') ==>
  inst_wf <| inst_id := pa.pa_phi_id; inst_opcode := PHI;
    inst_operands := pa.pa_phi_ops; inst_outputs := [pa.pa_phi_out]; inst_error_msg := NONE; inst_alloc_pin := NONE |>
Proof
  strip_tac >> drule le_compute_phi_action_certificate >> strip_tac >>
  simp[inst_wf_def, le_phi_ops_well_formed]
QED

Theorem le_collected_phi_inst_wf:
  MEM pa (FST (collect_phi_actions su m ctx g r original fn)) ==>
  inst_wf <| inst_id := pa.pa_phi_id; inst_opcode := PHI;
    inst_operands := pa.pa_phi_ops; inst_outputs := [pa.pa_phi_out]; inst_error_msg := NONE; inst_alloc_pin := NONE |>
Proof
  strip_tac >> drule collect_phi_actions_member >> strip_tac >>
  metis_tac[le_computed_phi_inst_wf]
QED

Theorem le_phis_for_block_inst_wf:
  EVERY inst_wf (phis_for_block (FST (collect_phi_actions su m ctx g r original fn)) lbl)
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule phis_for_block_member >> strip_tac >>
  metis_tac[le_collected_phi_inst_wf]
QED

Theorem le_inst_preserves_inst_wf:
  inst_wf i ==> inst_wf (load_elim_inst ctx actions ll i)
Proof
  strip_tac >>
  Cases_on `load_elim_inst ctx actions ll i = i` >- simp[] >>
  drule_at (Pat `transformed <> inst`) load_elim_inst_changed >>
  disch_then (qspecl_then [`ll`, `ctx`, `actions`] mp_tac) >>
  simp[] >> strip_tac >>
  gvs[inst_wf_def, mk_assign_inst_def, mk_nop_inst_def]
QED

Theorem le_round_preserves_fn_inst_wf:
  fn_inst_wf fn ==> fn_inst_wf (FST (load_elim_one su ctx g result original fn))
Proof
  simp[fn_inst_wf_def] >> rpt strip_tac >>
  qabbrev_tac `collected = collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (fn th => assume_tac (SYM th) >> assume_tac (MATCH_MP le_round_blocks (SYM th))) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[]
  >- (rename1 `MEM inst (phis_for_block _ lbl)` >>
      mp_tac (Q.INST [`m` |-> `MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)`,
                     `r` |-> `result`] le_phis_for_block_inst_wf) >>
      simp[EVERY_MEM] >> metis_tac[]) >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[] >>
  metis_tac[le_inst_preserves_inst_wf]
QED

Theorem le_configured_terminator_classification:
  le_configured_context ctx ==>
  (is_terminator (load_elim_inst ctx actions ll i).inst_opcode <=>
   is_terminator i.inst_opcode)
Proof
  strip_tac >>
  Cases_on `load_elim_inst ctx actions ll i = i` >- simp[] >>
  drule_at (Pat `transformed <> inst`) load_elim_inst_changed >>
  disch_then (qspecl_then [`ll`, `ctx`, `actions`] mp_tac) >>
  simp[] >> strip_tac >>
  gvs[loadElimKeyShapeInvariantTheory.le_configured_context_def,
      memory_config_def, storage_config_def, transient_config_def,
      dload_config_def, calldataload_config_def,
      mk_assign_inst_def, mk_nop_inst_def, is_terminator_def]
QED

Theorem le_mapi_bb_well_formed:
  le_configured_context ctx /\ bb_well_formed bb ==>
  bb_well_formed (bb with bb_instructions :=
    MAPi (\n i. load_elim_inst ctx actions (lats n) i) bb.bb_instructions)
Proof
  strip_tac >>
  `bb.bb_instructions <> []` by gvs[bb_well_formed_def] >>
  `MAPi (\n i. load_elim_inst ctx actions (lats n) i) bb.bb_instructions <> []` by
    (strip_tac >>
     qpat_x_assum `MAPi _ _ = []` (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
     simp[indexedListsTheory.LENGTH_MAPi]) >>
  gvs[bb_well_formed_def, LAST_EL, indexedListsTheory.LENGTH_MAPi,
      indexedListsTheory.EL_MAPi, le_configured_terminator_classification,
      loadElimTargetWritesTheory.le_configured_phi_classification] >>
  `PRE (LENGTH bb.bb_instructions) < LENGTH bb.bb_instructions` by
    (Cases_on `bb.bb_instructions` >> gvs[]) >>
  conj_tac >- simp[indexedListsTheory.EL_MAPi, le_configured_terminator_classification] >>
  conj_tac >> rpt strip_tac >>
  gvs[indexedListsTheory.EL_MAPi, le_configured_terminator_classification,
      loadElimTargetWritesTheory.le_configured_phi_classification] >>
  metis_tac[]
QED

Theorem le_phi_cons_bb_well_formed:
  h.inst_opcode = PHI ==>
  (bb_well_formed (basic_block lbl (h::xs)) <=>
   bb_well_formed (basic_block lbl xs))
Proof
  strip_tac >> Cases_on `xs` >- simp[bb_well_formed_def, is_terminator_def] >>
  simp[bb_well_formed_def, LAST_CONS_cond] >>
  eq_tac
  >- (strip_tac >> simp[] >> conj_tac
      >- (rpt strip_tac >>
          qpat_x_assum `!i. i < _ /\ is_terminator _ ==> _` (qspec_then `SUC i` mp_tac) >> simp[]) >>
      rpt strip_tac >>
      qpat_x_assum `!i j. _` (qspecl_then [`SUC i`, `SUC j`] mp_tac) >> simp[]) >>
  strip_tac >> simp[] >> conj_tac
  >- (rpt strip_tac >> Cases_on `i` >> gvs[is_terminator_def] >> metis_tac[]) >>
  rpt strip_tac >> Cases_on `i` >- simp[] >>
  Cases_on `j` >> gvs[] >> metis_tac[]
QED

Theorem le_phi_list_prepend_bb_well_formed:
  !ys xs. EVERY (\i. i.inst_opcode = PHI) ys /\
    bb_well_formed (basic_block lbl xs) ==>
    bb_well_formed (basic_block lbl (ys ++ xs))
Proof
  Induct >> simp[] >> rpt strip_tac >>
  simp[le_phi_cons_bb_well_formed] >> metis_tac[]
QED

Theorem le_insert_phis_bb_well_formed:
  !xs ys. EVERY (\i. i.inst_opcode = PHI) ys /\
    bb_well_formed (basic_block lbl xs) ==>
    bb_well_formed (basic_block lbl
      (TAKE (phi_prefix_length xs) xs ++ ys ++ DROP (phi_prefix_length xs) xs))
Proof
  Induct >- simp[bb_well_formed_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PHI`
  >- (gvs[phi_prefix_length_def, le_phi_cons_bb_well_formed]) >>
  simp[phi_prefix_length_def] >>
  irule le_phi_list_prepend_bb_well_formed >> simp[]
QED

Theorem le_prepend_bb_well_formed:
  le_configured_context ctx /\ bb_well_formed bb ==>
  bb_well_formed
    (analysis_block_transform_prepend NONE result (load_phi_prepend actions)
      (\ll inst. [load_elim_inst ctx actions ll inst]) bb)
Proof
  strip_tac >> drule_all le_mapi_bb_well_formed >>
  disch_then (qspecl_then [`\n. df_at NONE result bb.bb_label n`, `actions`] mp_tac) >>
  Cases_on `bb` >>
  simp[passTransformTheory.analysis_block_transform_prepend_def,
       load_phi_prepend_def, passSimulationPropsTheory.flat_mapi_singleton] >>
  simp[basic_block_fn_updates] >> strip_tac >>
  irule le_insert_phis_bb_well_formed >>
  simp[phis_for_block_def, EVERY_MAP, EVERY_FILTER]
QED

Triviality le_round_body_bb_wf:
  LIST_REL (\i j. (is_terminator i.inst_opcode <=> is_terminator j.inst_opcode) /\
    (i.inst_opcode = PHI <=> j.inst_opcode = PHI)) bb.bb_instructions body_insts /\
  bb_well_formed bb ==>
  bb_well_formed (basic_block bb.bb_label body_insts)
Proof
  strip_tac >> fs[LIST_REL_EL_EQN, bb_well_formed_def] >>
  `body_insts <> []` by (strip_tac >> Cases_on `bb.bb_instructions` >> gvs[]) >>
  `PRE (LENGTH body_insts) < LENGTH body_insts` by
    (Cases_on `body_insts` >> gvs[]) >>
  `LAST bb.bb_instructions = EL (PRE (LENGTH body_insts)) bb.bb_instructions` by
    simp[LAST_EL] >>
  simp[LAST_EL] >> metis_tac[arithmeticTheory.LESS_TRANS]
QED

Triviality le_round_block_wf:
  le_configured_context ctx /\
  bb_well_formed bb /\
  b.bb_instructions = prefix ++ body_insts /\
  EVERY (\i. i.inst_opcode = PHI) prefix /\
  LIST_REL (\i j. i = j \/ ?graph selected ll.
    j = load_elim_inst (ctx with lctx_dfg := graph) selected ll i)
    bb.bb_instructions body_insts ==>
  bb_well_formed b
Proof
  strip_tac >>
  `LIST_REL (\i j. (is_terminator i.inst_opcode <=> is_terminator j.inst_opcode) /\
    (i.inst_opcode = PHI <=> j.inst_opcode = PHI)) bb.bb_instructions body_insts` by
    (irule LIST_REL_mono >>
     qpat_x_assum `LIST_REL _ _ _` (irule_at Any) >>
     rpt gen_tac >> BETA_TAC >> strip_tac >> simp[] >>
     `le_configured_context (ctx with lctx_dfg := graph)` by fs[loadElimKeyShapeInvariantTheory.le_configured_context_def] >>
     simp[le_configured_terminator_classification, le_configured_phi_classification]) >>
  drule_all le_round_body_bb_wf >> strip_tac >>
  `bb_well_formed (basic_block bb.bb_label (prefix ++ body_insts))` by
    metis_tac[le_phi_list_prepend_bb_well_formed] >>
  qpat_x_assum `bb_well_formed (basic_block _ (_ ++ _))` mp_tac >>
  simp[bb_well_formed_def] >> metis_tac[]
QED

Theorem le_round_wf_from_ids:
  le_configured_context ctx /\ wf_function fn /\
  fn_inst_ids_distinct (FST (load_elim_one su ctx g result original fn)) ==>
  wf_function (FST (load_elim_one su ctx g result original fn))
Proof
  strip_tac >>
  qabbrev_tac `target = FST (load_elim_one su ctx g result original fn)` >>
  qabbrev_tac `collected = collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP le_round_blocks o SYM) >>
  qpat_x_assum `target = FST _`
    (fn th => RULE_ASSUM_TAC (REWRITE_RULE [SYM th]) >> REWRITE_TAC [SYM th]) >>
  strip_tac >>
  `fn_labels target = fn_labels fn /\
   LENGTH target.fn_blocks = LENGTH fn.fn_blocks` by
    fs[fn_labels_def, LIST_EQ_REWRITE, EL_MAP, LIST_REL_EL_EQN] >>
  fs[wf_function_def, fn_has_entry_def, fn_succs_closed_def] >>
  `target.fn_blocks <> []` by
    (strip_tac >> `LENGTH fn.fn_blocks = 0` by gvs[] >> gvs[]) >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[] >>
      irule le_round_block_wf >>
      qexistsl_tac [`x`, `tail`, `ctx`, `phis_for_block collected0 x.bb_label`] >>
      simp[phis_for_block_def, EVERY_MAP, EVERY_FILTER]) >>
  rpt strip_tac >> drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[] >>
  `bb_succs bb = bb_succs x` by
    (irule le_round_block_successors >>
     qexistsl_tac [`ctx`, `phis_for_block collected0 x.bb_label`, `tail`] >>
     simp[phis_for_block_def, EVERY_MAP, EVERY_FILTER]) >>
  metis_tac[]
QED
