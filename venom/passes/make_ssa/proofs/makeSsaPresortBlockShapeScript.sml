Theory makeSsaPresortBlockShape
Ancestors
  makeSsaCurrentLockstepShape makeSsaCurrentWfSsa makeSsaCurrentSourceCuts
  makeSsaCurrentCleanupShape makeSsaCurrentTreeTrace makeSsaCurrentProps makeSsaDefs venomInst venomWf list

Theorem make_ssa_presort_block_shape:
  wf_function fn /\ current_structural_certificate s fn fn0 s' A H events /\
  lookup_block l fn.fn_blocks = SOME bb ==>
  ?bb'. lookup_block l fn0.fn_blocks = SOME bb' /\
    LENGTH bb.bb_instructions <= LENGTH bb'.bb_instructions /\
    phi_prefix_length bb'.bb_instructions <=
      phi_prefix_length bb.bb_instructions +
      (LENGTH bb'.bb_instructions - LENGTH bb.bb_instructions) /\
    (!j. phi_prefix_length bb'.bb_instructions <= j /\
         j < phi_prefix_length bb.bb_instructions +
             (LENGTH bb'.bb_instructions - LENGTH bb.bb_instructions) ==>
         (EL j bb'.bb_instructions).inst_opcode = ASSIGN \/
         (EL j bb'.bb_instructions).inst_opcode = NOP) /\
    !k. phi_prefix_length bb.bb_instructions <= k /\
        k < LENGTH bb.bb_instructions ==>
        (EL (k + (LENGTH bb'.bb_instructions - LENGTH bb.bb_instructions))
            bb'.bb_instructions).inst_opcode =
          (EL k bb.bb_instructions).inst_opcode /\
        (EL (k + (LENGTH bb'.bb_instructions - LENGTH bb.bb_instructions))
            bb'.bb_instructions).inst_id =
          (EL k bb.bb_instructions).inst_id /\
        LENGTH (EL (k + (LENGTH bb'.bb_instructions -
                         LENGTH bb.bb_instructions))
                   bb'.bb_instructions).inst_outputs =
          LENGTH (EL k bb.bb_instructions).inst_outputs
Proof
  rpt strip_tac >>
  qpat_x_assum `current_structural_certificate _ _ _ _ _ _ _` mp_tac >>
  simp[current_structural_certificate_def] >> strip_tac >>
  drule (cj 1 current_tree_trace_projection) >> strip_tac >>
  qpat_x_assum `fn0 = _` SUBST_ALL_TAC >> simp[] >>
  qmatch_asmsub_abbrev_tac `add_phi_nodes_supply s df pm li fn.fn_blocks defs` >>
  qmatch_asmsub_abbrev_tac `rename_current_blocks si rs ins sm dt` >>
  drule_all add_phi_nodes_supply_prefix >> strip_tac >>
  drule add_phi_nodes_supply_labels >> strip_tac >>
  `ALL_DISTINCT (MAP basic_block_bb_label ins)` by
    gvs[wf_function_def, fn_labels_def] >>
  drule_all rename_current_blocks_lookup_signatures >> strip_tac >>
  drule_all simplify_current_phis_if_lookup_shape >>
  disch_then (qspec_then `blocks_have_leading_phi fn.fn_blocks` mp_tac) >>
  strip_tac >>
  rename1 `lookup_block l (simplify_current_phis_if _ _) = SOME out` >>
  qexists `out` >> simp[] >>
  drule instruction_signatures_length >> strip_tac >>
  drule instruction_signatures_prefix >> strip_tac >>
  gvs[phi_prefix_length_prepend] >>
  gen_tac >> strip_tac >>
  qpat_x_assum `MAP _ b''.bb_instructions = _`
    (mp_tac o Q.AP_TERM `EL (k + LENGTH pre)`) >>
  simp[EL_APPEND_EQN, EL_MAP]
QED
