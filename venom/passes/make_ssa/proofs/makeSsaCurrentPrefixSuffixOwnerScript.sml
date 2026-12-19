Theory makeSsaCurrentPrefixSuffixOwner
Ancestors
  makeSsaCurrentWfSsa makeSsaCurrentCertificate makeSsaCurrentLockstepShape
  venomInst venomExecSemantics list

Theorem current_prefix_opcodes_length:
  !xs ys. MAP instruction_inst_opcode xs = MAP instruction_inst_opcode ys ==>
  phi_prefix_length xs = phi_prefix_length ys
Proof
  Induct_on `xs` >- (Cases >> simp[phi_prefix_length_def]) >>
  gen_tac >> Cases_on `ys` >> simp[] >> rpt strip_tac >>
  simp[phi_prefix_length_def] >> metis_tac[]
QED

Theorem current_prefix_collect_length:
  !xs. LENGTH (collect_phis xs) = phi_prefix_length xs
Proof
  Induct >> simp[livenessDefsTheory.collect_phis_def, phi_prefix_length_def] >>
  gen_tac >> Cases_on `h.inst_opcode = PHI` >> simp[]
QED

Theorem current_prefix_actual_endpoint:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\ lookup_block h fn.fn_blocks = SOME old /\
  lookup_block h renamed = SOME new /\ A h = current_block_annotations old pre ==>
  phi_prefix_length new.bb_instructions =
    LENGTH pre + LENGTH (collect_phis old.bb_instructions)
Proof
  strip_tac >> drule_all current_wf_phi_context_block_opcodes >> strip_tac >>
  `LENGTH pre = LENGTH pre'` by
    (qpat_x_assum `A h = current_block_annotations old pre` mp_tac >>
     simp[current_block_annotations_def, current_inserted_annotations_def] >>
     disch_then (mp_tac o Q.AP_TERM `LENGTH`) >> simp[]) >>
  drule current_prefix_opcodes_length >> strip_tac >>
  simp[phi_prefix_length_prepend, current_prefix_collect_length]
QED
