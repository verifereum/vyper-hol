Theory dftPacketRelatedFunctionWf
Ancestors
  dftRunRel dftScheduleOrder dftSsaPreserve dftCorrectness venomWf venomInst
  list sorting

Triviality scheduled_ids_perm:
  !bs cs. LIST_REL dftScheduleOrder$dft_block_rel bs cs ==>
    PERM (FLAT (MAP (\b. MAP (\i. i.inst_id) b.bb_instructions) bs))
         (FLAT (MAP (\b. MAP (\i. i.inst_id) b.bb_instructions) cs))
Proof
  Induct >> Cases_on `cs` >> simp[] >> rpt strip_tac >>
  irule PERM_CONG >> simp[] >>
  metis_tac[dft_block_rel_ids_perm, PERM_SYM]
QED

(* Structural well-formedness uses the schedule, not an instruction-shape
   contract on the source. *)
Theorem dft_packet_related_function_wf:
  dft_fn_rel sf tf /\ tf = dft_fn sf ==> wf_function tf
Proof
  strip_tac >> gvs[dft_fn_rel_def] >>
  drule dftScheduleOrderTheory.dft_block_rel_labels >> strip_tac >>
  simp[wf_function_def] >> rpt conj_tac
  >~ [`ALL_DISTINCT _`] >- gvs[wf_function_def, fn_labels_def]
  >~ [`fn_has_entry _`] >- (gvs[fn_has_entry_def, wf_function_def] >>
                              metis_tac[MAP_EQ_NIL])
  >~ [`!bb. MEM bb _ ==> bb_well_formed bb`]
  >- metis_tac[dft_fn_blocks_well_formed]
  >~ [`fn_inst_ids_distinct _`]
  >- (drule scheduled_ids_perm >> strip_tac >>
      fs[wf_function_def, fn_inst_ids_distinct_def] >>
      metis_tac[ALL_DISTINCT_PERM]) >>
  simp[fn_succs_closed_def] >> rpt strip_tac >>
  drule_all dft_blocks_member_right >> strip_tac >>
  `bb_succs bb = bb_succs bb'` by
    metis_tac[dft_block_rel_succs, bb_inst_ids_distinct, wf_function_def] >>
  gvs[wf_function_def, fn_succs_closed_def, fn_labels_def] >> metis_tac[]
QED
