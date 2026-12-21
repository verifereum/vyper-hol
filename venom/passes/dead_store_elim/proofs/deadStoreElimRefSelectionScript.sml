Theory deadStoreElimRefSelection
Ancestors
  deadStoreElimRefDefs deadStoreElimDefs basePtrDefs memLocDefs memSSADefs
  venomInst venomWf venomEffects venomExecProps list rich_list finite_map
  pred_set option

Theorem dse_ref_definition_occurrence:
  MEM (bb, idx, loc) (dse_ref_definition_occurrences cfg ms fn) ==>
  lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
  MEM bb fn.fn_blocks /\ MEM bb.bb_label cfg.cfg_dfs_pre /\
  idx < LENGTH bb.bb_instructions /\
  dse_ref_access_location mem_ssa_get_memory_def ms
    (EL idx bb.bb_instructions).inst_id = SOME loc
Proof
  simp[dse_ref_definition_occurrences_def, MEM_FLAT, MEM_MAP] >>
  strip_tac >> gvs[] >>
  Cases_on `lookup_block label fn.fn_blocks` >> gvs[] >>
  fs[MEM_FLAT, MEM_MAP, MEM_COUNT_LIST] >>
  qpat_x_assum `MEM (bb, idx, loc) _` mp_tac >> gvs[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >>
  gvs[dse_ref_access_location_def, mn_loc_def] >>
  metis_tac[lookup_block_MEM, lookup_block_label]
QED

Theorem dse_ref_candidate_write_shape:
  MEM space [AddrSp_Memory; AddrSp_Storage; AddrSp_Transient] /\
  inst_wf inst /\ inst.inst_opcode <> DLOAD /\ loc <> ml_empty /\
  loc = bp_get_write_location dfg bp inst space /\
  dse_ref_candidate current_dfg space inst loc ==>
  is_memory_def_opcode space inst.inst_opcode /\ inst.inst_outputs = []
Proof
  strip_tac >> gvs[] >>
  Cases_on `inst.inst_opcode` >>
  gvs[bp_get_write_location_def, is_raw_fmp_opcode_def,
      write_effects_def, empty_effects_def, all_effects_def] >>
  gvs[is_memory_def_opcode_def, is_terminator_def, write_effects_def,
      empty_effects_def, all_effects_def] >>
  gvs[dse_ref_candidate_def, effects_in_space_def, write_effects_def,
      read_effects_def, empty_effects_def, all_effects_def, INSERT_SUBSET,
      UNION_SUBSET, ml_is_fixed_def, ml_undefined_def] >>
  gvs[inst_wf_def]
QED

Theorem dse_ref_selected_occurrence:
  !occurrences cfg bp space fn ms aliases index dfg initial id.
    MEM id (SND (FOLDL (dse_ref_consider cfg bp space fn ms aliases index)
                       (dfg, initial) occurrences)) ==>
    MEM id initial \/
    ?bb idx loc current removed.
      MEM (bb, idx, loc) occurrences /\
      (EL idx bb.bb_instructions).inst_id = id /\
      dse_ref_candidate current space (EL idx bb.bb_instructions) loc /\
      ~dse_ref_mem_def_live current cfg bp space fn ms aliases index removed bb idx loc
Proof
  Induct >> simp[] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >> simp[dse_ref_consider_def] >>
  COND_CASES_TAC >> simp[] >> strip_tac >>
  first_x_assum (fn ih => drule (SIMP_RULE (srw_ss()) [] ih)) >>
  simp[] >> metis_tac[]
QED
