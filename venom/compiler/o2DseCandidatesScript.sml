Theory o2DseCandidates
Ancestors
  deadStoreElimRefDefs deadStoreElimDefs deadStoreElimRefSelection
  deadStoreElimStructure o2DseLivenessPath unitShapeDefs
  memSSAProofs venomWfProps venomExecProps passTransform passSharedDefs
  dfgDefs cfgDefs basePtrDefs dominatorDefs venomWf venomInst memSSADefs memLocDefs
  list rich_list finite_map option pred_set

Triviality dse_ref_access_location_bind:
  dse_ref_access_location get ms id =
  OPTION_MAP mn_loc (OPTION_BIND (get ms id) (FLOOKUP ms.ms_nodes))
Proof
  simp[dse_ref_access_location_def] >> Cases_on `get ms id` >> simp[]
QED

Theorem dse_ref_round_selected_properties[local]:
  wf_function fn /\ fn_inst_wf fn /\
  EVERY (\inst. inst.inst_opcode <> DLOAD) (fn_insts fn) /\
  MEM space [AddrSp_Memory; AddrSp_Storage; AddrSp_Transient] /\
  cfg = cfg_analyze fn /\ bp = bp_analyze cfg fn /\
  ms = mem_ssa_build cfg dom bp fn space /\
  (aliases, index) = dse_ref_access_index (dfg_build_function fn) bp space fn /\
  MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
  EL idx bb.bb_instructions = inst /\
  MEM inst.inst_id
    (SND (FOLDL (dse_ref_consider cfg bp space fn ms aliases index)
           (dfg_build_function fn, []) (dse_ref_definition_occurrences cfg ms fn))) /\
  loc = bp_get_write_location (dfg_build_function fn) bp inst space ==>
  is_memory_def_opcode space inst.inst_opcode /\ inst.inst_outputs = [] /\
  effects_in_space space inst /\ (ml_is_fixed loc \/ IS_SOME loc.ml_alloca) /\
  ~dse_mem_def_live_with_rerun cfg FEMPTY bp loc space fn bb idx
Proof
  strip_tac >>
  drule dse_ref_selected_occurrence >> simp[] >> strip_tac >>
  drule dse_ref_definition_occurrence >> strip_tac >>
  rename1 `MEM (selected_block, selected_idx, selected_loc) _` >>
  `bb = selected_block /\ idx = selected_idx` by
    (irule wf_instruction_occurrence_unique >> simp[] >>
     qexists_tac `fn` >> simp[]) >>
  qpat_x_assum `bb = selected_block` SUBST_ALL_TAC >>
  qpat_x_assum `idx = selected_idx` SUBST_ALL_TAC >>
  rename1 `MEM (bb, idx, selected_loc) _` >>
  qpat_x_assum `EL idx _ = inst` (SUBST_ALL_TAC o SYM) >>
  `MEM (EL idx bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM] >>
  `selected_loc = bp_get_write_location (dfg_build_function fn) bp
        (EL idx bb.bb_instructions) space /\ selected_loc <> ml_empty` by
    (mp_tac (Q.SPECL [`bp`, `space`, `fn`, `bb`, `EL idx bb.bb_instructions`]
       mem_ssa_build_access_locations) >>
     impl_tac >- simp[] >>
     disch_then (qspec_then `dom`
       (mp_tac o AP_TERM ``SND : mem_loc option # mem_loc option -> mem_loc option``)) >>
     simp[GSYM dse_ref_access_location_bind] >> strip_tac >> gvs[]) >>
  `inst_wf (EL idx bb.bb_instructions) /\ (EL idx bb.bb_instructions).inst_opcode <> DLOAD` by
    (fs[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff, EVERY_MEM] >>
     metis_tac[]) >>
  `is_memory_def_opcode space (EL idx bb.bb_instructions).inst_opcode /\
   (EL idx bb.bb_instructions).inst_outputs = []` by
    metis_tac[dse_ref_candidate_write_shape] >>
  mp_tac (Q.SPECL [`space`, `fn`, `bb`, `idx`, `cfg`, `dfg_build_function fn`, `bp`,
    `ms`, `aliases`, `index`, `selected_loc`, `current`, `removed`]
    dse_round_patched_dead_implies_member_dead) >>
  impl_tac >- (rpt conj_tac >> simp[] >> metis_tac[]) >>
  strip_tac >> gvs[dse_ref_candidate_def, IS_SOME_EQ_NOT_NONE] >> metis_tac[]
QED

Triviality dse_nop_wf[simp]:
  inst_wf (mk_nop_inst inst)
Proof
  simp[mk_nop_inst_def, inst_wf_def]
QED

Theorem dse_ref_round_adapter:
  wf_function fn /\ fn_inst_wf fn /\
  EVERY (\inst. inst.inst_opcode <> DLOAD) (fn_insts fn) /\
  MEM space [AddrSp_Memory; AddrSp_Storage; AddrSp_Transient] /\
  cfg = cfg_analyze fn /\ bp = bp_analyze cfg fn ==>
  ?ids next.
    dse_ref_round cfg dom bp space (fn, [], changed) = (next, [], ids <> {}) /\
    next = dse_single_pass ids space fn /\
    (!bb idx inst.
      MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
      EL idx bb.bb_instructions = inst /\ inst.inst_id IN ids ==>
      is_memory_def_opcode space inst.inst_opcode /\ inst.inst_outputs = [] /\
      effects_in_space space inst /\
      (ml_is_fixed (bp_get_write_location (dfg_build_function fn) bp inst space) \/
       IS_SOME (bp_get_write_location (dfg_build_function fn) bp inst space).ml_alloca) /\
      ~dse_mem_def_live_with_rerun cfg FEMPTY bp
        (bp_get_write_location (dfg_build_function fn) bp inst space) space fn bb idx) /\
    wf_function next /\ fn_inst_wf next /\
    EVERY (\inst. inst.inst_opcode <> DLOAD) (fn_insts next) /\
    cfg_analyze next = cfg /\ bp_analyze cfg next = bp
Proof
  strip_tac >>
  qabbrev_tac `dfg = dfg_build_function fn` >>
  qabbrev_tac `ms = mem_ssa_build cfg dom bp fn space` >>
  Cases_on `dse_ref_access_index dfg bp space fn` >>
  rename1 `dse_ref_access_index dfg bp space fn = (aliases, index)` >>
  qabbrev_tac `selection = FOLDL (dse_ref_consider cfg bp space fn ms aliases index)
    (dfg, []) (dse_ref_definition_occurrences cfg ms fn)` >>
  PairCases_on `selection` >> rename1 `Abbrev ((next_dfg, removed) = _)` >>
  qexists_tac `set removed` >> qexists_tac `dse_single_pass (set removed) space fn` >>
  `!bb idx inst.
      MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
      EL idx bb.bb_instructions = inst /\ MEM inst.inst_id removed ==>
      is_memory_def_opcode space inst.inst_opcode /\ inst.inst_outputs = [] /\
      effects_in_space space inst /\
      (ml_is_fixed (bp_get_write_location dfg bp inst space) \/
       IS_SOME (bp_get_write_location dfg bp inst space).ml_alloca) /\
      ~dse_mem_def_live_with_rerun cfg FEMPTY bp
        (bp_get_write_location dfg bp inst space) space fn bb idx` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`aliases` |-> `aliases`, `index` |-> `index`, `dom` |-> `dom`,
       `ms` |-> `ms`, `loc` |-> `bp_get_write_location dfg bp inst space`]
       dse_ref_round_selected_properties) >>
     fs[Abbr `dfg`, Abbr `ms`] >>
     qpat_assum `Abbrev ((next_dfg, removed) = _)`
       (fn th => simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])) >>
  `!inst. MEM inst (fn_insts fn) /\ MEM inst.inst_id removed ==>
      is_memory_def_opcode space inst.inst_opcode /\ inst.inst_outputs = []` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[MEM_EL]) >>
  conj_tac >-
    (gvs[dse_ref_round_def, dse_single_pass_def, LET_THM, Abbr `dfg`, Abbr `ms`,
         function_map_transform_def, ir_function_component_equality] >>
     irule MAP_CONG >> simp[] >> qx_gen_tac `bb` >> strip_tac >>
     simp[block_map_transform_def, basic_block_component_equality] >> irule MAP_CONG >> simp[] >>
     qx_gen_tac `inst` >> strip_tac >>
     Cases_on `MEM inst.inst_id removed` >>
     fs[dse_inst_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  simp[dse_single_pass_preserves_wf, cfg_analyze_dse_single_pass] >>
  conj_tac >- metis_tac[] >>
  `bp_analyze cfg (dse_single_pass (set removed) space fn) = bp` by
    (simp[] >> irule bp_analyze_dse_single_pass >> simp[]) >>
  simp[] >>
  qpat_x_assum `MEM space _` kall_tac >>
  conj_tac
  >- (fs[fn_inst_wf_def, dse_single_pass_def, function_map_transform_def,
         block_map_transform_def, MEM_MAP] >>
      rpt strip_tac >> gvs[MEM_MAP] >>
      rename1 `MEM original bb.bb_instructions` >>
      qpat_assum `!b i. MEM b _ /\ MEM i _ ==> inst_wf i`
        (qspecl_then [`bb`, `original`] mp_tac) >> simp[] >> rw[dse_inst_def]) >>
  fs[fn_insts_def, EVERY_MEM, MEM_fn_insts_blocks_iff, dse_single_pass_def,
     function_map_transform_def, block_map_transform_def, MEM_MAP] >>
  rpt strip_tac >> gvs[MEM_MAP] >>
  rename1 `MEM original bb.bb_instructions` >>
  qpat_assum `!i. _ ==> i.inst_opcode <> DLOAD`
    (qspec_then `original` mp_tac) >>
  impl_tac >- (qexists_tac `bb` >> simp[]) >>
  Cases_on `original.inst_id IN set removed /\ is_memory_def_opcode space original.inst_opcode` >>
  gvs[dse_inst_def, mk_nop_inst_def]
QED
