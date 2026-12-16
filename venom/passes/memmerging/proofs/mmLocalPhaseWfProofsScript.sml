(* Preservation of well-formed SSA by the local phases. *)
Theory mmLocalPhaseWfProofs
Ancestors
  mmLocalStructureProofs
  mmLocalPrefix mmDfgProofs mmSupplySsaProofs
  passSharedList venomFnInstsProofs venomInst memoryReadRel
  mmSupplyWfProofs mmTransformSupply mmCopyEquiv dftGasFromListTraceDefs unitMemInv o1PassLift
  venomFnScheduleRunner allocaRemapSSA o1MakeSsaCfg makeSsaCurrentWfSsa
  cfgWf venomWf stateEquiv rich_list mmTransform mmScan mmCopy list sorting
  simplifyCfgPhiSemantics simplifyCfgFixupStatic basePtrProofs mmTraceProofs frameViewMemory dftCommutation
  regularMemorySim rangeAnalysisProofs dftIndexedExec removeUnusedProofs analysisSimProofsBase
  venomTransformStructureProps venomWriteReplayProps venomExecutionReplayProps irSupplyFreshProps
Libs
  wordsLib finite_mapLib stepInstBaseLib

Theorem mm_local_surviving_store_supply[local]:
  u.inst_opcode = MSTORE /\ MEM v (venomInst$inst_uses u) /\
  apply_groups_inst_supply mode ns rm s u = (out,t) /\ MEM u out ==>
  ~MEM u.inst_id ns /\
  (!cg. ALOOKUP rm u.inst_id = SOME cg ==> cg.cg_length = 32 /\ mode <> DloadMerge)
Proof
  rw[apply_groups_inst_supply_def, AllCaseEqs()] >>
  gvs[mk_nop_from_def, mk_bulk_copy_inst_def,
    venomInstTheory.inst_uses_def, venomInstTheory.operand_vars_def,
    venomInstTheory.operand_var_def] >>
  gvs[venomInstTheory.instruction_component_equality,
    venomInstTheory.operand_vars_def, venomInstTheory.operand_var_def]
QED

Theorem mm_local_surviving_original_store_pin[local]:
  fn_inst_wf fn0 /\ wf_function fn0 /\ MEM u (fn_insts fn0) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM u bb.bb_instructions /\ u.inst_opcode = MSTORE /\
  u.inst_operands = [Lit dst; Var v] /\
  dfg_get_inst_by_id (dfg_build_function fn0) u.inst_id = SOME u /\
  dfg_get_def (dfg_build_function fn0) v = SOME q /\
  MEM cg (scan_block (dfg_build_function fn0) mode bb).ss_flushed /\
  MEM u.inst_id cg.cg_inst_ids /\
  apply_groups_inst_supply mode
    (nop_ids_of_groups (dfg_build_function fn0) mode bb.bb_instructions
      (scan_block (dfg_build_function fn0) mode bb).ss_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block (dfg_build_function fn0) mode bb).ss_flushed) s u = (out,t) /\
  MEM u out ==>
  rep_of_group bb.bb_instructions cg = SOME (u.inst_id,cg) /\
  rep_pin_id (dfg_build_function fn0) mode u.inst_id cg = SOME q.inst_id
Proof
  strip_tac >>
  `MEM v (venomInst$inst_uses u)` by
    simp[venomInstTheory.inst_uses_def, venomInstTheory.operand_vars_def,
      venomInstTheory.operand_var_def] >>
  drule_all mm_local_surviving_store_supply >> strip_tac >>
  `!x li. dfg_get_def (dfg_build_function fn0) x = SOME li ==> li.inst_id <> u.inst_id`
    by metis_tac[venomTransformStructurePropsTheory.store_not_definition] >>
  `!rep. rep_pin_id (dfg_build_function fn0) mode rep cg <> SOME u.inst_id` by
    (simp[rep_pin_id_def, AllCaseEqs()] >> metis_tac[]) >>
  `rep_of_group bb.bb_instructions cg = SOME (u.inst_id,cg)` by
    (irule mm_local_retained_store_rep >> simp[] >> metis_tac[]) >>
  `ALOOKUP (rep_map_of_groups bb.bb_instructions
    (scan_block (dfg_build_function fn0) mode bb).ss_flushed) u.inst_id = SOME cg` by
    (irule mm_local_scan_rep_lookup >> simp[] >> qexists_tac `\id. id = u.inst_id` >> simp[] >>
     metis_tac[]) >>
  `cg.cg_length = 32 /\ mode <> DloadMerge` by metis_tac[] >>
  simp[rep_pin_id_def]
QED

Theorem mm_local_prefix_used_load_not_nop[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ q.inst_opcode = mode_load_opcode mode /\
  q.inst_operands = [Lit addr] /\ q.inst_outputs = [v] /\
  dfg_get_def phase_dfg v = SOME q /\
  MEM u bb.bb_instructions /\ MEM u (dfg_get_uses phase_dfg v) /\
  MEM v (venomInst$inst_uses u) /\
  apply_groups_inst_supply mode
    (nop_ids_of_groups phase_dfg mode bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed) s u = (out,t) /\
  MEM u out ==>
  ~MEM q.inst_id (nop_ids_of_groups phase_dfg mode bb.bb_instructions
    (scan_block phase_dfg mode bb).ss_flushed)
Proof
  strip_tac >> strip_tac >>
  `MEM bb (LUPDATE bb index fn0.fn_blocks)` by
    metis_tac[MEM_EL, EL_LUPDATE, LENGTH_LUPDATE] >>
  `dfg_get_inst_by_id phase_dfg q.inst_id = SOME q /\
   dfg_get_inst_by_id phase_dfg u.inst_id = SOME u` by
    (fs[mm_dfg_matches_def] >>
     `MEM bb (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks).fn_blocks` by simp[] >>
     metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]) >>
  drule_all mm_local_deleted_load_certificate >> strip_tac >>
  `MEM u.inst_id cg.cg_inst_ids` by gvs[EVERY_MEM] >>
  drule_all mm_local_prefix_group_roles_elim >> strip_tac
  >- (`st = u` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
      gvs[venomInstTheory.inst_uses_def, venomInstTheory.operand_vars_def,
        venomInstTheory.operand_var_def] >>
      drule_all mm_local_surviving_original_store_pin >> strip_tac >> gvs[])
  >- (`cp' = u` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
      gvs[venomInstTheory.inst_uses_def, venomInstTheory.operand_vars_def,
        venomInstTheory.operand_var_def]) >>
  `MEM q' bb.bb_instructions` by simp[MEM_APPEND] >>
  `q' = u` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
  gvs[venomInstTheory.inst_uses_def, venomInstTheory.operand_vars_def,
    venomInstTheory.operand_var_def]
QED

Theorem mm_local_prefix_used_load_unchanged[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ q.inst_opcode = mode_load_opcode mode /\
  q.inst_operands = [Lit addr] /\ q.inst_outputs = [v] /\
  dfg_get_def phase_dfg v = SOME q /\
  MEM u bb.bb_instructions /\ MEM u (dfg_get_uses phase_dfg v) /\
  MEM v (venomInst$inst_uses u) /\
  apply_groups_inst_supply mode
    (nop_ids_of_groups phase_dfg mode bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed) s u = (out,t) /\
  MEM u out ==>
  !r. apply_groups_inst_supply mode
    (nop_ids_of_groups phase_dfg mode bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed) r q = ([q],r)
Proof
  strip_tac >>
  drule_all mm_local_prefix_used_load_not_nop >> strip_tac >>
  drule_all mm_local_prefix_load_rep_absent >> strip_tac >>
  simp[apply_groups_inst_supply_def]
QED

Theorem mm_local_prefix_nonselected_group_absent:
  wf_ssa fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ q.inst_opcode <> MSTORE /\
  q.inst_opcode <> mode_copy_opcode mode /\
  q.inst_opcode <> mode_load_opcode mode ==>
  !cg. MEM cg (scan_block phase_dfg mode bb).ss_flushed ==>
    ~MEM q.inst_id cg.cg_inst_ids
Proof
  rpt strip_tac >> drule_all mm_local_prefix_group_roles_elim >> strip_tac
  >- (`st = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >> gvs[])
  >- (rename1 `MEM copy_inst bb.bb_instructions` >>
      `copy_inst = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >> gvs[]) >>
  `MEM q' bb.bb_instructions` by simp[MEM_APPEND] >>
  `q' = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >> gvs[]
QED

Theorem mm_local_groups_absent_maps[local]:
  (!cg. MEM cg groups ==> ~MEM q.inst_id cg.cg_inst_ids) ==>
  ~MEM q.inst_id (nop_ids_of_groups dfg mode insts groups) /\
  ALOOKUP (rep_map_of_groups insts groups) q.inst_id = NONE
Proof
  strip_tac >>
  `~MEM q.inst_id (nop_ids_of_groups dfg mode insts groups)` by
    (strip_tac >> gvs[nop_ids_of_groups_def, MEM_FLAT, MEM_MAP] >>
     rename1 `MEM cg groups` >>
     qpat_x_assum `MEM _ (nop_ids_of_group _ _ _ _)` mp_tac >>
     simp[nop_ids_of_group_def] >>
     Cases_on `REVERSE (sort_ids_by_block insts cg.cg_inst_ids)` >>
     simp[MEM_FILTER] >> disj2_tac >> strip_tac >>
     `MEM q.inst_id (REVERSE (sort_ids_by_block insts cg.cg_inst_ids))`
       by (pure_asm_rewrite_tac[MEM] >> simp[]) >>
     gvs[MEM_REVERSE, sort_ids_by_block_def, MEM_FILTER] >> metis_tac[]) >>
  `ALOOKUP (rep_map_of_groups insts groups) q.inst_id = NONE` by
    (simp[alistTheory.ALOOKUP_NONE, rep_map_of_groups_def, MEM_MAP, MEM_FILTER] >>
     rpt strip_tac >> spose_not_then strip_assume_tac >>
     rename1 `MEM group groups` >>
     Cases_on `rep_of_group insts group` >> gvs[] >>
     rename1 `rep_of_group insts group = SOME result` >>
     PairCases_on `result` >> gvs[] >> drule mm_local_rep_member >> strip_tac >>
     metis_tac[]) >>
  simp[]
QED

Theorem mm_local_groups_absent_unchanged[local]:
  (!cg. MEM cg groups ==> ~MEM q.inst_id cg.cg_inst_ids) ==>
  !r. apply_groups_inst_supply mode
    (nop_ids_of_groups dfg mode insts groups)
    (rep_map_of_groups insts groups) r q = ([q],r)
Proof
  strip_tac >> drule mm_local_groups_absent_maps >>
  disch_then (qspecl_then [`mode`,`insts`,`dfg`] strip_assume_tac) >>
  simp[apply_groups_inst_supply_def]
QED

Theorem mm_local_memzero_groups_absent_unchanged[local]:
  (!cg. MEM cg groups ==> ~MEM q.inst_id cg.cg_inst_ids) ==>
  !r. apply_memzero_inst_supply
    (nop_ids_of_groups dfg Mem2Mem insts groups)
    (rep_map_of_groups insts groups) r q = ([q],r)
Proof
  strip_tac >> drule mm_local_groups_absent_maps >>
  disch_then (qspecl_then [`Mem2Mem`,`insts`,`dfg`] strip_assume_tac) >>
  simp[apply_memzero_inst_supply_def]
QED

Theorem mm_local_prefix_nonselected_unchanged:
  wf_ssa fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ q.inst_opcode <> MSTORE /\
  q.inst_opcode <> mode_copy_opcode mode /\
  q.inst_opcode <> mode_load_opcode mode ==>
  !r. apply_groups_inst_supply mode
    (nop_ids_of_groups phase_dfg mode bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed) r q = ([q],r)
Proof
  strip_tac >> irule mm_local_groups_absent_unchanged >>
  metis_tac[mm_local_prefix_nonselected_group_absent]
QED

Theorem mm_local_prefix_group_producer_shape[local]:
  wf_ssa fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ inst_wf q /\ MEM v q.inst_outputs /\
  MEM cg (scan_block phase_dfg mode bb).ss_flushed /\
  MEM q.inst_id cg.cg_inst_ids ==>
  q.inst_opcode = mode_load_opcode mode /\
  (?addr. q.inst_operands = [Lit addr]) /\ q.inst_outputs = [v] /\
  dfg_get_def phase_dfg v = SOME q
Proof
  strip_tac >> drule_all mm_local_prefix_group_roles_elim >> strip_tac
  >- (`st = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
      gvs[inst_wf_def])
  >- (rename1 `MEM copy_inst bb.bb_instructions` >>
      `copy_inst = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
      Cases_on `mode` >> gvs[mode_copy_opcode_def, inst_wf_def]) >>
  `MEM q' bb.bb_instructions` by simp[MEM_APPEND] >>
  `q' = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >> gvs[]
QED

Theorem mm_local_prefix_external_id_absent[local]:
  wf_function fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  MEM u (fn_insts fn0) /\
  ~MEM u (EL index fn0.fn_blocks).bb_instructions ==>
  ~MEM u.inst_id (MAP (\i. i.inst_id) bb.bb_instructions)
Proof
  strip_tac >>
  `MEM (EL index fn0.fn_blocks) fn0.fn_blocks` by simp[EL_MEM] >>
  `fn_inst_ids_distinct fn0` by gvs[wf_function_def] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (EL index fn0.fn_blocks).bb_instructions)` by
    metis_tac[mmWfProofsTheory.fn_inst_ids_distinct_block] >>
  `EVERY (\i. i.inst_id < supply.irs_next_inst)
      (EL index fn0.fn_blocks).bb_instructions /\
    u.inst_id < supply.irs_next_inst` by
    (gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
      irSupplyTheory.block_ir_inst_ids_def, EVERY_MEM, MEM_FLAT, MEM_MAP,
      venomInstTheory.fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
     metis_tac[MEM_MAP]) >>
  strip_tac >> gvs[MEM_MAP] >>
  drule_all mm_local_prefix_id_origin >> strip_tac
  >- (gvs[MEM_MAP] >>
      `MEM j (fn_insts fn0)` by
        (irule venomFnInstsProofsTheory.MEM_fn_insts >> metis_tac[]) >>
      `j = u` by metis_tac[venomFnInstsProofsTheory.fn_insts_id_unique] >> metis_tac[]) >>
  decide_tac
QED

Theorem mm_local_prefix_external_load_unchanged[local]:
  wf_ssa fn0 /\ wf_function fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ q.inst_opcode = mode_load_opcode mode /\
  q.inst_outputs = [v] /\
  dfg_get_inst_by_id phase_dfg q.inst_id = SOME q /\
  MEM u (dfg_get_uses phase_dfg v) /\
  MEM u (fn_insts fn0) /\
  ~MEM u (EL index fn0.fn_blocks).bb_instructions ==>
  !r. apply_groups_inst_supply mode
    (nop_ids_of_groups phase_dfg mode bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed) r q = ([q],r)
Proof
  strip_tac >>
  `~MEM u.inst_id (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[mm_local_prefix_external_id_absent] >>
  `~MEM q.inst_id (nop_ids_of_groups phase_dfg mode bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed)` by
    (strip_tac >>
     `q.inst_opcode IN {MLOAD; CALLDATALOAD; DLOAD}` by
       (Cases_on `mode` >> gvs[mode_load_opcode_def]) >>
     drule_all mm_local_deleted_load_certificate >> strip_tac >>
     `MEM u.inst_id cg.cg_inst_ids` by gvs[EVERY_MEM] >>
     drule_all mm_local_prefix_group_roles_elim >> strip_tac >>
     gvs[MEM_MAP, MEM_APPEND] >> metis_tac[]) >>
  drule_all mm_local_prefix_load_rep_absent >> simp[apply_groups_inst_supply_def]
QED

Theorem mm_local_prefix_used_producer_unchanged:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ inst_wf q /\ MEM v q.inst_outputs /\
  MEM v (venomInst$inst_uses u) /\
  ((MEM u bb.bb_instructions /\
    apply_groups_inst_supply mode
      (nop_ids_of_groups phase_dfg mode bb.bb_instructions
        (scan_block phase_dfg mode bb).ss_flushed)
      (rep_map_of_groups bb.bb_instructions
        (scan_block phase_dfg mode bb).ss_flushed) s u = (out,t) /\
    MEM u out) \/
   (MEM u (fn_insts fn0) /\ ~MEM u (EL index fn0.fn_blocks).bb_instructions)) ==>
  !r. apply_groups_inst_supply mode
    (nop_ids_of_groups phase_dfg mode bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed) r q = ([q],r)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `?cg. MEM cg (scan_block phase_dfg mode bb).ss_flushed /\
    MEM q.inst_id cg.cg_inst_ids`
  >- (pop_assum strip_assume_tac >>
      drule_all mm_local_prefix_group_producer_shape >> strip_tac >>
      `MEM v (irSupply$fn_ir_vars fn0)` by
        (spose_not_then assume_tac >> drule venomTransformStructurePropsTheory.nonoriginal_def_absent >> simp[]) >>
      qpat_x_assum `_ \/ _` strip_assume_tac
      >- (`MEM u (dfg_get_uses phase_dfg v)` by
            metis_tac[mm_local_prefix_original_uses] >>
          drule_all mm_local_prefix_used_load_unchanged >> simp[]) >>
      `MEM u (dfg_get_uses phase_dfg v)` by
        (irule dfgAnalysisPropsTheory.dfg_build_function_uses_complete >>
         gvs[venomInstTheory.inst_uses_def]) >>
      `dfg_get_inst_by_id phase_dfg q.inst_id = SOME q` by
        (drule dfgCorrectnessProofTheory.dfg_build_function_correct_proof >>
         strip_tac >> metis_tac[venomTransformStructurePropsTheory.function_ids_exact]) >>
      drule_all mm_local_prefix_external_load_unchanged >> simp[]) >>
  irule mm_local_groups_absent_unchanged >> metis_tac[]
QED

Theorem mm_local_memzero_producer_unchanged:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ inst_wf q /\ q.inst_outputs <> [] ==>
  !r. apply_memzero_inst_supply
    (nop_ids_of_groups dfg Mem2Mem bb.bb_instructions
      (scan_block_memzero dfg bb).mz_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block_memzero dfg bb).mz_flushed) r q = ([q],r)
Proof
  strip_tac >>
  `!cg. MEM cg (scan_block_memzero dfg bb).mz_flushed ==>
    ~MEM q.inst_id cg.cg_inst_ids` by
    (rpt strip_tac >> drule_all mm_local_memzero_group_roles >> strip_tac >>
     `i = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
     gvs[is_zero_store_def, is_calldatasize_copy_def, inst_wf_def]) >>
  irule mm_local_memzero_groups_absent_unchanged >> simp[]
QED

Theorem mm_local_memzero_nonselected_unchanged:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\
  ~is_zero_store q /\ ~is_calldatasize_copy dfg q ==>
  !r. apply_memzero_inst_supply
    (nop_ids_of_groups dfg Mem2Mem bb.bb_instructions
      (scan_block_memzero dfg bb).mz_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block_memzero dfg bb).mz_flushed) r q = ([q],r)
Proof
  strip_tac >> irule mm_local_memzero_groups_absent_unchanged >>
  rpt strip_tac >> drule_all mm_local_memzero_group_roles >> strip_tac >>
  `i = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >> gvs[]
QED

Theorem mm_local_prefix_phase_producer_unchanged[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ inst_wf q /\ MEM v q.inst_outputs /\
  MEM v (venomInst$inst_uses u) /\
  f = (case EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem] of
    NONE => apply_memzero_inst_supply
      (nop_ids_of_groups phase_dfg Mem2Mem bb.bb_instructions
        (scan_block_memzero phase_dfg bb).mz_flushed)
      (rep_map_of_groups bb.bb_instructions
        (scan_block_memzero phase_dfg bb).mz_flushed)
  | SOME mode => apply_groups_inst_supply mode
      (nop_ids_of_groups phase_dfg mode bb.bb_instructions
        (scan_block phase_dfg mode bb).ss_flushed)
      (rep_map_of_groups bb.bb_instructions
        (scan_block phase_dfg mode bb).ss_flushed)) /\
  ((MEM u bb.bb_instructions /\ f s u = (out,t) /\ MEM u out) \/
   (MEM u (fn_insts fn0) /\ ~MEM u (EL index fn0.fn_blocks).bb_instructions)) ==>
  !r. f r q = ([q],r)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `k <= 4` by decide_tac >>
  Cases_on `EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]`
  >- (gvs[] >> irule mm_local_memzero_producer_unchanged >>
      simp[] >> metis_tac[MEM]) >>
  gvs[] >> `k <= 4` by decide_tac >>
  irule mm_local_prefix_used_producer_unchanged >> metis_tac[]
QED

Theorem mm_local_prefix_phase_ordinary_available[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  (!d n. fn_dominates fn d n ==> fn_dominates fn' d n) /\
  fn_dominates fn' bb'.bb_label bb'.bb_label /\
  f = (case EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem] of
    NONE => apply_memzero_inst_supply
      (nop_ids_of_groups phase_dfg Mem2Mem bb.bb_instructions
        (scan_block_memzero phase_dfg bb).mz_flushed)
      (rep_map_of_groups bb.bb_instructions
        (scan_block_memzero phase_dfg bb).mz_flushed)
  | SOME mode => apply_groups_inst_supply mode
      (nop_ids_of_groups phase_dfg mode bb.bb_instructions
        (scan_block phase_dfg mode bb).ss_flushed)
      (rep_map_of_groups bb.bb_instructions
        (scan_block phase_dfg mode bb).ss_flushed)) /\
  j < LENGTH bb'.bb_instructions /\ (EL j bb'.bb_instructions).inst_opcode <> PHI /\
  MEM v (venomInst$inst_uses (EL j bb'.bb_instructions)) ==>
  def_available_at fn' bb' (SOME (EL j bb'.bb_instructions)) v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM bb fn.fn_blocks /\ MEM bb' fn'.fn_blocks` by
    (simp[] >> metis_tac[MEM_LUPDATE, EL_MEM, EL_LUPDATE, LENGTH_LUPDATE]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[wf_function_def, mmWfProofsTheory.fn_inst_ids_distinct_block] >>
  drule_all mm_local_phase_expansion >> strip_tac >>
  drule_all mm_local_flat_map_supply_use_order >> strip_tac
  >- (`def_available_at fn bb (SOME (EL b bb.bb_instructions)) v` by
        (qpat_x_assum `wf_ssa fn` mp_tac >>
         pure_rewrite_tac[wf_ssa_def, def_dominates_uses_def] >> strip_tac >>
         qpat_x_assum `!bb inst. _` (qspecl_then [`bb`, `EL b bb.bb_instructions`] mp_tac) >>
         simp[] >>
         `MEM (EL b bb.bb_instructions) bb.bb_instructions` by metis_tac[EL_MEM] >>
         `MEM (Var v) (EL b bb.bb_instructions).inst_operands` by
           metis_tac[passSharedDefsTheory.MEM_operand_vars_eq_Var,
                     venomInstTheory.inst_uses_def] >>
         metis_tac[]) >>
      qpat_x_assum `def_available_at fn bb _ v` mp_tac >>
      pure_rewrite_tac[def_available_at_def] >> strip_tac >>
      `bb'.bb_label = bb.bb_label` by metis_tac[mm_local_phase_label] >>
      Cases_on `def_bb = bb`
      >- (qpat_x_assum `def_bb = bb` SUBST_ALL_TAC >>
          `inst_wf def_inst` by
            metis_tac[fn_inst_wf_def, EVERY_MEM] >>
          `MEM (EL b bb.bb_instructions) bb.bb_instructions /\
           MEM (EL b bb.bb_instructions) chunk` by metis_tac[EL_MEM] >>
          `!r. f r def_inst = ([def_inst],r)` by
            (irule mm_local_prefix_phase_producer_unchanged >>
             conj_tac >- simp[] >>
             goal_assum (drule_at (Pat `mm_local_prefix _ _ _ _ = _`)) >>
             goal_assum (drule_at (Pat `MEM _ (venomInst$inst_uses _)`)) >>
             simp[] >> metis_tac[]) >>
          qpat_x_assum `fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks` kall_tac >>
          qpat_x_assum `bb = bb ==> _` mp_tac >> simp[] >> strip_tac >>
          `j' = b` by
            metis_tac[mmCorrectnessProofsTheory.all_distinct_inst_id_idx] >>
          `MEM def_inst (TAKE b bb.bb_instructions)` by
            (simp[MEM_EL] >> qexists_tac `i` >> simp[LENGTH_TAKE, EL_TAKE]) >>
          `?c. c < j /\ EL c bb'.bb_instructions = def_inst` by simp[] >>
          qexistsl [`bb'`, `def_inst`] >> simp[] >>
          conj_tac >- metis_tac[EL_MEM, arithmeticTheory.LESS_TRANS] >>
          qexistsl [`c`, `j`] >> simp[]) >>
      `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
        metis_tac[wf_function_def, venomInstTheory.fn_labels_def] >>
      `def_bb.bb_label <> bb.bb_label` by
        metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
      `MEM def_bb fn'.fn_blocks` by
        (qpat_x_assum `MEM def_bb fn.fn_blocks` mp_tac >>
         simp[MEM_LUPDATE] >> metis_tac[]) >>
      `def_bb <> bb'` by metis_tac[] >>
      qpat_x_assum `fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks` kall_tac >>
      qexistsl [`def_bb`, `def_inst`] >> simp[]) >>
  qpat_x_assum `fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks` kall_tac >>
  simp[def_available_at_def] >>
  qexistsl [`bb'`, `EL a bb'.bb_instructions`] >> simp[] >>
  conj_tac >- (irule EL_MEM >> decide_tac) >>
  qexistsl [`a`, `j`] >> simp[]
QED

Theorem mm_local_prefix_phase_producer_retained[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ inst_wf q /\ MEM v q.inst_outputs /\
  MEM v (venomInst$inst_uses u) /\
  mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') /\
  ((MEM u (fn_insts fn0) /\ ~MEM u (EL index fn0.fn_blocks).bb_instructions) \/
   (MEM u bb'.bb_instructions /\ u.inst_opcode = PHI)) ==>
  MEM q bb'.bb_instructions
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `f = (case EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem] of
    NONE => apply_memzero_inst_supply
      (nop_ids_of_groups phase_dfg Mem2Mem bb.bb_instructions
        (scan_block_memzero phase_dfg bb).mz_flushed)
      (rep_map_of_groups bb.bb_instructions
        (scan_block_memzero phase_dfg bb).mz_flushed)
  | SOME mode => apply_groups_inst_supply mode
      (nop_ids_of_groups phase_dfg mode bb.bb_instructions
        (scan_block phase_dfg mode bb).ss_flushed)
      (rep_map_of_groups bb.bb_instructions
        (scan_block phase_dfg mode bb).ss_flushed))` >>
  `mm_flat_map_supply f sk bb.bb_instructions = (bb'.bb_instructions,sk')` by
    (irule (cj 1 mm_local_phase_expansion) >>
     goal_assum (drule_at (Pat `mm_local_phase _ _ _ = _`)) >> simp[Abbr `f`]) >>
  `(!xs s ys t. mm_flat_map_supply f s xs = (ys,t) /\ MEM u ys ==>
    ?i r out z. MEM i xs /\ f r i = (out,z) /\ MEM u out)` by
    (Induct >> simp[mm_flat_map_supply_def] >> rpt gen_tac >>
     Cases_on `f s h` >> rename1 `f s h = (chunk,r)` >>
     Cases_on `mm_flat_map_supply f r xs` >>
     simp[] >> strip_tac >> gvs[MEM_APPEND] >> metis_tac[]) >>
  `((?r out z. MEM u bb.bb_instructions /\ f r u = (out,z) /\ MEM u out) \/
    (MEM u (fn_insts fn0) /\ ~MEM u (EL index fn0.fn_blocks).bb_instructions))` by
    (qpat_x_assum `_ \/ _` strip_assume_tac >- simp[] >>
     `?i r out z. MEM i bb.bb_instructions /\ f r i = (out,z) /\ MEM u out` by
       (first_x_assum irule >> metis_tac[]) >>
     `u = i` by
       (Cases_on `EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]` >>
        gvs[Abbr `f`] >>
        metis_tac[apply_memzero_inst_supply_phi_origin, apply_groups_inst_supply_phi_origin]) >>
     metis_tac[]) >>
  `!r. f r q = ([q],r)` by
    (irule mm_local_prefix_phase_producer_unchanged >>
     conj_tac >- simp[] >>
     goal_assum (drule_at (Pat `mm_local_prefix _ _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `MEM _ (venomInst$inst_uses _)`)) >>
     simp[Abbr `f`] >> metis_tac[]) >>
  drule mm_local_flat_map_supply_member >>
  disch_then irule >> simp[]
QED

Theorem mm_local_prefix_phase_external_available[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  (!d n. fn_dominates fn d n ==> fn_dominates fn' d n) /\
  MEM target fn0.fn_blocks /\
  target.bb_label <> (EL index fn0.fn_blocks).bb_label /\
  MEM u target.bb_instructions /\ MEM v (venomInst$inst_uses u) /\
  def_available_at fn target (SOME u) v ==>
  def_available_at fn' target (SOME u) v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY (\i. i.inst_id < supply.irs_next_inst)
      (EL index fn0.fn_blocks).bb_instructions` by
    (gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
      irSupplyTheory.block_ir_inst_ids_def, EVERY_MEM, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM, MEM_MAP]) >>
  `bb.bb_label = (EL index fn0.fn_blocks).bb_label` by
    metis_tac[mm_local_prefix_label, arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  `bb'.bb_label = bb.bb_label` by metis_tac[mm_local_phase_label] >>
  `MEM bb fn.fn_blocks` by
    (simp[] >> metis_tac[MEM_LUPDATE, EL_MEM, EL_LUPDATE, LENGTH_LUPDATE]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[wf_function_def, mmWfProofsTheory.fn_inst_ids_distinct_block] >>
  `MEM u (fn_insts fn0) /\ ~MEM u (EL index fn0.fn_blocks).bb_instructions` by
    (conj_tac >- metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM] >>
     metis_tac[wf_function_def, scfg_instruction_block_unique, EL_MEM]) >>
  qpat_x_assum `def_available_at _ _ _ _` mp_tac >>
  pure_rewrite_tac[def_available_at_def] >> strip_tac >>
  Cases_on `def_bb = bb`
  >- (qpat_x_assum `def_bb = bb` SUBST_ALL_TAC >>
      `MEM def_inst bb'.bb_instructions` by
        (irule mm_local_prefix_phase_producer_retained >>
         (conj_tac >- metis_tac[fn_inst_wf_def, EVERY_MEM]) >>
         goal_assum (drule_at (Pat `mm_local_prefix _ _ _ _ = _`)) >>
         goal_assum (drule_at (Pat `MEM _ (venomInst$inst_uses _)`)) >>
         simp[] >> metis_tac[fn_inst_wf_def, EVERY_MEM]) >>
      `MEM bb' fn'.fn_blocks` by
        (simp[] >> metis_tac[MEM_LUPDATE, EL_MEM, EL_LUPDATE, LENGTH_LUPDATE]) >>
      qpat_x_assum `fn' = _` kall_tac >>
      simp[def_available_at_def] >> qexistsl [`bb'`, `def_inst`] >> simp[] >>
      metis_tac[]) >>
  `MEM def_bb fn'.fn_blocks` by
    (qpat_x_assum `MEM def_bb fn.fn_blocks` mp_tac >> simp[MEM_LUPDATE] >> metis_tac[]) >>
  qpat_x_assum `fn' = _` kall_tac >>
  simp[def_available_at_def] >> qexistsl [`def_bb`, `def_inst`] >> gvs[]
QED

Theorem mm_local_prefix_phase_endpoint_available[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  fn_inst_wf fn /\ wf_function fn /\
  mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  (!d n. fn_dominates fn d n ==> fn_dominates fn' d n) /\
  target'.bb_label = target.bb_label /\
  MEM v (venomInst$inst_uses u) /\
  ((MEM u (fn_insts fn0) /\
     ~MEM u (EL index fn0.fn_blocks).bb_instructions) \/
   (MEM u bb'.bb_instructions /\ u.inst_opcode = PHI)) /\
  def_available_at fn target NONE v ==>
  def_available_at fn' target' NONE v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY (\i. i.inst_id < supply.irs_next_inst)
      (EL index fn0.fn_blocks).bb_instructions` by
    (gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
      irSupplyTheory.block_ir_inst_ids_def, EVERY_MEM, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM, MEM_MAP]) >>
  `bb.bb_label = (EL index fn0.fn_blocks).bb_label` by
    metis_tac[mm_local_prefix_label, arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  `bb'.bb_label = bb.bb_label` by metis_tac[mm_local_phase_label] >>
  `MEM bb fn.fn_blocks` by
    (simp[] >> metis_tac[MEM_LUPDATE, EL_MEM, EL_LUPDATE, LENGTH_LUPDATE]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[wf_function_def, mmWfProofsTheory.fn_inst_ids_distinct_block] >>
  irule venomTransformStructurePropsTheory.available_endpoint_transport >>
  goal_assum (drule_at (Pat `def_available_at _ _ _ _`)) >> simp[] >>
  rpt strip_tac >>
  Cases_on `db = bb`
  >- (qexists_tac `bb'` >> simp[] >>
      conj_tac >- (simp[] >> metis_tac[MEM_LUPDATE, EL_MEM, EL_LUPDATE, LENGTH_LUPDATE]) >>
      irule mm_local_prefix_phase_producer_retained >>
      (conj_tac >- metis_tac[fn_inst_wf_def, EVERY_MEM]) >>
      goal_assum (drule_at (Pat `mm_local_prefix _ _ _ _ = _`)) >>
      goal_assum (drule_at (Pat `MEM _ (venomInst$inst_uses _)`)) >>
      gvs[] >> metis_tac[]) >>
  qexists_tac `db` >> simp[] >>
  metis_tac[MEM_LUPDATE]
QED

Theorem mm_local_prefix_phase_phi_transport[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  fn_inst_wf fn /\ wf_function fn /\
  mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  (!d n. fn_dominates fn d n ==> fn_dominates fn' d n) /\
  fn_cfg_edge fn' = fn_cfg_edge fn /\
  target'.bb_label = target.bb_label /\
  ((MEM u (fn_insts fn0) /\
     ~MEM u (EL index fn0.fn_blocks).bb_instructions) \/
   (MEM u bb'.bb_instructions /\ u.inst_opcode = PHI)) /\
  phi_edge_uses_wf fn target u ==>
  phi_edge_uses_wf fn' target' u
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY (\i. i.inst_id < supply.irs_next_inst)
      (EL index fn0.fn_blocks).bb_instructions` by
    (gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
      irSupplyTheory.block_ir_inst_ids_def, EVERY_MEM, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM, MEM_MAP]) >>
  `bb.bb_label = (EL index fn0.fn_blocks).bb_label` by
    metis_tac[mm_local_prefix_label, arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  `bb'.bb_label = bb.bb_label` by metis_tac[mm_local_phase_label] >>
  qpat_x_assum `phi_edge_uses_wf _ _ _` mp_tac >>
  pure_rewrite_tac[phi_edge_uses_wf_def] >> strip_tac >>
  pure_rewrite_tac[phi_edge_uses_wf_def] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  conj_tac >- metis_tac[] >> rpt gen_tac >> strip_tac >>
  `MEM v (venomInst$inst_uses u)` by
    (simp[venomInstTheory.inst_uses_def] >>
     irule basePtrProofsTheory.phi_pairs_mem_operand_vars >>
     simp[MEM_MAP] >> metis_tac[pairTheory.SND]) >>
  first_x_assum (drule_at (Pat `MEM _ (phi_pairs _)`)) >> strip_tac >>
  Cases_on `pred_bb = bb`
  >- (qexists_tac `bb'` >>
      `MEM bb' fn'.fn_blocks` by
        (simp[] >> metis_tac[MEM_LUPDATE, EL_MEM, EL_LUPDATE, LENGTH_LUPDATE]) >>
      simp[] >>
      conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >>
      irule mm_local_prefix_phase_endpoint_available >>
      goal_assum (drule_at (Pat `mm_local_prefix _ _ _ _ = _`)) >>
      goal_assum (drule_at (Pat `MEM _ (venomInst$inst_uses _)`)) >>
      simp[] >> metis_tac[]) >>
  qexists_tac `pred_bb` >>
  `MEM pred_bb fn'.fn_blocks` by
    (qpat_x_assum `MEM pred_bb fn.fn_blocks` mp_tac >>
     simp[MEM_LUPDATE] >> metis_tac[]) >>
  simp[] >> conj_tac >- metis_tac[] >>
  irule mm_local_prefix_phase_endpoint_available >>
  goal_assum (drule_at (Pat `mm_local_prefix _ _ _ _ = _`)) >>
  goal_assum (drule_at (Pat `MEM _ (venomInst$inst_uses _)`)) >>
  simp[] >> metis_tac[]
QED

Theorem mm_local_prefix_phase_dominates_uses[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  phase_dfg = mm_local_prefix_dfg fn0 supply index k /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks ==>
  def_dominates_uses fn'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ssa_form fn0 /\ k <= 4 /\ SUC k <= 4` by
    (gvs[wf_ssa_def] >> decide_tac) >>
  `EVERY (\i. i.inst_id < supply.irs_next_inst)
      (EL index fn0.fn_blocks).bb_instructions` by
    (gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
      irSupplyTheory.block_ir_inst_ids_def, EVERY_MEM, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM, MEM_MAP]) >>
  `bb.bb_label = (EL index fn0.fn_blocks).bb_label` by
    metis_tac[mm_local_prefix_label] >>
  `bb'.bb_label = bb.bb_label` by metis_tac[mm_local_phase_label] >>
  `fn_cfg_edge fn = fn_cfg_edge fn0 /\
    (!d n. fn_dominates fn d n <=> fn_dominates fn0 d n)` by
    (drule_all mm_local_prefix_cfg_transport >> simp[]) >>
  `mm_local_prefix fn0 supply index (SUC k) = (bb',sk')` by
    metis_tac[mm_local_prefix_suc] >>
  `fn_cfg_edge fn' = fn_cfg_edge fn0 /\
    (!d n. fn_dominates fn' d n <=> fn_dominates fn0 d n) /\
    all_reachable fn' /\ fn_labels fn' = fn_labels fn0` by
    (qpat_x_assum `mm_local_prefix _ _ _ k = _` kall_tac >>
     qpat_x_assum `fn = _` kall_tac >>
     drule_all mm_local_prefix_cfg_transport >> simp[]) >>
  `!d n. fn_dominates fn d n ==> fn_dominates fn' d n` by metis_tac[] >>
  `MEM bb fn.fn_blocks /\ MEM bb' fn'.fn_blocks` by
    (simp[] >> metis_tac[MEM_LUPDATE, EL_MEM, EL_LUPDATE, LENGTH_LUPDATE]) >>
  `fn_dominates fn' bb'.bb_label bb'.bb_label` by
    (simp[fn_dominates_def] >> conj_tac
     >- (qpat_x_assum `all_reachable fn0` mp_tac >>
         simp[all_reachable_def] >> metis_tac[EL_MEM]) >>
     metis_tac[LAST_MEM]) >>
  qpat_x_assum `mm_local_prefix _ _ _ (SUC _) = _` kall_tac >>
  pure_rewrite_tac[def_dominates_uses_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `bb'' = bb'`
  >- (qpat_x_assum `bb'' = bb'` SUBST_ALL_TAC >>
      Cases_on `inst.inst_opcode = PHI` >> simp[]
      >- (`MEM inst bb.bb_instructions` by
            (qpat_x_assum `mm_local_phase _ _ _ = _` mp_tac >>
             Cases_on `EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]` >>
             simp[mm_local_phase_def] >>
             metis_tac[mmSupplyWfProofsTheory.transform_block_mode_supply_phi_origin,
               mmSupplyWfProofsTheory.transform_block_memzero_supply_phi_origin]) >>
          `phi_edge_uses_wf fn bb inst` by
            metis_tac[wf_ssa_def, def_dominates_uses_def] >>
          irule mm_local_prefix_phase_phi_transport >>
          goal_assum (drule_at (Pat `mm_local_prefix _ _ _ k = _`)) >>
          goal_assum (drule_at (Pat `phi_edge_uses_wf _ _ _`)) >>
          simp[] >> metis_tac[]) >>
      rpt strip_tac >>
      `MEM v (venomInst$inst_uses inst)` by
        simp[venomInstTheory.inst_uses_def, passSharedDefsTheory.MEM_operand_vars_eq_Var] >>
      qpat_x_assum `MEM inst bb'.bb_instructions` mp_tac >>
      simp[MEM_EL] >> strip_tac >>
      metis_tac[mm_local_prefix_phase_ordinary_available]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
    metis_tac[wf_function_def, venomInstTheory.fn_labels_def] >>
  `bb''.bb_label <> (EL index fn0.fn_blocks).bb_label` by
    metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
  `MEM bb'' fn0.fn_blocks /\ MEM bb'' fn.fn_blocks` by
    (qpat_x_assum `MEM bb'' fn'.fn_blocks` mp_tac >>
     simp[MEM_LUPDATE] >> metis_tac[MEM_EL]) >>
  Cases_on `inst.inst_opcode = PHI` >> simp[]
  >- (`phi_edge_uses_wf fn bb'' inst` by
        metis_tac[wf_ssa_def, def_dominates_uses_def] >>
      `MEM inst (fn_insts fn0) /\
       ~MEM inst (EL index fn0.fn_blocks).bb_instructions` by
        (conj_tac >- metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM] >>
         metis_tac[wf_function_def, scfg_instruction_block_unique, EL_MEM]) >>
      irule mm_local_prefix_phase_phi_transport >>
      goal_assum (drule_at (Pat `mm_local_prefix _ _ _ _ = _`)) >>
      goal_assum (drule_at (Pat `phi_edge_uses_wf _ _ _`)) >>
      simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  `MEM v (venomInst$inst_uses inst)` by
    simp[venomInstTheory.inst_uses_def, passSharedDefsTheory.MEM_operand_vars_eq_Var] >>
  `def_available_at fn bb'' (SOME inst) v` by
    metis_tac[wf_ssa_def, def_dominates_uses_def] >>
  irule mm_local_prefix_phase_external_available >> metis_tac[]
QED

Definition mm_local_inst_covered_def:
  mm_local_inst_covered s i <=>
    MEM i.inst_id s.irs_used_inst_ids /\ i.inst_id < s.irs_next_inst /\
    list_subset (irSupply$inst_ir_vars i) s.irs_used_vars /\
    list_subset (irSupply$inst_ir_labels i) s.irs_used_labels
End

Theorem mm_local_inst_covered_mono[local]:
  ir_supply_extends s t /\ mm_local_inst_covered s i ==>
  mm_local_inst_covered t i
Proof
  simp[ir_supply_extends_def, mm_local_inst_covered_def, list_subset_def, EVERY_MEM] >>
  metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS]
QED

Theorem mm_local_mode_resources:
  apply_groups_inst_supply mode ns rm s i = (out,t) ==>
  ir_supply_extends s t /\
  (mm_local_inst_covered s i ==> EVERY (mm_local_inst_covered t) out)
Proof
  simp[apply_groups_inst_supply_def] >>
  Cases_on `MEM i.inst_id ns` >> simp[]
  >- (strip_tac >> gvs[irSupplyFreshPropsTheory.ir_supply_extends_refl, mm_local_inst_covered_def,
       mk_nop_from_def, irSupplyTheory.inst_ir_vars_def,
       irSupplyTheory.inst_ir_labels_def, venomInstTheory.inst_uses_def,
       irSupplyTheory.operand_ir_labels_def, venomInstTheory.operand_vars_def,
       list_subset_def]) >>
  Cases_on `ALOOKUP rm i.inst_id` >> simp[]
  >- (strip_tac >> gvs[irSupplyFreshPropsTheory.ir_supply_extends_refl]) >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >>
  gvs[irSupplyTheory.fresh_inst_id_def, AllCaseEqs()] >>
  imp_res_tac irSupplyTheory.fresh_ir_var_contract >>
  gvs[ir_supply_extends_def, mm_local_inst_covered_def,
    mk_bulk_copy_inst_def, mk_load_inst_def, mk_mstore_from_load_def,
    irSupplyTheory.inst_ir_vars_def, irSupplyTheory.inst_ir_labels_def,
    venomInstTheory.inst_uses_def, irSupplyTheory.operand_ir_labels_def,
    venomInstTheory.operand_vars_def, venomInstTheory.operand_var_def,
    list_subset_def, EVERY_MEM] >> metis_tac[]
QED

Theorem mm_local_zero_resources[local]:
  apply_memzero_inst_supply ns rm s i = (out,t) ==>
  ir_supply_extends s t /\
  (mm_local_inst_covered s i ==> EVERY (mm_local_inst_covered t) out)
Proof
  simp[apply_memzero_inst_supply_def] >>
  Cases_on `MEM i.inst_id ns` >> simp[]
  >- (strip_tac >> gvs[irSupplyFreshPropsTheory.ir_supply_extends_refl, mm_local_inst_covered_def,
       mk_nop_from_def, irSupplyTheory.inst_ir_vars_def,
       irSupplyTheory.inst_ir_labels_def, venomInstTheory.inst_uses_def,
       irSupplyTheory.operand_ir_labels_def, venomInstTheory.operand_vars_def,
       list_subset_def]) >>
  Cases_on `ALOOKUP rm i.inst_id` >> simp[]
  >- (strip_tac >> gvs[irSupplyFreshPropsTheory.ir_supply_extends_refl]) >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >>
  gvs[irSupplyTheory.fresh_inst_id_def, AllCaseEqs()] >>
  imp_res_tac irSupplyTheory.fresh_ir_var_contract >>
  gvs[ir_supply_extends_def, mm_local_inst_covered_def,
    mk_zero_store_inst_def, mk_memzero_calldatacopy_def,
    irSupplyTheory.inst_ir_vars_def, irSupplyTheory.inst_ir_labels_def,
    venomInstTheory.inst_uses_def, irSupplyTheory.operand_ir_labels_def,
    venomInstTheory.operand_vars_def, venomInstTheory.operand_var_def,
    list_subset_def, EVERY_MEM] >> metis_tac[]
QED

Theorem mm_local_list_resources:
  (!s i out t. f s i = (out,t) ==>
    ir_supply_extends s t /\
    (mm_local_inst_covered s i ==> EVERY (mm_local_inst_covered t) out)) ==>
  !xs s ys t. mm_flat_map_supply f s xs = (ys,t) ==>
    ir_supply_extends s t /\
    (EVERY (mm_local_inst_covered s) xs ==> EVERY (mm_local_inst_covered t) ys)
Proof
  strip_tac >> Induct >> simp[mm_flat_map_supply_def, irSupplyFreshPropsTheory.ir_supply_extends_refl] >>
  rpt gen_tac >> strip_tac >> gvs[AllCaseEqs()] >>
  qpat_assum `!s i out t. f s i = _ ==> _` drule >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  conj_tac >- metis_tac[irSupplyFreshPropsTheory.ir_supply_extends_trans] >>
  strip_tac >>
  `EVERY (mm_local_inst_covered s1) xs` by
    (gvs[EVERY_MEM] >> metis_tac[mm_local_inst_covered_mono]) >>
  simp[EVERY_APPEND] >> gvs[EVERY_MEM] >> metis_tac[mm_local_inst_covered_mono]
QED

Theorem mm_local_phase_resources[local]:
  mm_local_phase dfg phase (bb,s) = (cc,t) ==>
  ir_supply_extends s t /\ cc.bb_label = bb.bb_label /\
  (EVERY (mm_local_inst_covered s) bb.bb_instructions ==>
    EVERY (mm_local_inst_covered t) cc.bb_instructions)
Proof
  Cases_on `phase` >>
  simp[mm_local_phase_def, transform_block_mode_supply_def,
    transform_block_memzero_supply_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule_at (Pat `mm_flat_map_supply _ _ _ = _`) mm_local_list_resources >>
  (impl_tac >- metis_tac[mm_local_mode_resources, mm_local_zero_resources]) >> simp[]
QED

Theorem mm_local_prefix_resources[local]:
  !fn0 supply index k bb sk.
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) ==>
  ir_supply_extends supply sk /\ bb.bb_label = (EL index fn0.fn_blocks).bb_label /\
  (EVERY (mm_local_inst_covered supply) (EL index fn0.fn_blocks).bb_instructions ==>
    EVERY (mm_local_inst_covered sk) bb.bb_instructions)
Proof
  ntac 3 gen_tac >> Induct_on `k`
  >- simp[mm_local_prefix_zero, irSupplyFreshPropsTheory.ir_supply_extends_refl] >>
  rpt gen_tac >> strip_tac >>
  `k < 4 /\ k <= 4` by decide_tac >>
  Cases_on `mm_local_prefix fn0 supply index k` >>
  rename1 `mm_local_prefix fn0 supply index k = (prev,sp)` >>
  `ir_supply_extends supply sp /\ prev.bb_label = (EL index fn0.fn_blocks).bb_label /\
    (EVERY (mm_local_inst_covered supply) (EL index fn0.fn_blocks).bb_instructions ==>
      EVERY (mm_local_inst_covered sp) prev.bb_instructions)` by
    (first_x_assum irule >> simp[]) >>
  `mm_local_phase (dfg_build_function fn0)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (prev,sp) = (bb,sk)` by metis_tac[mm_local_prefix_suc] >>
  drule mm_local_phase_resources >> strip_tac >>
  metis_tac[irSupplyFreshPropsTheory.ir_supply_extends_trans]
QED

Theorem mm_local_supply_coverage:
  ir_supply_covers_fn s fn <=>
  MEM fn.fn_name s.irs_used_labels /\
  !bb. MEM bb fn.fn_blocks ==>
    MEM bb.bb_label s.irs_used_labels /\
    EVERY (mm_local_inst_covered s) bb.bb_instructions
Proof
  rewrite_tac[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
    irSupplyTheory.fn_ir_vars_def, irSupplyTheory.fn_ir_labels_def,
    list_subset_def] >>
  simp[EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF,
    irSupplyTheory.block_ir_inst_ids_def, irSupplyTheory.block_ir_vars_def,
    irSupplyTheory.block_ir_labels_def] >>
  simp[EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF,
    mm_local_inst_covered_def, list_subset_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem mm_local_prefix_supply_covers:
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) ==>
  ir_supply_covers_fn sk (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
Proof
  strip_tac >> drule_all mm_local_prefix_resources >> strip_tac >>
  `MEM (EL index fn0.fn_blocks) fn0.fn_blocks` by simp[EL_MEM] >>
  `MEM fn0.fn_name supply.irs_used_labels /\
   !b. MEM b fn0.fn_blocks ==>
     MEM b.bb_label supply.irs_used_labels /\
     EVERY (mm_local_inst_covered supply) b.bb_instructions` by
    gvs[mm_local_supply_coverage] >>
  `EVERY (mm_local_inst_covered sk) bb.bb_instructions` by metis_tac[] >>
  simp[mm_local_supply_coverage] >> conj_tac
  >- (gvs[ir_supply_extends_def, list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  `!b. MEM b fn0.fn_blocks ==>
    MEM b.bb_label sk.irs_used_labels /\
    EVERY (mm_local_inst_covered sk) b.bb_instructions` by
    (rpt strip_tac
     >- (gvs[ir_supply_extends_def, list_subset_def, EVERY_MEM] >> metis_tac[]) >>
     gvs[EVERY_MEM] >> metis_tac[mm_local_inst_covered_mono]) >>
  rpt strip_tac >> gvs[MEM_LUPDATE] >> metis_tac[EL_MEM]
QED

Theorem mm_local_prefix_function_wf:
  fn_inst_wf fn0 /\ wf_function fn0 /\ ssa_form fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) ==>
  wf_function (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
Proof
  strip_tac >>
  `EVERY (\i. i.inst_id < supply.irs_next_inst)
    (EL index fn0.fn_blocks).bb_instructions` by
    (gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
      irSupplyTheory.block_ir_inst_ids_def, EVERY_MEM, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM, MEM_MAP]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (EL index fn0.fn_blocks).bb_instructions)` by
    metis_tac[wf_function_def, mmWfProofsTheory.fn_inst_ids_distinct_block, EL_MEM] >>
  drule_all mm_local_prefix_ids >> strip_tac >>
  drule_all mm_local_prefix_wf_last >> strip_tac >>
  `fn_inst_ids_distinct (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)` by
    (simp[fn_inst_ids_distinct_def] >> irule (cj 1 mm_projection_lupdate_ids) >>
     gvs[wf_function_def, fn_inst_ids_distinct_def, ir_supply_covers_fn_def,
       irSupplyTheory.fn_ir_inst_ids_def, irSupplyTheory.block_ir_inst_ids_def] >>
     qexistsl [`supply.irs_next_inst`, `sk.irs_next_inst`] >>
     gvs[irSupplyTheory.block_ir_inst_ids_def, EVERY_MAP, combinTheory.o_DEF] >>
     conj_tac
     >- (rpt strip_tac >> gvs[MEM_MAP] >> metis_tac[]) >>
     gvs[EVERY_FLAT, EVERY_MAP, irSupplyTheory.block_ir_inst_ids_def,
       combinTheory.o_DEF]) >>
  irule mmWfProofsTheory.indexed_replacement_wf >> simp[] >>
  `bb.bb_instructions <> [] /\ (EL index fn0.fn_blocks).bb_instructions <> []` by
    metis_tac[wf_function_def, EL_MEM, bb_well_formed_def] >>
  simp[venomInstTheory.bb_succs_def] >>
  Cases_on `bb.bb_instructions` >>
  Cases_on `(EL index fn0.fn_blocks).bb_instructions` >> gvs[]
QED

Theorem mm_local_prefix_frame[local]:
  !fn0 supply index k bb sk L R.
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (EL index fn0.fn_blocks).bb_instructions) /\
  EVERY (\i. i.inst_id < supply.irs_next_inst)
    (EL index fn0.fn_blocks).bb_instructions /\
  ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs)
    (EL index fn0.fn_blocks).bb_instructions) ++ R) /\
  list_subset (L ++ FLAT (MAP (\i. i.inst_outputs)
    (EL index fn0.fn_blocks).bb_instructions) ++ R) supply.irs_used_vars ==>
  ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions) ++ R) /\
  list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions) ++ R) sk.irs_used_vars
Proof
  ntac 3 gen_tac >> Induct_on `k`
  >- simp[mm_local_prefix_zero] >>
  rpt gen_tac >> strip_tac >>
  `k < 4` by decide_tac >>
  Cases_on `mm_local_prefix fn0 supply index k` >>
  rename1 `mm_local_prefix fn0 supply index k = (prev,sp)` >>
  `ALL_DISTINCT (L ++ FLAT (MAP (\i. i.inst_outputs) prev.bb_instructions) ++ R) /\
   list_subset (L ++ FLAT (MAP (\i. i.inst_outputs) prev.bb_instructions) ++ R) sp.irs_used_vars` by
    (first_x_assum irule >> simp[]) >>
  `mm_local_phase (mm_local_prefix_dfg fn0 supply index k)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (prev,sp) = (bb,sk)` by metis_tac[mm_local_prefix_suc] >>
  Cases_on `EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]` >>
  gvs[mm_local_phase_def] >>
  metis_tac[mmSupplySsaProofsTheory.mm_mode_supply_context,
    mmSupplySsaProofsTheory.mm_memzero_supply_context_block]
QED

Theorem mm_local_prefix_ssa_form[local]:
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  wf_function fn0 /\
  index < LENGTH fn0.fn_blocks /\ ssa_form fn0 /\
  ir_supply_covers_fn supply fn0 ==>
  ssa_form (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
Proof
  strip_tac >>
  `list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn0))) supply.irs_used_vars` by
    (simp[venomInstTheory.fn_insts_def] >> irule mmSupplySsaProofsTheory.mm_outputs_covered_blocks >>
     gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_vars_def]) >>
  mp_tac (Q.SPECL [`fn0`,`supply`,`index`,`k`,`bb`,`sk`,
    `FLAT (MAP (\b. FLAT (MAP (\i. i.inst_outputs) b.bb_instructions))
      (TAKE index fn0.fn_blocks))`,
    `FLAT (MAP (\b. FLAT (MAP (\i. i.inst_outputs) b.bb_instructions))
      (DROP (SUC index) fn0.fn_blocks))`] mm_local_prefix_frame) >>
  (impl_tac >-
    (simp[] >>
     `FLAT (MAP (\b. FLAT (MAP (\i. i.inst_outputs) b.bb_instructions)) fn0.fn_blocks) =
       FLAT (MAP (\b. FLAT (MAP (\i. i.inst_outputs) b.bb_instructions)) (TAKE index fn0.fn_blocks)) ++
       FLAT (MAP (\i. i.inst_outputs) (EL index fn0.fn_blocks).bb_instructions) ++
       FLAT (MAP (\b. FLAT (MAP (\i. i.inst_outputs) b.bb_instructions)) (DROP (SUC index) fn0.fn_blocks))` by
       (irule (BETA_RULE (Q.INST
         [`p` |-> `\b:basic_block. FLAT (MAP (\i. i.inst_outputs) b.bb_instructions)`]
         (INST_TYPE [alpha |-> ``:basic_block``, beta |-> ``:string``]
           mm_flat_projection_split))) >> simp[]) >>
     pop_assum (fn th => REWRITE_TAC[GSYM th]) >>
     gvs[ssa_form_def, venomInstTheory.fn_insts_def, mmWfProofsTheory.block_outputs_projection])) >>
  strip_tac >>
  simp[ssa_form_def, venomInstTheory.fn_insts_def, mmWfProofsTheory.block_outputs_projection] >>
  `LUPDATE bb index fn0.fn_blocks = TAKE index fn0.fn_blocks ++ bb :: DROP (SUC index) fn0.fn_blocks` by
    (irule passSharedListTheory.lupdate_take_drop >> simp[]) >>
  asm_rewrite_tac[] >> simp[MAP_APPEND,FLAT_APPEND]

QED

Theorem mm_local_prefix_inst_wf:
  !fn0 supply index k bb sk.
  fn_inst_wf fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) ==>
  fn_inst_wf (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
Proof
  ntac 3 gen_tac >> Induct_on `k`
  >- simp[mm_local_prefix_zero, LUPDATE_SAME] >>
  rpt gen_tac >> strip_tac >>
  `k < 4` by decide_tac >>
  Cases_on `mm_local_prefix fn0 supply index k` >>
  rename1 `mm_local_prefix fn0 supply index k = (prev,sp)` >>
  `fn_inst_wf (fn0 with fn_blocks := LUPDATE prev index fn0.fn_blocks)` by
    (first_x_assum irule >> simp[]) >>
  `EVERY inst_wf prev.bb_instructions` by
    (gvs[fn_inst_wf_compute, EVERY_MEM] >> metis_tac[MEM_LUPDATE]) >>
  `mm_local_phase (dfg_build_function fn0)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (prev,sp) = (bb,sk)` by metis_tac[mm_local_prefix_suc] >>
  `EVERY inst_wf bb.bb_instructions` by
    (Cases_on `EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]` >>
     gvs[mm_local_phase_def] >>
     metis_tac[transform_block_mode_supply_inst_wf,
       transform_block_memzero_supply_inst_wf]) >>
  gvs[fn_inst_wf_compute, EVERY_MEM, MEM_LUPDATE] >> metis_tac[]
QED

Theorem mm_local_prefix_wf_ssa[local]:
  !fn0 supply index k bb sk.
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) ==>
  wf_ssa (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
Proof
  ntac 3 gen_tac >> Induct_on `k`
  >- simp[mm_local_prefix_zero, LUPDATE_SAME] >>
  rpt gen_tac >> strip_tac >>
  `k < 4 /\ k <= 4 /\ ssa_form fn0` by (gvs[wf_ssa_def] >> decide_tac) >>
  Cases_on `mm_local_prefix fn0 supply index k` >>
  rename1 `mm_local_prefix fn0 supply index k = (prev,sp)` >>
  `wf_ssa (fn0 with fn_blocks := LUPDATE prev index fn0.fn_blocks)` by
    (first_x_assum irule >> simp[]) >>
  `fn_inst_wf (fn0 with fn_blocks := LUPDATE prev index fn0.fn_blocks) /\
    wf_function (fn0 with fn_blocks := LUPDATE prev index fn0.fn_blocks)` by
    metis_tac[mm_local_prefix_inst_wf, mm_local_prefix_function_wf] >>
  `mm_local_phase (mm_local_prefix_dfg fn0 supply index k)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (prev,sp) = (bb,sk)` by metis_tac[mm_local_prefix_suc] >>
  `def_dominates_uses (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)` by
    (irule mm_local_prefix_phase_dominates_uses >>
     goal_assum (drule_at (Pat `mm_local_prefix _ _ _ k = _`)) >> simp[] >>
     metis_tac[mm_local_prefix_dfg_matches]) >>
  simp[wf_ssa_def] >> irule mm_local_prefix_ssa_form >> metis_tac[]
QED

Theorem mm_local_prefix_structure:
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks ==>
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
  ir_supply_covers_fn sk fn /\ fn_entry_label fn = fn_entry_label fn0
Proof
  strip_tac >>
  `ssa_form fn0` by gvs[wf_ssa_def] >>
  `EVERY (\i. i.inst_id < supply.irs_next_inst)
    (EL index fn0.fn_blocks).bb_instructions` by
    (gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
      irSupplyTheory.block_ir_inst_ids_def, EVERY_MEM, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM, MEM_MAP]) >>
  drule_all mm_local_prefix_cfg_transport >> strip_tac >>
  `fn_inst_wf fn` by metis_tac[mm_local_prefix_inst_wf] >>
  `wf_function fn` by metis_tac[mm_local_prefix_function_wf] >>
  `wf_ssa fn` by metis_tac[mm_local_prefix_wf_ssa] >>
  `ir_supply_covers_fn sk fn` by metis_tac[mm_local_prefix_supply_covers] >>
  simp[]
QED

Theorem mm_local_phase_structure:
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  phase_dfg = mm_local_prefix_dfg fn0 supply index k /\
  mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks ==>
  fn_inst_wf fn' /\ wf_function fn' /\ wf_ssa fn' /\ all_reachable fn' /\
  ir_supply_covers_fn sk' fn' /\ fn_entry_label fn' = fn_entry_label fn0
Proof
  strip_tac >>
  `SUC k <= 4 /\ mm_local_prefix fn0 supply index (SUC k) = (bb',sk')` by
    (simp[mm_local_prefix_suc] >> decide_tac) >>
  irule mm_local_prefix_structure >> metis_tac[]
QED
