(* Local memmerging phase: copy-phase trace safety. *)
Theory mmLocalSafeExecutionProofs
Ancestors
  mmDfgProofs simplifyCfgFrameRf[qualified,ignore_grammar]
  venomFnInstsProofs venomInst memoryReadRel
  mmSupplyWfProofs mmSupplySsaProofs mmTransformSupply mmCopyEquiv dftGasFromListTraceDefs unitMemInv o1PassLift
  venomFnScheduleRunner allocaRemapSSA o1MakeSsaCfg makeSsaCurrentWfSsa
  cfgWf venomWf stateEquiv rich_list mmTransform mmScan mmCopy list sorting
  simplifyCfgPhiSemantics simplifyCfgFixupStatic basePtrProofs mmTraceProofs frameViewMemory dftCommutation
  regularMemorySim rangeAnalysisProofs dftIndexedExec removeUnusedProofs analysisSimProofsBase
  mmLocalStructureProofs mmLocalPrefix
  mmLocalCaptureProofs
  mmLocalPendingProofs
  mmLocalReplayProofs
  mmLocalMem2MemProofs
  venomTransformStructureProps venomWriteReplayProps venomExecutionReplayProps irSupplyFreshProps
Libs
  wordsLib finite_mapLib stepInstBaseLib

Overload static_mem_ok[local] = ``mmTraceProofs$mm_static_mem_ok``

Theorem mm_local_mode_no_output_recognition[local]:
  i.inst_outputs = [] /\
  apply_groups_inst_supply mode ns rm s i = (out,s') /\
  (!v. p = Var v ==> MEM v s.irs_used_vars) /\
  (!v. q = Var v ==> MEM v s.irs_used_vars) ==>
  same_after_assigns (REVERSE out ++ xs) p q = same_after_assigns xs p q
Proof
  strip_tac >> Cases_on `p = q`
  >- simp[contextCodegenRelPropsTheory.same_after_assigns_refl] >>
  Cases_on `fresh_ir_var (SND (fresh_inst_id s))` >>
  drule (cj 1 irSupplyTheory.fresh_ir_var_contract) >> strip_tac >>
  gvs[apply_groups_inst_supply_def, AllCaseEqs()] >>
  gvs[mk_nop_from_def, mk_bulk_copy_inst_def, mk_load_inst_def,
      mk_mstore_from_load_def, irSupplyTheory.fresh_inst_id_def] >>
  Cases_on `p` >> Cases_on `q` >>
  gvs[contextCodegenRelTheory.same_after_assigns_def,
      contextCodegenRelTheory.step_back_assign_def, mode_load_opcode_def,
      mode_copy_opcode_def] >>
  rpt IF_CASES_TAC >> gvs[] >> metis_tac[]
QED

Theorem mm_local_mode_same_after_assigns[local]:
  !xs p q.
    EVERY (\i. MEM i bb.bb_instructions /\
      !v. MEM (Var v) i.inst_operands ==> MEM v sk.irs_used_vars) xs /\
    (!i. MEM i bb.bb_instructions ==> ?es es'. ir_supply_extends sk es /\
      apply_groups_inst_supply mode ns rs es i = (chunk i,es')) /\
    (!i. MEM i bb.bb_instructions /\ i.inst_opcode = ASSIGN ==> chunk i = [i]) /\
    (!i g. MEM i bb.bb_instructions /\ ALOOKUP rs i.inst_id = SOME g ==>
      i.inst_outputs = []) /\
    (!v. p = Var v ==> MEM v sk.irs_used_vars) /\
    (!v. q = Var v ==> MEM v sk.irs_used_vars) /\
    same_after_assigns (REVERSE xs) p q ==>
    same_after_assigns (REVERSE (FLAT (MAP chunk xs))) p q
Proof
  Induct using SNOC_INDUCT >- simp[] >>
  rpt gen_tac >>
  simp[SNOC_APPEND, MAP_APPEND, FLAT_APPEND, REVERSE_APPEND] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `p = q` >- simp[contextCodegenRelPropsTheory.same_after_assigns_refl] >>
  Cases_on `chunk x = [x]`
  >- (fs[contextCodegenRelTheory.same_after_assigns_def] >>
      Cases_on `step_back_assign x p` >> Cases_on `step_back_assign x q` >> gvs[] >>
      rename1 `step_back_assign x p = SOME p1` >>
      rename1 `step_back_assign x q = SOME q1` >>
      `(!v. p1 = Var v ==> MEM v sk.irs_used_vars) /\
       (!v. q1 = Var v ==> MEM v sk.irs_used_vars)` by
        (qpat_x_assum `!p q. _` kall_tac >>
         metis_tac[contextCodegenRelPropsTheory.step_back_assign_preserves_vars]) >>
      first_x_assum irule >> asm_rewrite_tac[]) >>
  `x.inst_opcode <> ASSIGN` by metis_tac[] >>
  `same_after_assigns (REVERSE xs) p q` by
    (qpat_x_assum `same_after_assigns (x :: REVERSE xs) _ _` mp_tac >>
     simp[contextCodegenRelTheory.same_after_assigns_def] >>
     Cases_on `step_back_assign x p` >> Cases_on `step_back_assign x q` >>
     simp[] >> metis_tac[simplifyCfgFrameRfTheory.scfg_step_back_nonassign]) >>
  `same_after_assigns (REVERSE (FLAT (MAP chunk xs))) p q` by
    (first_x_assum irule >> asm_rewrite_tac[]) >>
  qpat_assum `!i. MEM i bb.bb_instructions ==> _`
    (qspec_then `x` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `es` (qx_choose_then `es'` strip_assume_tac)) >>
  Cases_on `x.inst_outputs = []`
  >- (mp_tac (Q.INST [`i` |-> `x:instruction`, `rm` |-> `rs`, `out` |-> `chunk (x:instruction)`, `s` |-> `es`,
        `s'` |-> `es'`, `xs` |-> `REVERSE (FLAT (MAP (chunk:instruction -> instruction list) xs))`]
        mm_local_mode_no_output_recognition) >>
      impl_tac >-
        (fs[ir_supply_extends_def, list_subset_def, EVERY_MEM] >> metis_tac[]) >>
      simp[]) >>
  `ALOOKUP rs x.inst_id = NONE` by
    (Cases_on `ALOOKUP rs x.inst_id` >> simp[] >> metis_tac[]) >>
  `chunk x = [mk_nop_from x]` by
    (qpat_x_assum `apply_groups_inst_supply _ _ _ _ _ = _` mp_tac >>
     simp[apply_groups_inst_supply_def] >> IF_CASES_TAC >> simp[]) >>
  Cases_on `p` >> Cases_on `q` >>
  gvs[mk_nop_from_def, contextCodegenRelTheory.same_after_assigns_def,
    contextCodegenRelTheory.step_back_assign_def]
QED

Theorem mm_local_copy_chunk_other_opcode:
  wf_ssa fn0 /\ wf_function fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  gs = (scan_block phase_dfg mode bb).ss_flushed /\
  rs = rep_map_of_groups bb.bb_instructions gs /\
  (!id. MEM id ns ==> ALOOKUP rs id = NONE /\ ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
  (!i. MEM i bb.bb_instructions ==> ?es es'. ir_supply_extends sk es /\
    apply_groups_inst_supply mode ns rs es i = (chunk i,es')) /\
  MEM i bb.bb_instructions /\ i.inst_opcode <> MSTORE /\
  i.inst_opcode <> mode_copy_opcode mode /\ i.inst_opcode <> mode_load_opcode mode ==>
  chunk i = [i]
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\x. x.inst_id) bb.bb_instructions)` by
    metis_tac[mm_local_prefix_wf_id_distinct] >>
  qpat_assum `!i. MEM i bb.bb_instructions ==> _`
    (qspec_then `i` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  irule mm_local_copy_chunk_unchanged >> metis_tac[]
QED

Theorem mm_local_prefix_in_revert_forward:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  gs = (scan_block phase_dfg mode bb).ss_flushed /\
  rs = rep_map_of_groups bb.bb_instructions gs /\
  (!id. MEM id ns ==> ALOOKUP rs id = NONE /\ ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
  (!i. MEM i bb.bb_instructions ==> ?es es'. ir_supply_extends sk es /\
    apply_groups_inst_supply mode ns rs es i = (chunk i,es')) /\
  transform_block_mode_supply phase_dfg mode sk bb = (bb',sk') /\
  bb'.bb_instructions = FLAT (MAP chunk bb.bb_instructions) /\
  pre = FLAT (MAP chunk (TAKE n bb.bb_instructions)) /\
  s.vs_current_bb = bb.bb_label /\ s.vs_inst_idx = n /\
  t.vs_current_bb = bb.bb_label /\ t.vs_inst_idx = LENGTH pre /\
  in_revert_forward (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) s ==>
  in_revert_forward (fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks) t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `wf_function (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)` by
    (irule mm_local_prefix_function_wf >> metis_tac[wf_ssa_def]) >>
  `fn_inst_wf (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)` by
    (irule mm_local_prefix_inst_wf >> metis_tac[]) >>
  `ir_supply_covers_fn sk (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)` by
    (irule mm_local_prefix_supply_covers >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[mm_local_prefix_wf_id_distinct] >>
  `MEM bb (LUPDATE bb index fn0.fn_blocks)` by simp[MEM_LUPDATE] >>
  `EVERY (\i. inst_wf i /\
    !v. MEM (Var v) i.inst_operands ==> MEM v sk.irs_used_vars) bb.bb_instructions` by
    (gvs[fn_inst_wf_def,mm_local_supply_coverage,EVERY_MEM] >>
     rpt strip_tac >- metis_tac[] >>
     `mm_local_inst_covered sk i` by metis_tac[] >>
     gvs[mm_local_inst_covered_def,irSupplyTheory.inst_ir_vars_def,
       list_subset_def,EVERY_MEM,venomInstTheory.inst_uses_def,
       passSharedDefsTheory.MEM_operand_vars_eq_Var] >> metis_tac[]) >>
  `!x. MEM x bb.bb_instructions /\
    x.inst_opcode IN {ASSIGN; RETURNDATACOPY; REVERT} ==> chunk x = [x]` by
    (rpt strip_tac >>
     irule (Q.INST [`i` |-> `x:instruction`] mm_local_copy_chunk_other_opcode) >>
     conj_tac >- fs[] >>
     qexistsl [`bb`,`fn0`,`gs`,`index`,`k`,`mode`,`ns`,`phase_dfg`,`rs`,`sk`,`supply`] >>
     asm_rewrite_tac[] >>
     Cases_on `mode` >> gvs[mode_copy_opcode_def, mode_load_opcode_def]) >>
  `!i g. MEM i bb.bb_instructions /\ ALOOKUP rs i.inst_id = SOME g ==>
    i.inst_outputs = []` by
    (rpt strip_tac >>
     `inst_wf i` by fs[EVERY_MEM] >>
     `ALOOKUP (rep_map_of_groups bb.bb_instructions
       (scan_block phase_dfg mode bb).ss_flushed) i.inst_id = SOME g` by metis_tac[] >>
     drule_all mm_local_prefix_rep_write >>
     simp[pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
     strip_tac >> fs[inst_wf_def]) >>
  `!j p q.
    (!v. p = Var v ==> MEM v sk.irs_used_vars) /\
    (!v. q = Var v ==> MEM v sk.irs_used_vars) /\
    same_after_assigns (REVERSE (TAKE j bb.bb_instructions)) p q ==>
    same_after_assigns (REVERSE (FLAT (MAP chunk (TAKE j bb.bb_instructions)))) p q` by
    (rpt gen_tac >> strip_tac >>
     irule mm_local_mode_same_after_assigns >>
     conj_tac >- (qexistsl [`bb`,`mode`,`ns`,`rs`,`sk`] >> asm_rewrite_tac[] >>
       conj_tac >- metis_tac[pred_setTheory.IN_INSERT] >>
       simp[EVERY_MEM] >> rpt strip_tac >>
       drule MEM_TAKE >> fs[EVERY_MEM] >> metis_tac[]) >>
     first_assum ACCEPT_TAC) >>
  `bb'.bb_label = bb.bb_label` by metis_tac[transform_block_mode_supply_label] >>
  `LUPDATE bb' index (LUPDATE bb index fn0.fn_blocks) =
    LUPDATE bb' index fn0.fn_blocks` by
    (irule LIST_EQ >> simp[EL_LUPDATE]) >>
  mp_tac (Q.INST [`fn` |-> `fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks`,
    `P` |-> `set sk.irs_used_vars`] mm_local_in_revert_forward_transport) >>
  (impl_tac >- (simp[EL_LUPDATE] >> gvs[wf_function_def,venomInstTheory.fn_labels_def])) >>
  simp[]
QED

Theorem mm_zero_write_preserved:
  ssa_form fn' /\
  (!c. MEM c (fn_insts fn) /\ c.inst_opcode = CALLDATASIZE ==> MEM c (fn_insts fn')) /\
  mm_zero_write fn i ==>
  mm_zero_write fn' i
Proof
  strip_tac >>
  `!v c. dfg_get_def (dfg_build_function fn) v = SOME c /\
    c.inst_opcode = CALLDATASIZE ==> dfg_get_def (dfg_build_function fn') v = SOME c` by
    (rpt strip_tac >>
     qpat_assum `dfg_get_def (dfg_build_function fn) v = SOME c`
       (strip_assume_tac o MATCH_MP (SPEC_ALL dfgCorrectnessProofTheory.dfg_build_function_correct_proof)) >>
     `MEM c (fn_insts fn')` by metis_tac[] >>
     `?c'. dfg_get_def (dfg_build_function fn') v = SOME c'` by
       metis_tac[dfgCorrectnessProofTheory.dfg_build_function_defs_complete_proof] >>
     qpat_assum `dfg_get_def (dfg_build_function fn') v = SOME c'`
       (strip_assume_tac o MATCH_MP (SPEC_ALL dfgCorrectnessProofTheory.dfg_build_function_correct_proof)) >>
     `c = c'` by
       (fs[ssa_form_def] >> metis_tac[venomWfPropsTheory.distinct_projection_member_eq]) >>
     simp[]) >>
  qpat_x_assum `mm_zero_write fn i` mp_tac >>
  simp[mm_zero_write_def, is_calldatasize_copy_def] >>
  rpt (CASE_TAC >> gvs[]) >> strip_tac >> gvs[] >> metis_tac[optionTheory.SOME_11, optionTheory.NOT_SOME_NONE]
QED

Theorem mm_local_copy_zero_write:
  wf_ssa fn0 /\ wf_function fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  gs = (scan_block phase_dfg mode bb).ss_flushed /\
  rs = rep_map_of_groups bb.bb_instructions gs /\
  (!id. MEM id ns ==> ALOOKUP rs id = NONE /\ ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
  (!i. MEM i bb.bb_instructions ==> ?es es'. ir_supply_extends sk es /\
    apply_groups_inst_supply mode ns rs es i = (chunk i,es')) /\
  transform_block_mode_supply phase_dfg mode sk bb = (bb',sk') /\
  bb'.bb_instructions = FLAT (MAP chunk bb.bb_instructions) /\
  mm_zero_write (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) i ==>
  mm_zero_write (fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks) i
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ssa_form fn0` by fs[wf_ssa_def] >>
  drule_all mm_local_prefix_dfg_frame >> strip_tac >>
  `mm_supply_dfg_inv rest (bb.bb_instructions,phase_dfg,sk)` by
    (qpat_assum `!cc. PERM _ _` (qspec_then `bb` mp_tac) >>
     disch_then (mp_tac o MATCH_MP (Q.INST [`dfg` |-> `phase_dfg`] mm_dfg_matches_perm)) >>
     fs[mm_supply_dfg_inv_def]) >>
  `?g. mm_local_phase_step (bb,phase_dfg,sk) (SOME mode) = (bb',g,sk')` by
    (qpat_x_assum `transform_block_mode_supply _ _ _ _ = _` mp_tac >>
     simp[transform_block_mode_supply_def, mm_local_phase_step_def] >>
     Cases_on `mm_transform_mode (\m reps. apply_groups_inst_supply m [] reps)
       mode (bb,phase_dfg,sk)` >>
     rename1 `mm_transform_mode _ _ _ = (cc,tail)` >>
     Cases_on `tail` >> simp[]) >>
  `ssa_form (fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks)` by
    (drule_all mm_local_phase_supply_dfg >> strip_tac >>
     qpat_assum `!cc. PERM _ _` (qspec_then `bb'` mp_tac) >>
     disch_then (mp_tac o MATCH_MP (Q.ISPEC `\i:instruction. i.inst_outputs` PERM_MAP)) >>
     rewrite_tac[ssa_form_def] >>
     disch_then (SUBST1_TAC o MATCH_MP ALL_DISTINCT_PERM o MATCH_MP PERM_FLAT) >>
     gvs[mm_supply_dfg_inv_def]) >>
  irule mm_zero_write_preserved >> conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks` >>
  asm_rewrite_tac[] >>
  qx_gen_tac `c` >> strip_tac >>
  `MEM c bb.bb_instructions \/ MEM c rest` by
    (qpat_assum `!cc. PERM _ _` (qspec_then `bb` (mp_tac o MATCH_MP PERM_MEM_EQ)) >>
     metis_tac[MEM_APPEND]) >>
  qpat_assum `!cc. PERM _ _` (qspec_then `bb'` (mp_tac o MATCH_MP PERM_MEM_EQ)) >>
  disch_then (fn th => pure_rewrite_tac[th, MEM_APPEND]) >>
  Cases_on `MEM c rest` >> simp[] >>
  `MEM c bb.bb_instructions` by metis_tac[] >>
  `chunk c = [c]` by
    (mp_tac (Q.INST [`i` |-> `c`] mm_local_copy_chunk_other_opcode) >>
     impl_tac >- (asm_rewrite_tac[] >> Cases_on `mode` >>
       gvs[mode_copy_opcode_def, mode_load_opcode_def]) >>
     simp[]) >>
  simp[MEM_FLAT, MEM_MAP] >> metis_tac[MEM]
QED

Theorem mm_local_representative_static_bounds[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  MEM (SOME Mem2Mem) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  h = phi_prefix_length is /\ h <= r /\ r < LENGTH is /\ MEM g gs /\
  rep_of_group is g = SOME ((EL r is).inst_id,g) /\
  (!q. h <= q /\ q <= r ==> (H q).vs_inst_idx = q /\
    (H q).vs_current_bb = bb.bb_label /\
    mm_mem_ok L eom ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
      (EL q is) (H q) /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u) ==>
  g.cg_length = 0 \/
  (g.cg_dst + g.cg_length <= eom /\ g.cg_src + g.cg_length <= eom)
Proof
  strip_tac >> Cases_on `g.cg_length = 0` >- simp[] >> simp[] >>
  qabbrev_tac `due = FILTER (\j. mm_local_rep_index is gs j = r)
    (mm_local_pending_indices is gs r)` >>
  `mm_local_group_coverage is (LENGTH is)
    (\p. OPTION_MAP (\(d,l). (d,REPLICATE l (0w:word8)))
      (mm_local_write_footprint (EL p is))) g` by
    (`MEM g (scan_block phase_dfg Mem2Mem bb).ss_flushed` by metis_tac[] >>
     drule_all (Q.INST [`cap` |-> `\p. OPTION_MAP (\(d,l). (d,REPLICATE l (0w:word8)))
      (mm_local_write_footprint (EL p is))`] mm_local_final_footprint_extent |> SRULE []) >> simp[]) >>
  `?j dj lj. j < LENGTH is /\ MEM (EL j is).inst_id g.cg_inst_ids /\
    mm_local_write_footprint (EL j is) = SOME (dj,lj) /\
    dj <= g.cg_dst + g.cg_length - 1 /\
    g.cg_dst + g.cg_length - 1 < dj + lj` by
    (qpat_x_assum `mm_local_group_coverage _ _ _ _` mp_tac >>
     pure_rewrite_tac[mm_local_group_coverage_def] >>
     disch_then (qspec_then `g.cg_dst + g.cg_length - 1` mp_tac) >>
     `g.cg_dst <= g.cg_dst + g.cg_length - 1 /\
       g.cg_dst + g.cg_length - 1 < g.cg_dst + g.cg_length` by decide_tac >>
     simp[] >> strip_tac >>
     rename1 `mm_local_write_footprint (EL j bb.bb_instructions) = SOME pair` >>
     PairCases_on `pair` >>
     qexists_tac `j` >> qexists_tac `pair0` >> qexists_tac `pair1` >>
     gvs[] >> decide_tac) >>
  `due = FILTER (\j. mm_local_rep_index is gs j = r)
    (mm_local_pending_indices is gs r)` by simp[Abbr `due`] >>
  `MEM j (due ++ [r])` by metis_tac[mm_local_canonical_due_footprint_indices] >>
  `h <= j /\ j <= r` by
    (Cases_on `j = r` >- gvs[] >>
     `MEM j (mm_local_pending_indices is gs r)` by gvs[Abbr `due`, MEM_FILTER] >>
     drule mm_local_pending_indices_after_phis >>
     gvs[mm_local_pending_indices_mem] >> decide_tac) >>
  `wf_function (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)` by
    (irule mm_local_prefix_function_wf >> metis_tac[wf_ssa_def]) >>
  `MEM bb (LUPDATE bb index fn0.fn_blocks)` by simp[listTheory.MEM_LUPDATE] >>
  `lookup_block bb.bb_label (LUPDATE bb index fn0.fn_blocks) = SOME bb` by
    (mp_tac (Q.SPECL [`fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks`, `bb`]
       venomExecProofsTheory.wf_lookup_block) >> simp[]) >>
  ` (H j).vs_inst_idx = j /\ (H j).vs_current_bb = bb.bb_label /\
    mm_mem_ok L eom ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
      (EL j is) (H j) /\ ?u. step_inst fuel ctx (EL j is) (H j) = OK u` by metis_tac[] >>
  drule_all (Q.INST [`j` |-> `j`, `s0` |->
    `FOLDL (scan_inst phase_dfg Mem2Mem) empty_scan_state (TAKE j is)`]
    mm_local_canonical_due_birth_geometry |> PURE_REWRITE_RULE [REFL_CLAUSE, AND_CLAUSES]) >> strip_tac >>
  `static_mem_ok eom ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
    (EL j is) (H j)` by
    (qpat_x_assum `mm_mem_ok L _ _ _ (EL j is) (H j)` mp_tac >>
     gvs[mm_mem_ok_def, mm_zero_write_def, is_zero_store_def,
       is_calldatasize_copy_def, operand_lit_val_def]) >>
  `~in_revert_forward (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) (H j)` by
    (simp[contextCodegenRelTheory.in_revert_forward_def] >> strip_tac >>
     `get_instruction bb j = SOME (EL j is)` by gvs[venomInstTheory.get_instruction_def] >>
     drule_all memSafeRunTheory.revert_forward_at_opcode >> simp[]) >>
  Cases_on `(EL j is).inst_opcode = MCOPY`
  >- (qpat_x_assum `!q. h <= q /\ q <= r ==> _` kall_tac >>
      qpat_x_assum `static_mem_ok _ _ _ (EL j is) _` mp_tac >>
      simp[mmTraceProofsTheory.mm_static_mem_ok_def, unitMemInvTheory.inst_mem_ranges_def,
        EVERY_APPEND] >> strip_tac >>
      gvs[mm_local_write_footprint_def, contextCodegenRelTheory.source_memory_read_ranges_def,
        codegenRelTheory.source_memory_write_ranges_def,
        codegenRelTheory.sized_source_write_range_def, venomStateTheory.eval_operand_def] >>
      decide_tac) >>
  gvs[] >>
  rename1 `(EL j bb.bb_instructions).inst_operands = [Lit dstw; Var valuev]` >>
  drule mm_local_scan_lookup_origin >> simp[mode_load_opcode_def] >>
  disch_then (qx_choose_then `q` (qx_choose_then `w` strip_assume_tac)) >>
  `?l. l < j /\ l < LENGTH bb.bb_instructions /\ EL l bb.bb_instructions = q` by
    (qpat_x_assum `MEM q (TAKE j bb.bb_instructions)`
       (mp_tac o REWRITE_RULE [MEM_EL]) >>
     disch_then (qx_choose_then `l` strip_assume_tac) >>
     `l < j /\ l < LENGTH bb.bb_instructions` by
       (`j <= LENGTH bb.bb_instructions` by decide_tac >>
        fs[LENGTH_TAKE] >> decide_tac) >>
     qexists_tac `l` >> gvs[EL_TAKE]) >>
  `phi_prefix_length bb.bb_instructions <= l` by
    (CCONTR_TAC >> `l < phi_prefix_length bb.bb_instructions` by decide_tac >>
     qspec_then `bb.bb_instructions` (mp_tac o REWRITE_RULE [EVERY_EL])
       analysisSimProofsBaseTheory.phi_prefix_all_phi >>
     disch_then (qspec_then `l` mp_tac) >>
     simp[LENGTH_TAKE,venomExecProofsTheory.phi_prefix_length_le,EL_TAKE] >> gvs[]) >>
  ` (H l).vs_inst_idx = l /\ (H l).vs_current_bb = bb.bb_label /\
    static_mem_ok eom ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
      (EL l bb.bb_instructions) (H l)` by
    (qpat_assum `!q. phi_prefix_length bb.bb_instructions <= q /\ q <= _ ==> _`
       (qspec_then `l` mp_tac) >>
     impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> decide_tac) >>
     gvs[mm_mem_ok_def, mm_zero_write_def, is_zero_store_def, is_calldatasize_copy_def]) >>
  `~in_revert_forward (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) (H l)` by
    (simp[contextCodegenRelTheory.in_revert_forward_def] >> strip_tac >>
     `get_instruction bb l = SOME q` by gvs[venomInstTheory.get_instruction_def] >>
     drule_all memSafeRunTheory.revert_forward_at_opcode >> simp[]) >>
  qpat_x_assum `!q. phi_prefix_length bb.bb_instructions <= q /\ q <= r ==> _` kall_tac >>
  qpat_x_assum `static_mem_ok _ _ _ (EL l _) _` mp_tac >>
  qpat_x_assum `static_mem_ok _ _ _ (EL j _) _` mp_tac >>
  simp[mmTraceProofsTheory.mm_static_mem_ok_def, unitMemInvTheory.inst_mem_ranges_def,
    EVERY_APPEND] >> rpt strip_tac >>
  gvs[mm_local_write_footprint_def, contextCodegenRelTheory.source_memory_read_ranges_def,
    codegenRelTheory.source_memory_write_ranges_def,
    codegenRelTheory.fixed_source_write_range_def, venomStateTheory.eval_operand_def] >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  asm_simp_tac (srw_ss()) [venomExecSemanticsTheory.step_inst_non_invoke] >>
  with_opcode_clause simp >>
  simp[venomExecSemanticsTheory.exec_write2_def, venomStateTheory.eval_operand_def] >>
  Cases_on `lookup_var valuev (H j)` >> simp[] >> strip_tac >> gvs[] >> decide_tac
QED

Theorem mm_local_retained_mem_ok_if_forward[local]:
  mm_local_cut is gs H n excluded pc t /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  mm_mem_ok L eom ctx fn i (H n) /\
  (in_revert_forward fn (H n) ==> in_revert_forward fn' t) /\
  (mm_zero_write fn i ==> mm_zero_write fn' i) ==>
  mm_mem_ok L eom ctx fn' i t
Proof
  strip_tac >>
  `inst_mem_ranges i (H n) = inst_mem_ranges i t` by
    (irule o1ContractCfgNormTheory.supply_inst_mem_ranges_cong >>
     gvs[mm_local_cut_def, mm_local_nonmemory_frame_def] >>
     rpt strip_tac >> Cases_on `op` >>
     gvs[venomStateTheory.eval_operand_def]) >>
  `t.vs_current_bb = (H n).vs_current_bb` by
    gvs[mm_local_cut_def, mm_local_nonmemory_frame_def, stateFrameTheory.state_frame_def,
      venomStateTheory.venom_state_component_equality] >>
  gvs[mm_mem_ok_def, mm_static_mem_ok_def] >> metis_tac[]
QED

Theorem mm_local_exec_prefix_deterministic[local]:
  !xs s t u. mm_local_exec_prefix fuel ctx xs s t /\
    mm_local_exec_prefix fuel ctx xs s u ==> t = u
Proof
  Induct_on `xs` >> simp[mm_local_exec_prefix_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem mm_local_mem2mem_emission_safe[local]:
  apply_groups_inst_supply Mem2Mem ns rs es i = (chunk,es') /\
  (chunk = [i] ==> mm_mem_ok L eom ctx fn i t) /\
  (!g. ALOOKUP rs i.inst_id = SOME g ==>
    g.cg_dst < dimword (:256) /\ g.cg_src < dimword (:256) /\
    g.cg_length < dimword (:256) /\
    (g.cg_length = 0 \/
      (g.cg_dst + g.cg_length <= eom /\ g.cg_src + g.cg_length <= eom))) /\
  mm_local_exec_prefix fuel ctx chunk t t' ==>
  mm_local_safe_exec_prefix (mm_mem_ok L eom ctx fn) fuel ctx chunk t t'
Proof
  strip_tac >> Cases_on `chunk = [i]`
  >- gvs[mm_local_exec_prefix_def, mm_local_safe_exec_prefix_def] >>
  irule mm_local_safe_exec_prefix_universal >> simp[mm_mem_ok_def] >>
  qpat_x_assum `apply_groups_inst_supply _ _ _ _ _ = _` mp_tac >>
  simp[apply_groups_inst_supply_def] >>
  Cases_on `MEM i.inst_id ns`
  >- (simp[] >> strip_tac >> gvs[mk_nop_from_def] >>
      simp[mm_mem_ok_def, mmTraceProofsTheory.mm_static_mem_ok_def, unitMemInvTheory.inst_mem_ranges_def,
        contextCodegenRelTheory.source_memory_read_ranges_def,
        codegenRelTheory.source_memory_write_ranges_def]) >>
  Cases_on `ALOOKUP rs i.inst_id` >> simp[] >>
  rename1 `ALOOKUP rs i.inst_id = SOME g` >>
  qpat_x_assum `!g'. SOME g = SOME g' ==> _`
    (qspec_then `g` mp_tac) >> asm_rewrite_tac[] >>
  disch_then assume_tac >>
  `g.cg_dst < dimword (:256) /\ g.cg_src < dimword (:256) /\
    g.cg_length < dimword (:256)` by metis_tac[] >>
  Cases_on `g.cg_length = 32` >> simp[]
  >- (Cases_on `i.inst_opcode = MSTORE` >> simp[] >>
      Cases_on `fresh_inst_id es` >> rename1 `fresh_inst_id es = (lid,es1)` >>
      Cases_on `fresh_ir_var es1` >> rename1 `fresh_ir_var es1 = (v,es2)` >>
      simp[] >> strip_tac >> gvs[] >> qx_gen_tac `st` >>
      simp[mk_load_inst_def, mk_mstore_from_load_def, mode_load_opcode_def,
        mm_mem_ok_def, mmTraceProofsTheory.mm_static_mem_ok_def, unitMemInvTheory.inst_mem_ranges_def,
        contextCodegenRelTheory.source_memory_read_ranges_def,
        codegenRelTheory.source_memory_write_ranges_def,
        codegenRelTheory.fixed_source_write_range_def,
        venomStateTheory.eval_operand_def, wordsTheory.w2n_n2w, arithmeticTheory.ADD_COMM] >>
      Cases_on `lookup_var v st` >> gvs[]) >>
  strip_tac >> gvs[] >>
  simp[mk_bulk_copy_inst_def, mode_copy_opcode_def,
    mm_mem_ok_def, mmTraceProofsTheory.mm_static_mem_ok_def, unitMemInvTheory.inst_mem_ranges_def,
    contextCodegenRelTheory.source_memory_read_ranges_def,
    codegenRelTheory.source_memory_write_ranges_def,
    codegenRelTheory.sized_source_write_range_def,
    venomStateTheory.eval_operand_def, wordsTheory.w2n_n2w, arithmeticTheory.ADD_COMM]
QED


Theorem mm_local_mem2mem_safe_prefix_execution[local]:
  !n fn0 supply index k bb sk is gs ns rs chunk excluded h H fuel ctx eom L t0.
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  MEM (SOME Mem2Mem) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  rs = rep_map_of_groups is gs /\
  (!i. MEM i is ==> ?es es'. ir_supply_extends sk es /\
    apply_groups_inst_supply Mem2Mem ns rs es i = (chunk i,es')) /\
  (!id. MEM id ns ==> ALOOKUP rs id = NONE /\
    ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
  (!i. MEM i is /\ i.inst_outputs = [] /\ ALOOKUP rs i.inst_id = NONE /\
    (?g. MEM g gs /\ MEM i.inst_id g.cg_inst_ids) ==> MEM i.inst_id ns) /\
  (!i v. MEM i is /\ MEM i.inst_id ns /\ MEM v i.inst_outputs ==> v IN excluded) /\
  (!i v. MEM i is /\ chunk i = [i] /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  (!v. ~MEM v sk.irs_used_vars ==> v IN excluded) /\
  h = phi_prefix_length is /\ h <= n /\ n <= LENGTH is /\
  (!q. h <= q /\ q < n ==>
    (H q).vs_inst_idx = q /\ (H q).vs_current_bb = bb.bb_label /\
    ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
      H (SUC q) = u with vs_inst_idx := SUC q) /\
  (!q. h <= q /\ q < n ==>
    mm_mem_ok L eom ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
      (EL q is) (H q)) /\
  (!j u v. u.vs_current_bb = bb.bb_label /\ u.vs_inst_idx = j /\
    v.vs_current_bb = bb.bb_label /\ v.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE j is))) /\
    in_revert_forward (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) u ==>
    in_revert_forward fn' v) /\
  (!i. mm_zero_write (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) i ==>
    mm_zero_write fn' i) /\
  FLAT (MAP chunk (TAKE h is)) = TAKE h is /\
  state_equiv excluded (H h with vs_inst_idx := h) t0 ==>
  ?t. mm_local_safe_exec_prefix (mm_mem_ok L eom ctx fn') fuel ctx (FLAT (MAP chunk (TAKE (n-h) (DROP h is)))) t0 t /\
    mm_local_cut is gs H n excluded (h + LENGTH (FLAT (MAP chunk
      (TAKE (n-h) (DROP h is))))) t
Proof
  completeInduct_on `n` >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `n = h`
  >- (qpat_x_assum `n = h` SUBST_ALL_TAC >>
      qexists_tac `t0` >> simp[mm_local_safe_exec_prefix_def] >>
      drule_all mm_local_cut_init >> simp[]) >>
  Cases_on `n` >- fs[] >> rename1 `SUC r <= LENGTH is` >>
  `h <= r /\ r < LENGTH is /\ r <= LENGTH is` by decide_tac >>
  `!q. h <= q /\ q < r ==>
    (H q).vs_inst_idx = q /\ (H q).vs_current_bb = bb.bb_label /\
    ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
      H (SUC q) = u with vs_inst_idx := SUC q` by
    (qx_gen_tac `q` >> strip_tac >>
     qpat_assum `!q. h <= q /\ q < SUC r ==> (H q).vs_inst_idx = q /\ _`
      (qspec_then `q` mp_tac) >> simp[]) >>
  `!q. h <= q /\ q < r ==>
    mm_mem_ok L eom ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
      (EL q is) (H q)` by
    (qx_gen_tac `q` >> strip_tac >>
     qpat_assum `!q. h <= q /\ q < SUC r ==> mm_mem_ok _ _ _ _ _ _`
      (qspec_then `q` mp_tac) >> simp[]) >>
  qpat_x_assum `!m. m < SUC r ==> _` (qspec_then `r` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then drule_all >> strip_tac >>
  qabbrev_tac `front = FLAT (MAP chunk (TAKE (r-h) (DROP h is)))` >>
  qabbrev_tac `frag = chunk (EL r is)` >>
  `TAKE (SUC r-h) (DROP h is) = TAKE (r-h) (DROP h is) ++ [EL r is]` by
    (`SUC r-h = SUC (r-h) /\ r-h < LENGTH (DROP h is) /\ r-h+h = r` by
       (pure_rewrite_tac[LENGTH_DROP] >> decide_tac) >>
     qpat_x_assum `h = phi_prefix_length is` kall_tac >>
     qpat_x_assum `is = bb.bb_instructions` kall_tac >>
     simp[rich_listTheory.TAKE_SUC_BY_TAKE, rich_listTheory.SNOC_APPEND,
       rich_listTheory.EL_DROP]) >>
  `?u. mm_local_exec_prefix fuel ctx (front ++ frag) t0 u /\
    mm_local_cut is gs H (SUC r) excluded (h + LENGTH (front ++ frag)) u` by
    (mp_tac (Q.SPECL [`SUC r`,`fn0`,`supply`,`index`,`k`,`bb`,`sk`,`is`,`gs`,
      `ns`,`rs`,`chunk`,`excluded`,`h`,`H`,`fuel`,`ctx`,`eom`,`L`,`t0`]
       mm_local_mem2mem_prefix_execution) >>
     impl_tac >- asm_rewrite_tac[] >>
     simp[MAP_APPEND, FLAT_APPEND, Abbr `front`, Abbr `frag`]) >>
  `mm_local_exec_prefix fuel ctx front t0 t` by metis_tac[mm_local_safe_exec_prefix_erase] >>
  `mm_local_exec_prefix fuel ctx frag t u` by
    (qpat_x_assum `mm_local_exec_prefix fuel ctx (front ++ frag) t0 u`
       (strip_assume_tac o REWRITE_RULE[mm_local_exec_prefix_append]) >>
     metis_tac[mm_local_exec_prefix_deterministic]) >>
  `t.vs_inst_idx = h + LENGTH front` by
    (qpat_assum `mm_local_exec_prefix fuel ctx front t0 t`
       (mp_tac o MATCH_MP (SPEC_ALL mm_local_exec_prefix_cursor)) >>
     fs[state_equiv_def]) >>
  `h <= LENGTH is /\ h + (r-h) = r` by decide_tac >>
  `LENGTH (FLAT (MAP chunk (TAKE r is))) = h + LENGTH front` by
    (`TAKE r is = TAKE h is ++ TAKE (r-h) (DROP h is)` by
       metis_tac[TAKE_SUM] >>
     qpat_assum `TAKE r is = _` (fn th => pure_rewrite_tac[th]) >>
     simp[NoAsms, MAP_APPEND, FLAT_APPEND, LENGTH_APPEND] >>
     qpat_assum `FLAT (MAP chunk (TAKE h is)) = _` (fn th => pure_rewrite_tac[th]) >>
     `LENGTH (TAKE h is) = h` by simp[LENGTH_TAKE] >>
     simp[NoAsms, Abbr `front`, ASSUME ``LENGTH (TAKE h (is:instruction list)) = h``]) >>
  `!q. h <= q /\ q <= r ==>
    (H q).vs_inst_idx = q /\ (H q).vs_current_bb = bb.bb_label /\
    mm_mem_ok L eom ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
      (EL q is) (H q) /\ ?v. step_inst fuel ctx (EL q is) (H q) = OK v` by
    (qx_gen_tac `q` >> strip_tac >>
     `h <= q /\ q < SUC r` by decide_tac >>
     qpat_assum `!q. h <= q /\ q < SUC r ==> (H q).vs_inst_idx = q /\ _`
       (qspec_then `q` mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >> strip_tac >>
     qpat_assum `!q. h <= q /\ q < SUC r ==> mm_mem_ok _ _ _ _ _ _`
       (qspec_then `q` mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[] >>
     metis_tac[]) >>
  `(H r).vs_current_bb = bb.bb_label /\ (H r).vs_inst_idx = r /\
    mm_mem_ok L eom ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
      (EL r is) (H r)` by
    (qpat_assum `!q. h <= q /\ q <= r ==> _` (qspec_then `r` mp_tac) >> simp[]) >>
  `t.vs_current_bb = bb.bb_label` by
    (qpat_assum `mm_local_cut _ _ _ _ _ _ t` mp_tac >>
     simp[NoAsms, mm_local_cut_def, mm_local_nonmemory_frame_def, stateFrameTheory.state_frame_def,
       venomStateTheory.venom_state_component_equality] >> strip_tac >> fs[]) >>
  `MEM (EL r is) is` by simp[EL_MEM] >>
  qpat_assum `!i. MEM i is ==> ?es es'. _` (qspec_then `EL r is` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `frag = [EL r is] ==> mm_mem_ok L eom ctx fn' (EL r is) t` by
    (strip_tac >>
     mp_tac (Q.INST [`fn` |-> `fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks`,
       `n` |-> `r`, `i` |-> `EL r (is:instruction list)`, `pc` |-> `h + LENGTH (front:instruction list)`]
       mm_local_retained_mem_ok_if_forward) >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
     simp[]) >>
  `!g. ALOOKUP rs (EL r is).inst_id = SOME g ==>
    g.cg_dst < dimword (:256) /\ g.cg_src < dimword (:256) /\
    g.cg_length < dimword (:256) /\
    (g.cg_length = 0 \/
      (g.cg_dst + g.cg_length <= eom /\ g.cg_src + g.cg_length <= eom))` by
    (qx_gen_tac `g` >> strip_tac >>
     `MEM g gs /\ rep_of_group is g = SOME ((EL r is).inst_id,g)` by
        metis_tac[mm_local_copy_rep_lookup] >>
     `g.cg_dst < dimword (:256) /\ g.cg_src < dimword (:256) /\
       g.cg_length < dimword (:256)` by
       metis_tac[mm_local_representative_finite_bounds] >>
     drule_all mm_local_representative_static_bounds >> simp[]) >>
  `mm_local_safe_exec_prefix (mm_mem_ok L eom ctx fn') fuel ctx frag t u` by
    (mp_tac (Q.INST [`i` |-> `EL r (is:instruction list)`, `chunk` |-> `frag`,
      `t'` |-> `u:venom_state`, `fn` |-> `fn':ir_function`] mm_local_mem2mem_emission_safe) >>
     impl_tac >- (gvs[Abbr `frag`] >> metis_tac[]) >> simp[]) >>
  qexists_tac `u` >>
  qpat_x_assum `TAKE (SUC r-h) _ = _` (fn th => pure_rewrite_tac[th]) >>
  simp[NoAsms, MAP_APPEND, FLAT_APPEND] >>
  qpat_assum `Abbrev (front = _)`
    (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
  qpat_assum `Abbrev (frag = _)`
    (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
  pure_rewrite_tac[mm_local_safe_exec_prefix_append] >>
  conj_tac >- (qexists_tac `t` >> asm_rewrite_tac[]) >> qpat_assum `mm_local_cut is gs H (SUC r) _ _ u` mp_tac >> simp[NoAsms, LENGTH_APPEND]
QED

Theorem mm_local_related_suffix_stops[local]:
  (is_terminator i.inst_opcode \/ ~(?u. step_inst fuel ctx i s = OK u)) /\
  ~(?err. dft_exec_suffix fuel ctx [i] s = Error err) /\
  lift_result rok rhalt rabort (dft_exec_suffix fuel ctx [i] s)
    (dft_exec_suffix fuel ctx [i] t) ==>
  is_terminator i.inst_opcode \/ ~(?u. step_inst fuel ctx i t = OK u)
Proof
  Cases_on `is_terminator i.inst_opcode` >> simp[dft_exec_suffix_def] >>
  Cases_on `step_inst fuel ctx i s` >> Cases_on `step_inst fuel ctx i t` >>
  simp[lift_result_def]
QED

Theorem mm_local_mem2mem_post_phi_trace:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  MEM (SOME Mem2Mem) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]) /\
  is = bb.bb_instructions /\
  transform_block_mode_supply phase_dfg Mem2Mem sk bb = (bb',sk') /\
  deleted = {v | (?q. MEM q is /\ MEM v q.inst_outputs) /\
                 ~(?q. MEM q bb'.bb_instructions /\ MEM v q.inst_outputs)} /\
  excluded = {v | ~MEM v sk.irs_used_vars \/ v IN deleted} /\
  s.vs_inst_idx = phi_prefix_length is /\ s.vs_current_bb = bb.bb_label /\
  state_equiv excluded s t0 /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  EVERY (\((p,d',id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
    (trace_block [] d fuel ctx fn bb s) /\
  ~(?err. exec_block fuel ctx bb s = Error err) ==>
  EVERY (\((p,d',id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
    (trace_block [] d fuel ctx fn' bb' t0)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `h = phi_prefix_length is` >>
  qabbrev_tac `gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed` >>
  qabbrev_tac `rs = rep_map_of_groups is gs` >>
  `gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
   rs = rep_map_of_groups is gs` by simp[Abbr `gs`, Abbr `rs`] >>
  drule_all mm_local_copy_execution_chunks >>
  disch_then (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
  `h = phi_prefix_length is` by simp[Abbr `h`] >>
  `FLAT (MAP chunk (TAKE h is)) = TAKE h is` by
    (qpat_x_assum `is = _` SUBST_ALL_TAC >>
     drule_all mm_local_copy_chunk_phi_prefix >> simp[Abbr `h`]) >>
  `!j u v. u.vs_current_bb = bb.bb_label /\ u.vs_inst_idx = j /\
    v.vs_current_bb = bb.bb_label /\ v.vs_inst_idx = LENGTH (FLAT (MAP chunk (TAKE j is))) /\
    in_revert_forward (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) u ==>
    in_revert_forward fn' v` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_x_assum `is = _` SUBST_ALL_TAC >>
     qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
     mp_tac (Q.INST [`mode` |-> `Mem2Mem`,`n` |-> `j`,`pre` |-> `FLAT (MAP (chunk:instruction -> instruction list)
       (TAKE j bb.bb_instructions))`,`s` |-> `u:venom_state`,`t` |-> `v:venom_state`]
       mm_local_prefix_in_revert_forward) >>
     asm_rewrite_tac[]) >>
  `!i. mm_zero_write (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks) i ==>
     mm_zero_write fn' i` by
    (qx_gen_tac `i` >> strip_tac >>
     qpat_x_assum `is = _` SUBST_ALL_TAC >>
     qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
     drule_all mm_local_copy_zero_write >> simp[]) >>
  `s.vs_inst_idx = h` by simp[Abbr `h`] >>
  Q.SUBGOAL_THEN `~(?err. exec_block fuel ctx bb s = Error err) \/
   (wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     (?entry es. fn_entry_state fn entry /\ le_occ_prefix ctx fn entry es (EL h is) s))`
    ASSUME_TAC >- metis_tac[] >>
  drule_all mm_local_mem2mem_stopping_cut >>
  disch_then (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
  `!q. h <= q /\ q < n ==>
    (H q).vs_inst_idx = q /\ (H q).vs_current_bb = bb.bb_label /\
    ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
      H (SUC q) = u with vs_inst_idx := SUC q` by
    (qx_gen_tac `q` >> strip_tac >>
     `q <= n` by decide_tac >> metis_tac[]) >>
  `!q. h <= q /\ q < n ==>
    mm_mem_ok L eom ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
      (EL q is) (H q)` by
    (qx_gen_tac `q` >> strip_tac >>
     `q <= n` by decide_tac >> metis_tac[]) >>
  `s with vs_inst_idx := h = s` by
    (qpat_assum `s.vs_inst_idx = h` (fn th => pure_rewrite_tac[GSYM th]) >>
     simp[NoAsms, venomStateTheory.venom_state_component_equality]) >>
  `state_equiv excluded (H h with vs_inst_idx := h) t0` by
    (qpat_assum `H h = s` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `s with vs_inst_idx := h = s` (fn th => pure_rewrite_tac[th]) >>
     first_assum ACCEPT_TAC) >>
  `n <= LENGTH is` by decide_tac >>
  mp_tac (Q.SPECL [`n`,`fn0`,`supply`,`index`,`k`,`bb`,`sk`,`is`,`gs`,`ns`,`rs`,
    `chunk`,`excluded`,`h`,`H`,`fuel`,`ctx`,`eom`,`L`,`t0`]
    mm_local_mem2mem_safe_prefix_execution) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `u` (assume_tac o CONJUNCT1)) >>
  `mm_local_safe_exec_prefix (mm_mem_ok L eom ctx fn') fuel ctx out t0 t` by
    (`mm_local_exec_prefix fuel ctx out t0 u` by metis_tac[mm_local_safe_exec_prefix_erase] >>
     `u = t` by metis_tac[mm_local_exec_prefix_deterministic] >> metis_tac[]) >>
  `~(?err. dft_exec_suffix fuel ctx [EL n is] (H n) = Error err)` by metis_tac[] >>
  Q.SUBGOAL_THEN `~(?err. dft_exec_suffix fuel ctx [EL n is] (H n) = Error err) \/
    chunk (EL n is) = [EL n is]` ASSUME_TAC >- metis_tac[] >>
  drule_all mm_local_mem2mem_stopping_result >>
  disch_then (qspec_then `fn.fn_name` (map_every assume_tac o CONJUNCTS)) >>
  `is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) t = OK u)` by
    (mp_tac (Q.INST [`s` |-> `H (n:num):venom_state`,
       `i` |-> `EL n (is:instruction list)`,
       `rok` |-> `\u v. state_equiv excluded (u with vs_inst_idx := 0) (v with vs_inst_idx := 0)`,
       `rhalt` |-> `execution_equiv excluded`, `rabort` |-> `\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests`]
       mm_local_related_suffix_stops) >> asm_rewrite_tac[]) >>
  `(H n).vs_current_bb = bb.bb_label /\ (H n).vs_inst_idx = n /\
    mm_mem_ok L eom ctx fn (EL n is) (H n)` by
    (qpat_assum `!q. h <= q /\ q <= n ==> _` (qspec_then `n` mp_tac) >> simp[]) >>
  `t.vs_current_bb = bb.bb_label` by
    (qpat_assum `mm_local_cut _ _ _ _ _ _ t` mp_tac >>
     simp[NoAsms, mm_local_cut_def, mm_local_nonmemory_frame_def, stateFrameTheory.state_frame_def,
       venomStateTheory.venom_state_component_equality] >> strip_tac >> metis_tac[]) >>
  `LENGTH (FLAT (MAP chunk (TAKE n is))) = h + LENGTH out` by
    (`h + (n-h) = n /\ h <= LENGTH is` by decide_tac >>
     `TAKE n is = TAKE h is ++ TAKE (n-h) (DROP h is)` by metis_tac[TAKE_SUM] >>
     qpat_assum `TAKE n is = _` (fn th => pure_rewrite_tac[th]) >>
     simp[NoAsms, MAP_APPEND, FLAT_APPEND, LENGTH_APPEND] >>
     qpat_assum `FLAT (MAP chunk (TAKE h is)) = _` (fn th => pure_rewrite_tac[th]) >>
     `LENGTH (TAKE h is) = h` by simp[NoAsms, LENGTH_TAKE, ASSUME ``h <= LENGTH (is:instruction list)``] >>
     metis_tac[]) >>
  `mm_mem_ok L eom ctx fn' (EL n is) t` by
    (mp_tac (Q.INST [`i` |-> `EL n (is:instruction list)`,
       `pc` |-> `h + LENGTH (out:instruction list)`] mm_local_retained_mem_ok_if_forward) >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[EL_MEM]) >>
     simp[]) >>
  `DROP h bb'.bb_instructions = out ++ EL n is :: FLAT (MAP chunk (DROP (SUC n) is))` by
    (drule_all mm_local_copy_chunk_suffix >> simp[]) >>
  `t0.vs_inst_idx = h` by
    (qpat_assum `state_equiv excluded s t0` mp_tac >>
     simp[NoAsms, state_equiv_def] >> metis_tac[]) >>
  irule mm_local_chunk_stopping_trace >>
  qexistsl [`EL n is`,`out`,`t`,`FLAT (MAP chunk (DROP (SUC n) is))`] >>
  qpat_assum `t0.vs_inst_idx = h` (fn th => pure_rewrite_tac[th]) >>
  asm_rewrite_tac[]
QED
