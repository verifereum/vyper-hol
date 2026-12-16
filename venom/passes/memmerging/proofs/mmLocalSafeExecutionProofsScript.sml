(* Local memmerging phase: copy-phase trace safety. *)
Theory mmLocalSafeExecutionProofs
Ancestors
  mmDfgProofs
  venomFnInstsProofs venomInst memoryReadRel
  mmSupplyWfProofs mmSupplySsaProofs mmTransformSupply mmCopyEquiv dftGasFromListTraceDefs unitMemInv o1PassLift
  venomFnScheduleRunner allocaRemapSSA o1MakeSsaCfg makeSsaCurrentWfSsa
  cfgWf venomWf stateEquiv rich_list mmTransform mmScan mmCopy list sorting
  simplifyCfgPhiSemantics simplifyCfgFixupStatic basePtrProofs mmTraceProofs frameViewMemory dftCommutation
  regularMemorySim rangeAnalysisProofs dftIndexedExec removeUnusedProofs analysisSimProofsBase
  mmLocalPhaseWfProofs mmLocalStructureProofs mmLocalPrefix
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

Theorem mm_local_nonassign_step_back[local]:
  i.inst_opcode <> ASSIGN /\ step_back_assign i p = SOME p' ==> p' = p
Proof
  Cases_on `p` >> simp[contextCodegenRelTheory.step_back_assign_def] >>
  rpt IF_CASES_TAC >> simp[]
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
     simp[] >> metis_tac[mm_local_nonassign_step_back]) >>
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
