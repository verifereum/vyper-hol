Theory o2WalkMmLocalFrame
Ancestors
  mmTransformSupply mmTransform mmScan mmLocalPrefix mmLocalStructureProofs
  mmSupplySsaProofs mmSupplyWfProofs mmWfProofs
  venomFnInstsProofs venomWf venomInst irSupply list pair alist

Overload mm_retained[local] =
  ``\i. ~MEM i.inst_opcode
    [NOP; MSTORE; MLOAD; CALLDATALOAD; DLOAD; MCOPY; CALLDATACOPY; DLOADBYTES; CALLDATASIZE]``

Theorem mm_group_keeps_avoided[local]:
  MEM i xs /\ ~MEM i.inst_id cg.cg_inst_ids ==>
  MEM i (FST (mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode (xs,g,s) cg))
Proof
  simp[mm_apply_copy_group_def] >> strip_tac >>
  Cases_on `FIND (\j. MEM j.inst_id cg.cg_inst_ids) (REVERSE xs)` >> simp[] >>
  rename1 `FIND _ _ = SOME rep` >>
  pairarg_tac >> simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  qexists `i` >> simp[] >>
  `MEM rep.inst_id cg.cg_inst_ids` by (drule venomInstTheory.FIND_P >> simp[]) >>
  `rep.inst_id <> i.inst_id` by metis_tac[] >>
  simp[] >>
  IF_CASES_TAC >> simp[] >> metis_tac[mm_copy_group_nop_member]
QED

Theorem mm_groups_keep_avoided[local]:
  !groups a.
    MEM i (FST a) /\ (!cg. MEM cg groups ==> ~MEM i.inst_id cg.cg_inst_ids) ==>
    MEM i (FST (FOLDL (mm_apply_copy_group
      (\m reps. apply_groups_inst_supply m [] reps) mode) a groups))
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> conj_tac
  >- metis_tac[] >>
  PairCases_on `a` >> irule mm_group_keeps_avoided >> fs[] >> metis_tac[]
QED

Theorem mm_mode_keeps_avoided[local]:
  MEM i b.bb_instructions /\ (!cg. MEM cg (scan_block g mode b).ss_flushed ==>
                                      ~MEM i.inst_id cg.cg_inst_ids) /\
  transform_block_mode_supply g mode s b = (out,t) ==>
  MEM i out.bb_instructions
Proof
  strip_tac >>
  `MEM i (FST (FOLDL (mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode) (b.bb_instructions,g,s)
    (scan_block g mode b).ss_flushed))` by (irule mm_groups_keep_avoided >> simp[]) >>
  qpat_x_assum `transform_block_mode_supply _ _ _ _ = _` mp_tac >>
  simp[transform_block_mode_supply_def, mm_transform_mode_def] >>
  Cases_on `FOLDL (mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode) (b.bb_instructions,g,s)
    (scan_block g mode b).ss_flushed` >>
  Cases_on `r` >> fs[] >> strip_tac >> gvs[]
QED

Theorem mm_zero_keeps_avoided[local]:
  MEM i b.bb_instructions /\ (!cg. MEM cg (scan_block_memzero g b).mz_flushed ==>
                                   ~MEM i.inst_id cg.cg_inst_ids) /\
  transform_block_memzero_supply g s b = (out,t) ==>
  MEM i out.bb_instructions
Proof
  strip_tac >>
  qpat_x_assum `transform_block_memzero_supply _ _ _ = _` mp_tac >>
  simp[transform_block_memzero_supply_def] >>
  pairarg_tac >> simp[] >>
  Cases_on `mm_flat_map_supply (apply_memzero_inst_supply nop_set rep_map) s b.bb_instructions` >>
  simp[] >> strip_tac >> gvs[] >>
  drule_all_then strip_assume_tac mm_memzero_group_edits_avoids >>
  drule (REWRITE_RULE [AND_IMP_INTRO] mm_local_flat_map_supply_member) >>
  disch_then (qspec_then `i` mp_tac) >> simp[apply_memzero_inst_supply_def]
QED

Theorem mm_local_prefix_keeps_retained[local]:
  !k b t.
    k <= 4 /\ index < LENGTH fn.fn_blocks /\
    fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
    ir_supply_covers_fn s fn /\ MEM i (EL index fn.fn_blocks).bb_instructions /\
    mm_retained i /\ mm_local_prefix fn s index k = (b,t) ==>
    MEM i b.bb_instructions
Proof
  Induct >- simp[mm_local_prefix_zero] >>
  rpt gen_tac >> strip_tac >>
  `k < 4 /\ k <= 4` by decide_tac >>
  Cases_on `mm_local_prefix fn s index k` >>
  rename1 `mm_local_prefix fn s index k = (mid,u)` >>
  `MEM i mid.bb_instructions` by (first_x_assum irule >> simp[]) >>
  qabbrev_tac `g = mm_local_prefix_dfg fn s index k` >>
  `mm_local_phase g (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (mid,u) = (b,t)` by metis_tac[mm_local_prefix_suc] >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) mid.bb_instructions)` by
    (`wf_function (fn with fn_blocks := LUPDATE mid index fn.fn_blocks)` by
       metis_tac[mm_local_prefix_function_wf] >>
     irule fn_inst_ids_block_distinct >>
     qexists `fn with fn_blocks := LUPDATE mid index fn.fn_blocks` >>
     fs[wf_function_def, MEM_LUPDATE]) >>
  Cases_on `EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]` >>
  fs[mm_local_phase_def]
  >- (match_mp_tac (Q.INST [`b` |-> `mid`, `g` |-> `g`, `s` |-> `u`, `t` |-> `t`]
       mm_zero_keeps_avoided) >> simp[] >>
      rpt strip_tac >> drule_all_then strip_assume_tac mm_local_memzero_group_roles >>
      `i' = i` by metis_tac[all_distinct_map_inv] >>
      fs[is_zero_store_def, is_calldatasize_copy_def, AllCaseEqs()]) >>
  `mm_dfg_matches g (fn_insts (fn with fn_blocks := LUPDATE mid index fn.fn_blocks))` by
    (simp[Abbr `g`] >> metis_tac[mm_local_prefix_dfg_matches]) >>
  match_mp_tac (Q.INST [`b` |-> `mid`, `g` |-> `g`, `s` |-> `u`, `t` |-> `t`,
    `mode` |-> `x`] mm_mode_keeps_avoided) >> simp[] >>
  qx_gen_tac `cg` >> disch_tac >>
  `i.inst_opcode <> mode_copy_opcode x /\ i.inst_opcode <> mode_load_opcode x` by
    (Cases_on `x` >> fs[mode_copy_opcode_def, mode_load_opcode_def]) >>
  metis_tac[mm_local_prefix_nonselected_group_absent]
QED

Theorem mm_walk_local_keeps_retained:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
  ir_supply_covers_fn s fn /\ index < LENGTH fn.fn_blocks /\
  transform_block_supply (dfg_build_function fn) s (EL index fn.fn_blocks) = (out,t) /\
  MEM i (EL index fn.fn_blocks).bb_instructions /\ mm_retained i ==>
  MEM i out.bb_instructions
Proof
  strip_tac >>
  match_mp_tac (BETA_RULE (Q.SPECL [`4`, `out`, `t`] mm_local_prefix_keeps_retained)) >>
  simp[GSYM mm_local_supply_prefix]
QED
