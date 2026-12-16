Theory mmLocalPrefix
Ancestors
  mmTransformSupply mmTransform dfgDefs venomFnInstsProofs list rich_list

Definition mm_local_phase_def:
  mm_local_phase dfg phase (bb,s) =
    case phase of
      NONE => transform_block_memzero_supply dfg s bb
    | SOME mode => transform_block_mode_supply dfg mode s bb
End

Definition mm_local_phase_step_def:
  mm_local_phase_step (bb,dfg,s) NONE =
    (let (cc,t) = transform_block_memzero_supply dfg s bb in
      (cc,mm_replace_dfg_insts dfg bb.bb_instructions cc.bb_instructions,t)) /\
  mm_local_phase_step state (SOME mode) =
    mm_transform_mode (\m reps. apply_groups_inst_supply m [] reps) mode state
End

Definition mm_local_prefix_state_def:
  mm_local_prefix_state fn0 supply index k =
    FOLDL mm_local_phase_step
      (EL index fn0.fn_blocks,dfg_build_function fn0,supply)
      (TAKE k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
End

Definition mm_local_prefix_def:
  mm_local_prefix fn0 supply index k =
    case mm_local_prefix_state fn0 supply index k of
      (bb,_,s) => (bb,s)
End

Definition mm_local_prefix_dfg_def:
  mm_local_prefix_dfg fn0 supply index k =
    FST (SND (mm_local_prefix_state fn0 supply index k))
End

Theorem mm_local_supply_prefix:
  transform_block_supply (dfg_build_function fn0) supply (EL index fn0.fn_blocks) =
  mm_local_prefix fn0 supply index 4
Proof
  simp[transform_block_supply_def, mm_transform_block_def,
       mm_local_prefix_def, mm_local_prefix_state_def, mm_local_phase_step_def] >>
  Cases_on `transform_block_memzero_supply (dfg_build_function fn0)
    supply (EL index fn0.fn_blocks)` >> simp[] >>
  pairarg_tac >> simp[]
QED

Theorem mm_local_prefix_zero:
  mm_local_prefix fn0 supply index 0 = (EL index fn0.fn_blocks,supply)
Proof
  simp[mm_local_prefix_def, mm_local_prefix_state_def]
QED

Theorem mm_local_prefix_suc:
  k < 4 ==>
  mm_local_prefix fn0 supply index (SUC k) =
  mm_local_phase (mm_local_prefix_dfg fn0 supply index k)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (mm_local_prefix fn0 supply index k)
Proof
  strip_tac >>
  simp[mm_local_prefix_def, mm_local_prefix_dfg_def] >>
  qpat_abbrev_tac `prev = mm_local_prefix_state fn0 supply index k` >>
  `mm_local_prefix_state fn0 supply index (SUC k) =
     mm_local_phase_step prev
       (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])`
    by simp[Abbr `prev`, mm_local_prefix_state_def, TAKE_SUC_BY_TAKE, FOLDL_SNOC] >>
  PairCases_on `prev` >>
  Cases_on `EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]` >>
  simp[mm_local_phase_step_def, mm_local_phase_def, transform_block_mode_supply_def] >>
  pairarg_tac >> simp[]
QED

Theorem mm_local_prefix_inst_members:
  index < LENGTH fn0.fn_blocks ==>
  EVERY (\i. MEM i (fn_insts
    (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks))) bb.bb_instructions
Proof
  strip_tac >> simp[EVERY_MEM] >> rpt strip_tac >>
  irule venomFnInstsProofsTheory.MEM_fn_insts >>
  qexists_tac `bb` >> simp[MEM_LUPDATE]
QED
