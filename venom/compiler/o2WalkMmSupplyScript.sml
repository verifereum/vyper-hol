Theory o2WalkMmSupply
Ancestors
  mmSupplyWalkWfProofs mmSupplyWfProofs mmTransformSupply mmTransform mmScan
  venomFnScheduleRunner irSupply irSupplyFreshProps makeSsaCurrentProps
  list pair

Overload mm_mint_closed[local] =
  ``\P. (!s id t. P s /\ fresh_inst_id s = (id,t) ==> P t) /\
       (!s v t. P s /\ fresh_ir_var s = (v,t) ==> P t)``

Theorem mm_copy_inst_supply_closed[local]:
  mm_mint_closed P /\ P s ==>
  P (SND (apply_groups_inst_supply mode ns rm s i))
Proof
  simp[apply_groups_inst_supply_def] >> strip_tac >>
  rpt (CASE_TAC >> gvs[]) >> metis_tac[]
QED

Theorem mm_zero_inst_supply_closed[local]:
  mm_mint_closed P /\ P s ==>
  P (SND (apply_memzero_inst_supply ns rm s i))
Proof
  simp[apply_memzero_inst_supply_def] >> strip_tac >>
  rpt (CASE_TAC >> gvs[]) >> metis_tac[]
QED

Theorem mm_flat_map_supply_closed[local]:
  (!s i. P s ==> P (SND ((f:ir_supply -> instruction -> instruction list # ir_supply) s i))) ==>
  !xs s. P s ==> P (SND (mm_flat_map_supply f s xs))
Proof
  strip_tac >> Induct >> simp[mm_flat_map_supply_def] >> rpt strip_tac >>
  Cases_on `f s h` >> simp[] >>
  Cases_on `mm_flat_map_supply f r xs` >> simp[] >> metis_tac[SND]
QED

Theorem mm_group_supply_closed[local]:
  mm_mint_closed P /\ P (SND (SND a)) ==>
  P (SND (SND (mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode a cg)))
Proof
  PairCases_on `a` >>
  simp[mm_apply_copy_group_def] >> strip_tac >>
  CASE_TAC >> simp[] >>
  pairarg_tac >> simp[] >>
  mp_tac (BETA_RULE (Q.INST [`s` |-> `a2`, `i` |-> `x`,
    `ns` |-> `[]`, `rm` |-> `[(x.inst_id,cg)]`] mm_copy_inst_supply_closed)) >>
  impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  simp[]
QED

Theorem mm_mode_supply_closed[local]:
  mm_mint_closed P /\ P (SND (SND a)) ==>
  P (SND (SND (mm_transform_mode
    (\m reps. apply_groups_inst_supply m [] reps) mode a)))
Proof
  PairCases_on `a` >> simp[mm_transform_mode_def] >> strip_tac >>
  qabbrev_tac `walk_start = (a0.bb_instructions,a1,a2)` >>
  qabbrev_tac `walk_step = mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode` >>
  qabbrev_tac `gs = (scan_block a1 mode a0).ss_flushed` >>
  `(\x. P (SND (SND x))) (FOLDL walk_step walk_start gs)` by
    (irule FOLDL_preserves >>
     BETA_TAC >> simp[Abbr `walk_step`, Abbr `walk_start`] >>
     metis_tac[BETA_RULE mm_group_supply_closed]) >>
  Cases_on `FOLDL walk_step walk_start gs` >> Cases_on `r` >> gvs[]
QED

Theorem mm_block_supply_closed[local]:
  mm_mint_closed P /\ P s ==> P (SND (transform_block_supply dfg s bb))
Proof
  strip_tac >>
  simp[transform_block_supply_def, mm_transform_block_def, Excl "FOLDL"] >>
  Cases_on `transform_block_memzero_supply dfg s bb` >>
  rename1 `transform_block_memzero_supply dfg s bb = (zeroed,s1)` >>
  `P s1` by
    (Cases_on `memzero_group_edits (scan_block_memzero dfg bb).mz_flushed` >>
     rename1 `memzero_group_edits _ = (nops,reps)` >>
     Cases_on `mm_flat_map_supply (apply_memzero_inst_supply nops reps) s bb.bb_instructions` >>
     fs[transform_block_memzero_supply_def] >>
     mp_tac (Q.INST [`f` |-> `apply_memzero_inst_supply nops reps`]
       mm_flat_map_supply_closed) >>
     impl_tac >- (rpt strip_tac >> irule (BETA_RULE mm_zero_inst_supply_closed) >>
                 rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
     disch_then (qspecl_then [`bb.bb_instructions`, `s`] mp_tac) >> simp[]) >>
  simp[Excl "FOLDL"] >>
  qabbrev_tac `walk_start = (zeroed,mm_replace_dfg_insts dfg bb.bb_instructions zeroed.bb_instructions,s1)` >>
  qabbrev_tac `walk_step = \a mode. mm_transform_mode
    (\m reps. apply_groups_inst_supply m [] reps) mode a` >>
  `(\x. P (SND (SND x))) (FOLDL walk_step walk_start [CalldataMerge; DloadMerge; Mem2Mem])` by
    (irule FOLDL_preserves >>
     BETA_TAC >> simp[Abbr `walk_step`, Abbr `walk_start`] >>
     metis_tac[BETA_RULE mm_mode_supply_closed]) >>
  Cases_on `FOLDL walk_step walk_start [CalldataMerge; DloadMerge; Mem2Mem]` >>
  Cases_on `r` >> fs[]
QED

Overload mm_walk_fresh[local] =
  ``\(_:instruction) st. (let (id,u) = fresh_inst_id st in
    let (v,t) = fresh_ir_var u in (id,v,t))``

Theorem mm_dload_supply_closed[local]:
  mm_mint_closed P /\ P (SND a) ==> P (SND (mm_merge_dload mm_walk_fresh n a id))
Proof
  PairCases_on `a` >> simp[mm_merge_dload_def] >> strip_tac >>
  rpt (CASE_TAC >> gvs[]) >>
  Cases_on `fresh_inst_id a1` >> simp[] >>
  Cases_on `fresh_ir_var r` >> simp[] >>
  res_tac >> first_assum irule >> FIRST_ASSUM ACCEPT_TAC
QED

Theorem mm_supply_step_closed[local]:
  mm_mint_closed P /\ P (SND a) ==> P (SND (supply_step a n))
Proof
  PairCases_on `a` >> simp[supply_step_def] >> strip_tac >>
  IF_CASES_TAC >> simp[] >>
  pairarg_tac >> simp[] >>
  Cases_on `transform_block_supply (dfg_build_function updated) s1 (EL n updated.fn_blocks)` >> simp[] >>
  `P s1` by
    (qpat_assum `FOLDL _ _ _ = (updated,s1)` (SUBST1_TAC o SYM o SIMP_RULE bool_ss [SND] o AP_TERM ``SND:ir_function # ir_supply -> ir_supply``) >>
     `(\x. P (SND x)) (FOLDL (mm_merge_dload mm_walk_fresh n) (a0,a1)
       (MAP (\i. i.inst_id) (FILTER (\i. i.inst_opcode = DLOAD) (EL n a0.fn_blocks).bb_instructions)))` by
       (irule FOLDL_preserves >>
        BETA_TAC >> simp[] >> rpt strip_tac >>
        mp_tac (BETA_RULE (Q.INST [`id` |-> `x`] mm_dload_supply_closed)) >>
        impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
        simp[]) >>
     fs[]) >>
  mp_tac (BETA_RULE (Q.INST [`dfg` |-> `dfg_build_function updated`,
    `s` |-> `s1`, `bb` |-> `EL n updated.fn_blocks`] mm_block_supply_closed)) >>
  impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  simp[]
QED

Theorem mm_walk_supply_closed[local]:
  mm_mint_closed P /\ P s ==> P (SND (transform_function_supply s fn))
Proof
  strip_tac >> simp[transform_function_supply_fold] >>
  `(\x. P (SND x)) (FOLDL supply_step (fn,s) (COUNT_LIST (LENGTH fn.fn_blocks)))`
    suffices_by simp[] >>
  irule FOLDL_preserves >> BETA_TAC >>
  simp[] >> rpt strip_tac >>
  match_mp_tac (BETA_RULE mm_supply_step_closed) >>
  rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC
QED


Theorem mm_walk_supply_ok:
  ir_supply_inst_ok s ==> ir_supply_inst_ok (SND (transform_function_supply s fn))
Proof
  strip_tac >> match_mp_tac (BETA_RULE mm_walk_supply_closed) >>
  simp[] >> rpt strip_tac >> metis_tac[fresh_inst_id_contract, fresh_ir_var_inst_ok]
QED

Theorem mm_walk_supply_extends:
  ir_supply_extends s (SND (transform_function_supply s fn))
Proof
  match_mp_tac (BETA_RULE
    (Q.INST [`P` |-> `ir_supply_extends s`] mm_walk_supply_closed)) >>
  simp[ir_supply_extends_refl] >> rpt conj_tac >> rpt strip_tac >>
  metis_tac[ir_supply_extends_trans, fresh_inst_id_ir_supply_extends,
            fresh_ir_var_ir_supply_extends]
QED

Theorem mm_local_supply_extends:
  transform_block_supply dfg s b = (c,t) ==> ir_supply_extends s t
Proof
  disch_tac >>
  `ir_supply_extends s (SND (transform_block_supply dfg s b))` suffices_by simp[] >>
  match_mp_tac (BETA_RULE
    (Q.INST [`P` |-> `ir_supply_extends s`] mm_block_supply_closed)) >>
  simp[ir_supply_extends_refl] >> rpt conj_tac >> rpt strip_tac >>
  metis_tac[ir_supply_extends_trans, fresh_inst_id_ir_supply_extends,
            fresh_ir_var_ir_supply_extends]
QED
