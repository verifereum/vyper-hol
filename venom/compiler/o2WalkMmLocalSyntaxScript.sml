Theory o2WalkMmLocalSyntax
Ancestors
  mmTransformSupply mmTransform mmScan mmSupplyWfProofs
  irSupply irSupplyFreshProps venomFnScheduleRunner
  venomInst makeSsaCurrentProps list rich_list pair alist

Overload mm_local_output[local] =
  ``\reserved xs i.
    MEM i xs \/
    (MEM i.inst_opcode [NOP; MSTORE; MLOAD; CALLDATALOAD; DLOAD; MCOPY; CALLDATACOPY; DLOADBYTES; CALLDATASIZE] /\
     (!l. ~MEM (Label l) i.inst_operands) /\
     (i.inst_opcode = CALLDATASIZE ==> i.inst_operands = []) /\
     !v. MEM v (inst_ir_vars i) ==> isPREFIX "formal_var_" v /\ ~MEM v reserved.irs_used_vars)``

Theorem mm_local_fresh[local]:
  ir_supply_extends reserved s /\ fresh_inst_id s = (id,s1) /\ fresh_ir_var s1 = (v,t) ==>
  ir_supply_extends reserved t /\ isPREFIX "formal_var_" v /\ ~MEM v reserved.irs_used_vars
Proof
  strip_tac >>
  `ir_supply_extends reserved s1` by
    metis_tac[ir_supply_extends_trans, fresh_inst_id_ir_supply_extends] >>
  drule fresh_ir_var_contract >> strip_tac >> rpt conj_tac
  >- metis_tac[ir_supply_extends_trans, fresh_ir_var_ir_supply_extends]
  >- simp[IS_PREFIX_APPEND, Excl "isPREFIX"] >>
  fs[ir_supply_extends_def, list_subset_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem mm_local_zero_chunk[local]:
  ir_supply_extends reserved s /\ mm_local_output reserved xs i /\
  apply_memzero_inst_supply nops reps s i = (out,t) ==>
  ir_supply_extends reserved t /\ EVERY (mm_local_output reserved xs) out
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `apply_memzero_inst_supply _ _ _ _ = _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [apply_memzero_inst_supply_def, AllCaseEqs()]) >>
  gvs[mk_nop_from_def, mk_zero_store_inst_def, mk_memzero_calldatacopy_def,
      inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var, Excl "isPREFIX"] >>
  FIRST [DISJ2_TAC >> FIRST_ASSUM ACCEPT_TAC,
         drule_all_then strip_assume_tac mm_local_fresh >> simp[Excl "isPREFIX"]]
QED

Theorem mm_local_copy_chunk[local]:
  ir_supply_extends reserved s /\ mm_local_output reserved xs i /\
  apply_groups_inst_supply mode nops reps s i = (out,t) ==>
  ir_supply_extends reserved t /\ EVERY (mm_local_output reserved xs) out
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `mode` >>
  qpat_x_assum `apply_groups_inst_supply _ _ _ _ _ = _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [apply_groups_inst_supply_def, AllCaseEqs()]) >>
  gvs[mk_nop_from_def, mk_bulk_copy_inst_def, mk_load_inst_def, mk_mstore_from_load_def,
      mode_copy_opcode_def, mode_load_opcode_def, inst_ir_vars_def, inst_uses_def,
      MEM_operand_vars_eq_Var, Excl "isPREFIX"] >>
  FIRST [DISJ2_TAC >> FIRST_ASSUM ACCEPT_TAC,
         drule_all_then strip_assume_tac mm_local_fresh >> simp[Excl "isPREFIX"]]
QED

Theorem mm_local_zero_list[local]:
  !ys s out t. ir_supply_extends reserved s /\ EVERY (mm_local_output reserved xs) ys /\
    mm_flat_map_supply (apply_memzero_inst_supply nops reps) s ys = (out,t) ==>
    ir_supply_extends reserved t /\ EVERY (mm_local_output reserved xs) out
Proof
  Induct >> simp[mm_flat_map_supply_def, AllCaseEqs(), Excl "isPREFIX"] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  fs[Excl "isPREFIX"] >>
  drule_at (Pat `apply_memzero_inst_supply _ _ _ _ = _`) mm_local_zero_chunk >>
  disch_then (qspecl_then [`xs`, `reserved`] mp_tac) >>
  (impl_tac >- (simp[Excl "isPREFIX"] >> metis_tac[])) >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [Excl "isPREFIX"]) >>
  qpat_x_assum `!s out t. _ ==> _` (drule_all_then strip_assume_tac) >>
  qpat_x_assum `_ ++ _ = out` (SUBST_ALL_TAC o SYM) >>
  simp[EVERY_APPEND, Excl "isPREFIX"]
QED

Theorem mm_local_group[local]:
  ir_supply_extends reserved s /\ EVERY (mm_local_output reserved xs) ys /\
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode (ys,g,s) cg =
    (out,dfg',t) ==>
  ir_supply_extends reserved t /\ EVERY (mm_local_output reserved xs) out
Proof
  strip_tac >> qpat_x_assum `mm_apply_copy_group _ _ _ _ = _` mp_tac >>
  simp[mm_apply_copy_group_def, Excl "isPREFIX"] >>
  Cases_on `FIND (\j. MEM j.inst_id cg.cg_inst_ids) (REVERSE ys)` >> simp[Excl "isPREFIX"]
  >- (strip_tac >> gvs[Excl "isPREFIX"]) >>
  rename1 `FIND _ _ = SOME rep` >>
  pairarg_tac >> simp[Excl "isPREFIX"] >> strip_tac >> gvs[Excl "isPREFIX"] >>
  drule_at (Pat `apply_groups_inst_supply _ _ _ _ _ = _`) mm_local_copy_chunk >>
  disch_then (qspecl_then [`xs`, `reserved`] mp_tac) >>
  (impl_tac >-
    (drule FIND_MEM >> simp[MEM_REVERSE, Excl "isPREFIX"] >> fs[EVERY_MEM, Excl "isPREFIX"])) >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [Excl "isPREFIX"]) >>
  simp[EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF, EVERY_MEM, Excl "isPREFIX"] >>
  rpt strip_tac >>
  rename1 `MEM src ys` >>
  Cases_on `src.inst_id = rep.inst_id`
  >- fs[EVERY_MEM, Excl "isPREFIX"] >>
  Cases_on `MEM src.inst_id
    (nop_ids_of_group (mm_replace_dfg_insts g [rep] replacement) mode ys cg)` >>
  gvs[EVERY_MEM, mk_nop_from_def, inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var, Excl "isPREFIX"]
QED

Theorem mm_local_groups[local]:
  !groups a.
    (\x. ir_supply_extends reserved (SND (SND x)) /\
         EVERY (mm_local_output reserved xs) (FST x)) a ==>
    (\x. ir_supply_extends reserved (SND (SND x)) /\
         EVERY (mm_local_output reserved xs) (FST x))
    (FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode) a groups)
Proof
  rpt gen_tac >> disch_tac >> irule FOLDL_preserves >> asm_simp_tac bool_ss [] >>
  rpt gen_tac >> PairCases_on `a'` >> simp[Excl "isPREFIX"] >> disch_tac >>
  Cases_on `mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode
    (a'0,a'1,a'2) x` >> Cases_on `r` >> simp[Excl "isPREFIX"] >>
  drule_at (Pat `mm_apply_copy_group _ _ _ _ = _`) mm_local_group >>
  disch_then (qspecl_then [`xs`, `reserved`] mp_tac) >>
  fs[Excl "isPREFIX"]
QED

Theorem mm_local_modes[local]:
  !modes a.
    (\x. ir_supply_extends reserved (SND (SND x)) /\
         EVERY (mm_local_output reserved xs) (FST x).bb_instructions) a ==>
    (\x. ir_supply_extends reserved (SND (SND x)) /\
         EVERY (mm_local_output reserved xs) (FST x).bb_instructions)
    (FOLDL (\a mode. mm_transform_mode (\m reps. apply_groups_inst_supply m [] reps) mode a) a modes)
Proof
  rpt gen_tac >> disch_tac >> irule FOLDL_preserves >> asm_simp_tac bool_ss [] >>
  rpt gen_tac >> PairCases_on `a'` >> simp[mm_transform_mode_def, Excl "isPREFIX"] >> strip_tac >>
  qabbrev_tac `mid = FOLDL (mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) x) (a'0.bb_instructions,a'1,a'2)
    (scan_block a'1 x a'0).ss_flushed` >>
  `ir_supply_extends reserved (SND (SND mid)) /\
   EVERY (mm_local_output reserved xs) (FST mid)` by
    (simp[Abbr `mid`, Excl "isPREFIX"] >>
     mp_tac (BETA_RULE (Q.SPEC `(scan_block a'1 x a'0).ss_flushed`
       (Q.INST [`mode` |-> `x`] mm_local_groups))) >>
     disch_then (qspec_then `(a'0.bb_instructions,a'1,a'2)` mp_tac) >> simp[Excl "isPREFIX"]) >>
  Cases_on `mid` >> Cases_on `r` >> fs[Excl "isPREFIX"]
QED

Theorem mm_walk_local_output:
  transform_block_supply dfg s b = (out,t) ==>
  EVERY (mm_local_output s b.bb_instructions) out.bb_instructions
Proof
  simp[transform_block_supply_def, mm_transform_block_def, Excl "FOLDL", Excl "isPREFIX"] >>
  pairarg_tac >> simp[Excl "FOLDL", Excl "isPREFIX"] >>
  rename1 `transform_block_memzero_supply dfg s b = (zeroed,s1)` >>
  `ir_supply_extends s s1 /\ EVERY (mm_local_output s b.bb_instructions) zeroed.bb_instructions` by
    (Cases_on `memzero_group_edits (scan_block_memzero dfg b).mz_flushed` >>
     rename1 `memzero_group_edits _ = (nops,reps)` >>
     Cases_on `mm_flat_map_supply (apply_memzero_inst_supply nops reps) s b.bb_instructions` >>
     gvs[transform_block_memzero_supply_def, Excl "isPREFIX"] >>
     drule_at (Pat `mm_flat_map_supply _ _ _ = _`) (BETA_RULE mm_local_zero_list) >>
     disch_then (qspecl_then [`b.bb_instructions`, `s`] mp_tac) >>
     simp[ir_supply_extends_refl, EVERY_MEM, Excl "isPREFIX"]) >>
  qabbrev_tac `mid = FOLDL (\a mode. mm_transform_mode
    (\m reps. apply_groups_inst_supply m [] reps) mode a)
    (zeroed,mm_replace_dfg_insts dfg b.bb_instructions zeroed.bb_instructions,s1)
    [CalldataMerge; DloadMerge; Mem2Mem]` >>
  `EVERY (mm_local_output s b.bb_instructions) (FST mid).bb_instructions` by
    (simp[Abbr `mid`, Excl "FOLDL", Excl "isPREFIX"] >>
     mp_tac (BETA_RULE (Q.SPECL [`[CalldataMerge; DloadMerge; Mem2Mem]`,
       `(zeroed,mm_replace_dfg_insts dfg b.bb_instructions zeroed.bb_instructions,s1)`]
       (Q.INST [`reserved` |-> `s`, `xs` |-> `b.bb_instructions`] mm_local_modes))) >>
     fs[Excl "FOLDL", Excl "isPREFIX"]) >>
  Cases_on `mid` >> Cases_on `r` >> simp[Excl "isPREFIX"] >> strip_tac >> gvs[Excl "isPREFIX"]
QED

Theorem mm_walk_local_syntax:
  transform_block_supply dfg s b = (out,t) ==>
  EVERY (\i. MEM i b.bb_instructions \/
    (MEM i.inst_opcode [NOP; MSTORE; MLOAD; CALLDATALOAD; DLOAD; MCOPY; CALLDATACOPY; DLOADBYTES; CALLDATASIZE] /\
     (!l. ~MEM (Label l) i.inst_operands) /\
     !v. MEM v (inst_ir_vars i) ==> isPREFIX "formal_var_" v /\ ~MEM v s.irs_used_vars))
    out.bb_instructions
Proof
  disch_then (mp_tac o MATCH_MP (BETA_RULE mm_walk_local_output)) >>
  simp_tac bool_ss [EVERY_MEM] >> metis_tac[]
QED
