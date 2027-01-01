Theory o2LateMemMerge
Ancestors
  o2DynRootsDefs
  o2LateRow o2LateRowShared mmTransform mmTransformSupply mmScan mmSupplyWfProofs
  mmLocalPrefix mmLocalStructureProofs mmSupplyWalkWfProofs makeSsaCurrentProps
  irSupply venomFnScheduleRunner pointerClosure pointerConfinedDefs ptrDiscipline
  venomInst o1PassContract lowerDloadPtrStatic pred_set list rich_list

Theorem mm_late_copy_groups_every[local]:
  (!i. MEM i.inst_opcode [NOP; MCOPY; CALLDATACOPY; DLOADBYTES; MLOAD; CALLDATASIZE] \/
        (MEM i.inst_opcode [CALLDATALOAD; DLOAD] /\ ?w. i.inst_operands = [Lit w]) \/
        (i.inst_opcode = MSTORE /\ ?a. i.inst_operands = [a; Lit 0w]) \/
        (i.inst_opcode = MSTORE /\ ?a v. i.inst_operands = [a; Var v] /\ v NOTIN target) ==> Q i) ==>
  !groups xs dfg s ys g t.
    EVERY Q xs /\ target SUBSET set s.irs_used_vars /\
    FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
      (xs,dfg,s) groups = (ys,g,t) ==>
    EVERY Q ys /\ target SUBSET set t.irs_used_vars
Proof
  strip_tac >> Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `mid = mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode (xs,dfg,s) h` >>
  PairCases_on `mid` >> fs[markerTheory.Abbrev_def] >>
  first_x_assum (qspecl_then [`mid0`,`mid1`,`mid2`,`ys`,`g`,`t`] mp_tac) >>
  simp[] >>
  qpat_x_assum `(_,_,_) = mm_apply_copy_group _ _ _ _` (mp_tac o SYM) >>
  simp[mm_apply_copy_group_def] >>
  Cases_on `FIND (\i. MEM i.inst_id h.cg_inst_ids) (REVERSE xs)` >> simp[]
  >- (strip_tac >> gvs[]) >>
  rename1 `FIND _ _ = SOME rep` >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  rename1 `apply_groups_inst_supply _ _ _ s rep = (replacement,sp)` >>
  `target SUBSET set sp.irs_used_vars` by
    (drule mm_local_mode_old_use >> fs[SUBSET_DEF] >> metis_tac[]) >>
  `Q rep` by (fs[EVERY_MEM] >> metis_tac[FIND_MEM, MEM_REVERSE]) >>
  `EVERY Q replacement` by
    (qpat_x_assum `apply_groups_inst_supply _ _ _ _ _ = _` mp_tac >>
     simp[apply_groups_inst_supply_def, AllCaseEqs()] >> strip_tac >> gvs[fresh_inst_id_def] >>
     imp_res_tac fresh_ir_var_contract >> fs[SUBSET_DEF] >>
     rpt conj_tac >> first_x_assum irule >>
     simp[mk_nop_from_def, mk_bulk_copy_inst_def,
       mk_load_inst_def, mk_mstore_from_load_def, mode_copy_opcode_def, mode_load_opcode_def] >> Cases_on `mode` >> simp[mode_copy_opcode_def, mode_load_opcode_def] >> metis_tac[]) >>
  impl_tac >-
    (simp[EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF, EVERY_MEM] >>
     gen_tac >> strip_tac >> rpt IF_CASES_TAC >> simp[] >>
     fs[EVERY_MEM] >- (qpat_x_assum `!i. _ \/ _ ==> Q i` irule >> simp[mk_nop_from_def]) >> metis_tac[]) >> simp[]
QED

Theorem mm_late_local_phase_every[local]:
  (!i. MEM i.inst_opcode [NOP; MCOPY; CALLDATACOPY; DLOADBYTES; MLOAD; CALLDATASIZE] \/
        (MEM i.inst_opcode [CALLDATALOAD; DLOAD] /\ ?w. i.inst_operands = [Lit w]) \/
        (i.inst_opcode = MSTORE /\ ?a. i.inst_operands = [a; Lit 0w]) \/
        (i.inst_opcode = MSTORE /\ ?a v. i.inst_operands = [a; Var v] /\ v NOTIN target) ==> Q i) /\
  EVERY Q bb.bb_instructions /\ target SUBSET set s.irs_used_vars /\
  mm_local_phase dfg phase (bb,s) = (cc,t) ==>
  EVERY Q cc.bb_instructions
Proof
  Cases_on `phase`
  >- (simp[mm_local_phase_def, transform_block_memzero_supply_def] >>
      pairarg_tac >> simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
      drule_at (Pat `mm_flat_map_supply _ _ _ = _`) mm_flat_map_supply_every >>
      simp[] >> disch_then irule >>
      rpt strip_tac >> gvs[apply_memzero_inst_supply_def, AllCaseEqs()] >>
      rpt conj_tac >> first_x_assum irule >>
      simp[mk_nop_from_def, mk_zero_store_inst_def, mk_memzero_calldatacopy_def]) >>
  simp[mm_local_phase_def, transform_block_mode_supply_def, mm_transform_mode_def] >>
  Cases_on `FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) x)
      (bb.bb_instructions,dfg,s) (scan_block dfg x bb).ss_flushed` >>
  rename1 `FOLDL _ _ _ = (insts,tail)` >> Cases_on `tail` >>
  simp[] >> strip_tac >> gvs[] >>
  mp_tac (Q.INST [`Q` |-> `Q`, `target` |-> `target`, `mode` |-> `x`]
    mm_late_copy_groups_every) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`(scan_block dfg x bb).ss_flushed`,
    `bb.bb_instructions`, `dfg`, `s`, `insts`, `q`, `r`] mp_tac) >> simp[]
QED

Theorem mm_late_local_prefix_every[local]:
  (!i. MEM i.inst_opcode [NOP; MCOPY; CALLDATACOPY; DLOADBYTES; MLOAD; CALLDATASIZE] \/
        (MEM i.inst_opcode [CALLDATALOAD; DLOAD] /\ ?w. i.inst_operands = [Lit w]) \/
        (i.inst_opcode = MSTORE /\ ?a. i.inst_operands = [a; Lit 0w]) \/
        (i.inst_opcode = MSTORE /\ ?a v. i.inst_operands = [a; Var v] /\ v NOTIN target) ==> Q i) ==>
  !k bb sk. k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
    EVERY Q (EL index fn0.fn_blocks).bb_instructions /\
    target SUBSET set supply.irs_used_vars ==> EVERY Q bb.bb_instructions
Proof
  strip_tac >> Induct >- simp[mm_local_prefix_zero] >>
  rpt strip_tac >>
  `k < 4 /\ k <= 4` by decide_tac >>
  Cases_on `mm_local_prefix fn0 supply index k` >>
  rename1 `mm_local_prefix fn0 supply index k = (prev,sp)` >>
  `EVERY Q prev.bb_instructions` by metis_tac[] >>
  `target SUBSET set sp.irs_used_vars` by
    (fs[SUBSET_DEF] >> metis_tac[mm_local_prefix_used_vars_mono]) >>
  fs[mm_local_prefix_suc] >> irule mm_late_local_phase_every >> simp[] >>
  qexistsl_tac [`prev`,`mm_local_prefix_dfg fn0 supply index k`,
    `EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]`,
    `sp`,`sk`,`target`] >>
  simp[] >> first_assum ACCEPT_TAC
QED
Theorem mm_late_dload_every[local]:
  (!i. MEM i.inst_opcode [NOP; MCOPY; CALLDATACOPY; DLOADBYTES; MLOAD; CALLDATASIZE] \/
        (MEM i.inst_opcode [CALLDATALOAD; DLOAD] /\ ?w. i.inst_operands = [Lit w]) \/
        (i.inst_opcode = MSTORE /\ ?a. i.inst_operands = [a; Lit 0w]) \/
        (i.inst_opcode = MSTORE /\ ?a v. i.inst_operands = [a; Var v] /\ v NOTIN target) ==> Q i) /\
  (!i old new. Q i /\ new NOTIN target ==>
    Q (i with inst_operands := MAP (\op. if op = Var old then Var new else op) i.inst_operands)) /\
  EVERY Q (fn_insts fn) /\ target SUBSET set s.irs_used_vars /\
  mm_merge_dload
    (\_ st. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st)) index (fn,s) load_id = (fn',s') ==>
  EVERY Q (fn_insts fn') /\ target SUBSET set s'.irs_used_vars /\
  fn'.fn_name = fn.fn_name /\ LENGTH fn'.fn_blocks = LENGTH fn.fn_blocks
Proof
  strip_tac >> gvs[Once mm_merge_dload_def] >>
  Cases_on `dfg_get_inst_by_id (dfg_build_function fn) load_id` >> gvs[] >>
  rename1 `dfg_get_inst_by_id _ load_id = SOME li` >>
  Cases_on `find_dload_mstore_pair (dfg_build_function fn) li`
  >- (gvs[] >>
      Cases_on `li.inst_operands` >> gvs[] >>
      rename1 `li.inst_operands = src::ops` >> Cases_on `ops` >> gvs[] >>
      Cases_on `li.inst_outputs` >> gvs[] >>
      rename1 `li.inst_outputs = old_var::outs` >> Cases_on `outs` >> gvs[] >>
      Cases_on `dfg_get_uses (dfg_build_function fn) old_var` >> gvs[] >>
      rename1 `dfg_get_uses _ old_var = first::uses` >> Cases_on `uses` >> gvs[] >>
      Cases_on `FIND (\i. MEM old_var (operand_vars i.inst_operands))
        (EL index fn.fn_blocks).bb_instructions` >> gvs[] >>
      rename1 `FIND _ _ = SOME store` >>
      Cases_on `dload_store_destination old_var store` >> gvs[] >>
      qpat_x_assum `_ = (fn',s')` mp_tac >>
      simp[fresh_inst_id_def] >> pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
      qpat_x_assum `(\(v,t). _) (fresh_ir_var _) = _` mp_tac >>
      Cases_on `fresh_ir_var (s with <|irs_next_inst := SUC s.irs_next_inst;
             irs_used_inst_ids := s.irs_next_inst::s.irs_used_inst_ids|>)` >> simp[] >>
      strip_tac >> gvs[] >> drule fresh_ir_var_contract >>
      disch_then (strip_assume_tac o GEN_ALL o CONJUNCT1) >>
      drule fresh_ir_var_contract >> disch_then (assume_tac o CONJUNCT1 o CONJUNCT2) >> fs[] >>
      `new_var NOTIN target` by (fs[SUBSET_DEF] >> metis_tac[]) >>
      simp[SUBSET_DEF] >>
      fs[fn_insts_def, fn_insts_blocks_MEM, EVERY_MEM, MEM_MAP, MEM_FLAT, PULL_EXISTS] >>
      rpt strip_tac >> gvs[mm_dload_multi_inst_def] >>
      Cases_on `y.inst_id = load_id` >> gvs[]
      >- (qpat_x_assum `!i. _ \/ _ ==> Q i` irule >> simp[mk_nop_from_def]) >>
      Cases_on `y.inst_id = store.inst_id` >> gvs[]
      >- (qpat_x_assum `!i. _ \/ _ ==> Q i` irule >> simp[mk_dloadbytes_inst_def]) >>
      qpat_x_assum `!i old new. Q i /\ new NOTIN target ==> _` irule >> metis_tac[]) >>
  gvs[fn_insts_def, fn_insts_blocks_MEM, EVERY_MEM, MEM_MAP, PULL_EXISTS,
      transform_block_dload_def] >>
  rpt strip_tac >> simp[transform_dload_inst_def] >>
  IF_CASES_TAC >> simp[] >> rpt (BasicProvers.TOP_CASE_TAC >> simp[])
  >- (qpat_x_assum `!i. _ \/ _ ==> Q i` irule >> simp[mk_nop_from_def])
  >- metis_tac[] >>
  qpat_x_assum `!i. _ \/ _ ==> Q i` irule >> simp[mk_dloadbytes_inst_def]
QED

Theorem mm_late_supply_step[local]:
  (!i. MEM i.inst_opcode [NOP; MCOPY; CALLDATACOPY; DLOADBYTES; MLOAD; CALLDATASIZE] \/
        (MEM i.inst_opcode [CALLDATALOAD; DLOAD] /\ ?w. i.inst_operands = [Lit w]) \/
        (i.inst_opcode = MSTORE /\ ?a. i.inst_operands = [a; Lit 0w]) \/
        (i.inst_opcode = MSTORE /\ ?a v. i.inst_operands = [a; Var v] /\ v NOTIN target) ==> Q i) /\
  (!i old new. Q i /\ new NOTIN target ==>
    Q (i with inst_operands := MAP (\op. if op = Var old then Var new else op) i.inst_operands)) /\
  EVERY Q (fn_insts fn) /\ target SUBSET set s.irs_used_vars /\
  supply_step (fn,s) index = (fn',s') ==>
  EVERY Q (fn_insts fn') /\ target SUBSET set s'.irs_used_vars /\
  fn'.fn_name = fn.fn_name
Proof
  simp[supply_step_def] >> strip_tac >>
  Cases_on `index < LENGTH fn.fn_blocks` >> gvs[] >>
  qabbrev_tac `dload_step = mm_merge_dload
    (\_ st. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st)) index` >>
  qpat_x_assum `_ = (fn',s')` mp_tac >> pairarg_tac >> simp[] >>
  rename1 `FOLDL dload_step (fn,s) _ = (updated,s1)` >>
  qabbrev_tac `invariant = \(f,st). EVERY Q (fn_insts f) /\
     target SUBSET set st.irs_used_vars /\ f.fn_name = fn.fn_name /\
     LENGTH f.fn_blocks = LENGTH fn.fn_blocks` >>
  `!acc id. invariant acc ==> invariant (dload_step acc id)` by
    (Cases >> rpt gen_tac >> Cases_on `dload_step (q,r) id` >>
     fs[Abbr `invariant`, Abbr `dload_step`] >> rpt strip_tac >>
     drule_at (Pat `mm_merge_dload _ _ _ _ = _`) mm_late_dload_every >>
     disch_then (qspecl_then [`target`,`Q`] mp_tac) >> simp[] >> metis_tac[]) >>
  `invariant (updated,s1)` by
    (qpat_x_assum `FOLDL _ _ _ = _` (SUBST1_TAC o SYM) >>
     irule FOLDL_preserves >> simp[Abbr `invariant`]) >>
  fs[Abbr `invariant`] >>
  Cases_on `transform_block_supply (dfg_build_function updated) s1 (EL index updated.fn_blocks)` >>
  rename1 `transform_block_supply _ _ _ = (cc,t)` >> simp[] >> strip_tac >> gvs[] >>
  qpat_x_assum `transform_block_supply _ _ _ = _` mp_tac >>
  simp[mm_local_supply_prefix] >> strip_tac >>
  `EVERY Q (EL index updated.fn_blocks).bb_instructions` by
    (fs[fn_insts_def, fn_insts_blocks_MEM, EVERY_MEM] >> metis_tac[EL_MEM]) >>
  `EVERY Q cc.bb_instructions` by
    (mp_tac (Q.INST [`Q` |-> `Q`, `target` |-> `target`, `fn0` |-> `updated`,
         `supply` |-> `s1`, `index` |-> `index`] mm_late_local_prefix_every) >>
     impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`4`,`cc`,`s'`] mp_tac) >> simp[]) >>
  conj_tac >-
    (fs[fn_insts_def, fn_insts_blocks_MEM, EVERY_MEM, MEM_LUPDATE] >>
     metis_tac[EL_MEM]) >>
  fs[SUBSET_DEF] >> metis_tac[mm_local_prefix_used_vars_mono, DECIDE ``4 <= 4``]
QED

Theorem mem_merge_late_ptr_row_fn:
  ir_supply_covers_fn s fn /\
  mmTransformSupply$transform_function_supply s fn = (fn',s') /\
  affine_pointer_ops fn (o2_roots P fn) /\ non_mem_addr_ok fn (o2_roots P fn) /\
  non_ptr_store_ok fn (o2_roots P fn) ==>
  affine_pointer_ops fn' (o2_roots P fn') /\ non_mem_addr_ok fn' (o2_roots P fn') /\
  non_ptr_store_ok fn' (o2_roots P fn')
Proof
  strip_tac >>
  qabbrev_tac `target = pointer_derived_vars fn (o2_roots P fn)` >>
  `o2_roots P fn SUBSET target` by
    simp[Abbr `target`, pointer_derived_vars_roots, FINITE_o2_roots] >>
  `target SUBSET set s.irs_used_vars` by
    (simp[Abbr `target`] >> irule ptr_derived_least >> simp[FINITE_o2_roots] >>
     `!i v. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> MEM v s.irs_used_vars` by
       (fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >>
        metis_tac[fn_ir_vars_member, fn_insts_def, fn_insts_blocks_MEM]) >>
     simp[SUBSET_DEF, o2_roots_def, ptr_roots_def, bump_roots_def, alloca_roots_def] >>
     rpt strip_tac >> gvs[inst_output_def, AllCaseEqs()] >> qpat_x_assum `!i v. _ ==> _` (qspec_then `inst` mp_tac) >> simp[]) >>
  qabbrev_tac `Q = \i:instruction.
    (!out. (i.inst_opcode = ALLOCA \/ i.inst_opcode = DALLOCA \/
         (i.inst_opcode = PARAM /\ ?idx. i.inst_operands = [Lit idx] /\ w2n idx IN P fn.fn_name)) /\
         inst_output i = SOME out ==> out IN target) /\
    (!out rest. i.inst_opcode = BUMP /\ i.inst_outputs = out::rest ==> out IN target) /\
    (!u out. is_pointer_preserving_op i.inst_opcode /\ MEM (Var u) i.inst_operands /\
             u IN target /\ MEM out i.inst_outputs ==> out IN target) /\
    (!op1 op2. (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\ i.inst_operands = [op1;op2] ==>
       ~(?v1 v2. op1 = Var v1 /\ op2 = Var v2 /\ v1 IN target /\ v2 IN target) /\
       (i.inst_opcode = SUB ==> !v. op2 = Var v ==> v NOTIN target)) /\
    (!v rest. MEM i.inst_opcode le_nonmemory_opcodes /\
              i.inst_operands = Var v::rest ==> v NOTIN target) /\
    (!a v. i.inst_opcode = MSTORE /\ i.inst_operands = [a; Var v] ==>
           v NOTIN target)` >>
  `EVERY Q (fn_insts fn)` by
    (simp[Abbr `Q`, EVERY_MEM] >> rpt strip_tac
     >- (fs[SUBSET_DEF, o2_roots_def, ptr_roots_def, alloca_roots_def] >> metis_tac[])
     >- (fs[SUBSET_DEF, o2_roots_def, ptr_roots_def, alloca_roots_def] >> metis_tac[])
     >- (fs[SUBSET_DEF, o2_roots_def, ptr_roots_def, alloca_roots_def] >> metis_tac[])
     >- (fs[SUBSET_DEF, o2_roots_def, bump_roots_def] >> metis_tac[])
     >- (simp[Abbr `target`] >> irule pointer_derived_vars_closed >>
         simp[FINITE_o2_roots] >> metis_tac[])
     >- (fs[affine_pointer_ops_def, Abbr `target`, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[])
     >- (fs[affine_pointer_ops_def, Abbr `target`, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
     fs[affine_pointer_ops_def, non_mem_addr_ok_def, non_ptr_store_ok_def, Abbr `target`, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  `!i. MEM i.inst_opcode [NOP; MCOPY; CALLDATACOPY; DLOADBYTES; MLOAD; CALLDATASIZE] \/
        (MEM i.inst_opcode [CALLDATALOAD; DLOAD] /\ ?w. i.inst_operands = [Lit w]) \/
        (i.inst_opcode = MSTORE /\ ?a. i.inst_operands = [a; Lit 0w]) \/
        (i.inst_opcode = MSTORE /\ ?a v. i.inst_operands = [a; Var v] /\ v NOTIN target) ==> Q i` by
    (simp[Abbr `Q`, le_nonmemory_opcodes_def] >> rpt strip_tac >> gvs[is_pointer_preserving_op_def]) >>
  `!i old new. Q i /\ new NOTIN target ==>
        Q (i with inst_operands := MAP (\op. if op = Var old then Var new else op) i.inst_operands)` by
    (qpat_x_assum `EVERY Q _` kall_tac >> qpat_x_assum `!i. _ ==> Q i` kall_tac >>
     simp[Abbr `Q`, inst_output_def, MEM_MAP, MAP_EQ_CONS] >>
     rpt strip_tac >> fs[] >>
     rpt (qpat_x_assum `_ = (if _ then _ else _)` mp_tac >>
          IF_CASES_TAC >> simp[] >> strip_tac) >> fs[] >> metis_tac[]) >>
  qabbrev_tac `invariant = \(f,st). EVERY Q (fn_insts f) /\
    target SUBSET set st.irs_used_vars /\ f.fn_name = fn.fn_name` >>
  `!acc n. invariant acc ==> invariant (supply_step acc n)` by
    (Cases >> rpt gen_tac >> Cases_on `supply_step (q,r) n` >>
     fs[Abbr `invariant`] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     drule_at (Pat `supply_step _ _ = _`) mm_late_supply_step >>
     disch_then (qspecl_then [`target`,`Q`] mp_tac) >> simp[] >>
     impl_tac >- first_assum ACCEPT_TAC >>
     simp[]) >>
  `invariant (fn',s')` by
    (fs[transform_function_supply_fold] >>
     qpat_x_assum `FOLDL _ _ _ = _` (SUBST1_TAC o SYM) >>
     irule FOLDL_preserves >> simp[Abbr `invariant`]) >>
  qpat_x_assum `!acc n. invariant acc ==> _` kall_tac >>
  qpat_x_assum `!i old new. Q i /\ _ ==> _` kall_tac >>
  qpat_x_assum `!i. _ ==> Q i` kall_tac >>
  qpat_x_assum `EVERY Q (fn_insts fn)` kall_tac >>
  fs[Abbr `invariant`, Abbr `Q`, EVERY_MEM] >>
  `pointer_derived_vars fn' (o2_roots P fn') SUBSET target` by
    (irule ptr_derived_least >> simp[FINITE_o2_roots] >>
     fs[SUBSET_DEF, o2_roots_def, ptr_roots_def, alloca_roots_def, bump_roots_def] >>
     metis_tac[]) >>
  fs[affine_pointer_ops_def, non_mem_addr_ok_def, non_ptr_store_ok_def, fn_insts_def, fn_insts_blocks_MEM, SUBSET_DEF] >>
  metis_tac[]
QED
