Theory o2WalkMmDloadCases
Ancestors
  mmTransform mmScan mmDfgProofs mmWfProofs dfgDefs venomWf venomInst
  irSupply venomFnInstsProofs list pair

Overload mm_fresh[local] =
  ``\_:instruction st. (\(id,u). (\(v,t). (id,v,t)) (fresh_ir_var u)) (fresh_inst_id st)``

Theorem mm_dload_merge_cases:
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\
  index < LENGTH fn.fn_blocks /\ MEM li (EL index fn.fn_blocks).bb_instructions /\
  li.inst_opcode = DLOAD /\
  mm_merge_dload mm_fresh index (fn,supply) li.inst_id = (dst,t) ==>
  (dst = fn /\ t = supply) \/
  (?dp store src addr old.
    MEM store (fn_insts fn) /\ store.inst_opcode = MSTORE /\
    store.inst_operands = [addr; Var old] /\
    li.inst_operands = [src] /\ li.inst_outputs = [old] /\
    dp.dp_dload_id = li.inst_id /\ dp.dp_mstore_id = store.inst_id /\
    dp.dp_src = src /\ dp.dp_dst = addr /\
    dst = fn with fn_blocks := MAP (transform_block_dload [dp]) fn.fn_blocks /\ t = supply) \/
  (?store src addr old id s1 v.
    MEM store (fn_insts fn) /\ store.inst_opcode = MSTORE /\
    store.inst_operands = [addr; Var old] /\
    li.inst_operands = [src] /\ li.inst_outputs = [old] /\
    fresh_inst_id supply = (id,s1) /\ fresh_ir_var s1 = (v,t) /\
    dst = fn with fn_blocks := MAP (\b. b with bb_instructions :=
      FLAT (MAP (mm_dload_multi_inst li.inst_id store.inst_id old src addr id v)
        b.bb_instructions)) fn.fn_blocks)
Proof
  strip_tac >>
  `MEM li (fn_insts fn)` by
    (metis_tac[MEM_fn_insts, EL_MEM]) >>
  `inst_wf li` by
    (fs[fn_inst_wf_def] >> metis_tac[EL_MEM]) >>
  `?src old. li.inst_operands = [src] /\ li.inst_outputs = [old]` by
    (qpat_x_assum `inst_wf li` mp_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute] >> metis_tac[]) >>
  `mm_dfg_matches (dfg_build_function fn) (fn_insts fn)` by
    (irule mm_dfg_build_matches >> fs[wf_ssa_def, wf_function_def]) >>
  `dfg_get_inst_by_id (dfg_build_function fn) li.inst_id = SOME li` by
    fs[mm_dfg_matches_def] >>
  qpat_x_assum `mm_merge_dload _ _ _ _ = _` mp_tac >>
  simp[mm_merge_dload_def] >>
  Cases_on `dfg_get_uses (dfg_build_function fn) old` >> simp[find_dload_mstore_pair_def] >>
  rename1 `dfg_get_uses _ old = first::rest` >>
  Cases_on `rest` >> simp[find_dload_mstore_pair_def]
  >- (
    Cases_on `dload_store_destination old first` >> simp[] >>
    rename1 `dload_store_destination old first = SOME addr` >>
    strip_tac >> DISJ2_TAC >> DISJ1_TAC >>
    `MEM first (fn_insts fn)` by
      (`MEM first (dfg_get_uses (dfg_build_function fn) old)` by simp[] >>
       qpat_assum `mm_dfg_matches _ _`
         (strip_assume_tac o REWRITE_RULE [mm_dfg_matches_def]) >>
       qpat_assum `!v i. MEM i (dfg_get_uses _ v) <=> _`
         (drule_then strip_assume_tac o iffLR o Q.SPECL [`old:string`, `first:instruction`]) >>
       FIRST_ASSUM ACCEPT_TAC) >>
    qexistsl [`<|dp_dload_id := li.inst_id; dp_mstore_id := first.inst_id;
                 dp_src := src; dp_dst := addr|>`, `first`] >>
    fs[dload_store_destination_def, AllCaseEqs()] >> metis_tac[]) >>
  Cases_on `FIND (\i. MEM old (operand_vars i.inst_operands))
    (EL index fn.fn_blocks).bb_instructions` >> simp[] >>
  rename1 `FIND _ _ = SOME store` >>
  Cases_on `dload_store_destination old store` >> simp[] >>
  Cases_on `fresh_inst_id supply` >> simp[] >>
  rename1 `fresh_inst_id supply = (id,s1)` >>
  Cases_on `fresh_ir_var s1` >> simp[] >> strip_tac >>
  DISJ2_TAC >> DISJ2_TAC >>
  `MEM store (fn_insts fn)` by
    (metis_tac[FIND_MEM, MEM_fn_insts, EL_MEM]) >>
  fs[dload_store_destination_def, AllCaseEqs()] >>
  metis_tac[]
QED
