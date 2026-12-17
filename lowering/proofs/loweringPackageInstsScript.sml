Theory loweringPackageInsts
Ancestors vyperCompiler loweringShapeDefs list venomInst unitShapeDefs sorting

Theorem split_blocks_at_partition:
  !blocks label prefix suffix.
    split_blocks_at label blocks = SOME (prefix,suffix) ==>
    blocks = prefix ++ suffix
Proof
  Induct >> simp[split_blocks_at_def] >> rpt gen_tac >>
  IF_CASES_TAC >> gvs[AllCaseEqs()] >> strip_tac >> gvs[] >>
  first_x_assum drule >> simp[]
QED

Theorem package_internal_blocks_subset:
  !descriptors blocks entry_blocks functions.
    package_internal_blocks descriptors blocks = SOME (entry_blocks,functions) ==>
    (!bb. MEM bb entry_blocks ==> MEM bb blocks) /\
    (!func bb. MEM func functions /\ MEM bb func.fn_blocks ==> MEM bb blocks)
Proof
  Induct >- simp[package_internal_blocks_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[package_internal_blocks_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  drule split_blocks_at_partition >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  gvs[mk_internal_function_metadata, MEM_APPEND] >> metis_tac[]
QED

Theorem place_abi_encode_exit_mem[local]:
  MEM bb (place_abi_encode_exit blocks labels) <=> MEM bb blocks
Proof
  PairCases_on `labels` >> simp[place_abi_encode_exit_def] >>
  BasicProvers.every_case_tac >> simp[] >>
  imp_res_tac split_blocks_at_partition >> gvs[MEM_APPEND] >> metis_tac[]
QED

Theorem order_abi_encode_blocks_mem:
  MEM bb (order_abi_encode_blocks blocks) <=> MEM bb blocks
Proof
  `!scan acc. MEM bb (FOLDL
      (\placed block. case abi_encode_exit_placement block of
                         NONE => placed | SOME p => place_abi_encode_exit placed p)
      acc scan) <=> MEM bb acc` suffices_by simp[order_abi_encode_blocks_def] >>
  Induct >> simp[] >> rw[] >>
  Cases_on `abi_encode_exit_placement h` >> simp[place_abi_encode_exit_mem]
QED

Theorem place_abi_encode_exit_entry[local]:
  (place_abi_encode_exit blocks labels = [] <=> blocks = []) /\
  HD (place_abi_encode_exit blocks labels) = HD blocks /\
  (!bb. MEM bb (TL (place_abi_encode_exit blocks labels)) <=> MEM bb (TL blocks))
Proof
  PairCases_on `labels` >> simp[place_abi_encode_exit_def] >>
  BasicProvers.every_case_tac >> simp[] >>
  imp_res_tac split_blocks_at_partition >>
  rename1 `blocks = prefix ++ body_bb::rest` >>
  Cases_on `prefix` >> gvs[MEM_APPEND] >> metis_tac[]
QED

Theorem place_abi_encode_exit_perm[local]:
  PERM (place_abi_encode_exit blocks labels) blocks
Proof
  PairCases_on `labels` >> simp[place_abi_encode_exit_def] >>
  BasicProvers.every_case_tac >> simp[] >>
  imp_res_tac split_blocks_at_partition >> gvs[] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, PERM_APPEND_IFF] >>
  simp[PERM_CONS_EQ_APPEND] >>
  rename1 `split_blocks_at _ (nested ++ _::_) = _` >>
  qexistsl_tac [`nested`, `[]`] >> simp[]
QED

Theorem order_abi_encode_blocks_perm:
  !blocks. PERM (order_abi_encode_blocks blocks) blocks
Proof
  `!scan acc. PERM (FOLDL
      (\placed block. case abi_encode_exit_placement block of
                         NONE => placed | SOME p => place_abi_encode_exit placed p)
      acc scan) acc` suffices_by simp[order_abi_encode_blocks_def] >>
  Induct >> simp[] >> rpt gen_tac >> Cases_on `abi_encode_exit_placement h` >> simp[] >>
  metis_tac[PERM_TRANS, place_abi_encode_exit_perm]
QED

Theorem order_abi_encode_blocks_entry:
  !blocks.
    (order_abi_encode_blocks blocks = [] <=> blocks = []) /\
    HD (order_abi_encode_blocks blocks) = HD blocks /\
    (!bb. MEM bb (TL (order_abi_encode_blocks blocks)) <=> MEM bb (TL blocks))
Proof
  `!scan blocks.
      let moved = FOLDL
        (\placed bb. case abi_encode_exit_placement bb of
                        NONE => placed | SOME pair => place_abi_encode_exit placed pair)
        blocks scan in
      (moved = [] <=> blocks = []) /\ HD moved = HD blocks /\
      (!bb. MEM bb (TL moved) <=> MEM bb (TL blocks))`
    suffices_by simp[order_abi_encode_blocks_def] >>
  simp[LET_THM] >> Induct >> simp[] >> gen_tac >>
  Cases_on `abi_encode_exit_placement h` >> simp[place_abi_encode_exit_entry]
QED

Theorem order_abi_encode_blocks_fn_insts_mem:
  MEM inst (fn_insts (func with fn_blocks := order_abi_encode_blocks func.fn_blocks)) <=>
  MEM inst (fn_insts func)
Proof
  simp[fn_insts_def, MEM_fn_insts_blocks_iff, order_abi_encode_blocks_mem]
QED

Theorem extract_context_with_internals_every:
  extract_context_with_internals entry internals st = SOME (ctx,data) /\
  EVERY P (state_insts st) ==>
  EVERY (\func. EVERY P (fn_insts func)) ctx.ctx_functions
Proof
  simp[extract_context_with_internals_def, GSYM all_blocks_def,
       AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule package_internal_blocks_subset >> strip_tac >>
  gvs[mk_venom_context_def, fn_insts_def, mk_raw_function_def,
      EVERY_MEM, MEM_fn_insts_blocks_iff, state_insts_def, MEM_FLAT,
      MEM_MAP] >> rpt strip_tac >> gvs[order_abi_encode_blocks_mem] >> metis_tac[]
QED

Theorem extract_context_with_internals_inst_subset:
  extract_context_with_internals entry internals st = SOME (ctx,data) /\
  lookup_function name ctx.ctx_functions = SOME func ==>
  !i. MEM i (fn_insts func) ==> MEM i (state_insts st)
Proof
  strip_tac >>
  `EVERY (\i. MEM i (state_insts st)) (state_insts st)` by simp[EVERY_MEM] >>
  drule_all extract_context_with_internals_every >>
  drule lookup_function_MEM >> simp[EVERY_MEM] >> metis_tac[]
QED

Theorem initial_compile_state_insts:
  state_insts (initial_compile_state entry) = []
Proof
  simp[initial_compile_state_def, state_insts_def, all_blocks_def]
QED

Theorem every_state_insts_initial:
  EVERY P (state_insts (initial_compile_state entry))
Proof
  simp[initial_compile_state_insts]
QED
