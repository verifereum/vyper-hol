Theory dftDecodeAbortTrial
Ancestors
  decodeAbortDefs dftDefs dftScheduleOrder dftStructural dftTopoSort dftWf
  finite_map list passSharedDefs rich_list venomEffects venomExecSemantics venomInst
  sorting venomState venomWf words
Libs
  stepInstBaseLib

Definition dft_sstore_witness_def:
  dft_sstore_witness = <| bb_label := "w";
    bb_instructions :=
      [mk_inst 0 MLOAD [Var "p"] ["x"];
       mk_inst 1 SSTORE [Lit 0w; Var "x"] [];
       mk_inst 2 LT [Var "x"; Var "n"] ["ok"];
       mk_inst 3 ASSERT [Var "ok"] [];
       mk_inst 4 STOP [] []] |>
End

Definition dft_gas_witness_def:
  dft_gas_witness = <| bb_label := "w";
    bb_instructions :=
      [mk_inst 0 GAS [] ["g"];
       mk_inst 1 MLOAD [Var "p"] ["x"];
       mk_inst 2 LT [Var "x"; Var "g"] ["ok"];
       mk_inst 3 ASSERT [Var "ok"] [];
       mk_inst 4 STOP [] []] |>
End

Definition dft_decode_bound_witness_def:
  dft_decode_bound_witness bound = <| bb_label := "w";
    bb_instructions :=
      [mk_inst 0 MLOAD [Var "p"] ["ofs"];
       bound;
       mk_inst 2 LT [Var "ofs"; Var "bound"] ["ok"];
       mk_inst 3 ASSERT [Var "ok"] [];
       mk_inst 4 ADD [Var "p"; Var "ofs"] ["addr"];
       mk_inst 5 MLOAD [Var "addr"] ["len"];
       mk_inst 6 STOP [] []] |>
End

Definition dft_ext_return_witness_def:
  dft_ext_return_witness =
    dft_decode_bound_witness (mk_inst 1 RETURNDATASIZE [] ["bound"])
End

Definition dft_builtin_witness_def:
  dft_builtin_witness =
    dft_decode_bound_witness (mk_inst 1 SUB [Var "end"; Var "p"] ["bound"])
End

Triviality witness_opcodes:
  decode_prefix_opcode MLOAD /\ decode_prefix_opcode SSTORE /\
  decode_prefix_opcode LT /\ decode_prefix_opcode ASSERT /\
  ~decode_prefix_opcode STOP /\
  ~operand_only_opcode MLOAD /\ operand_only_opcode LT
Proof
  EVAL_TAC
QED

Triviality clamp_suffix:
  decode_abort_run
    [mk_inst 2 LT [Var "x"; Var "n"] ["ok"];
     mk_inst 3 ASSERT [Var "ok"] []; mk_inst 4 STOP [] []] s <=>
  ?x n. lookup_var "x" s = SOME x /\ lookup_var "n" s = SOME n /\
        w2n n <= w2n x
Proof
  Cases_on `lookup_var "x" s` >> Cases_on `lookup_var "n" s` >>
  simp[decode_abort_run_def, decode_fault_at_def, witness_opcodes,
       mk_inst_def, stepInstBaseLib.simp_opcode_clause ``LT``,
       stepInstBaseLib.simp_opcode_clause ``ASSERT``,
       exec_pure2_def, eval_operand_def, lookup_var_def, update_var_def,
       FLOOKUP_UPDATE, bool_to_word_def] >>
  gvs[lookup_var_def] >>
  rename1 `bool_to_word (w2n a < w2n b) = 0w` >>
  Cases_on `w2n a < w2n b` >> simp[bool_to_word_def] >> decide_tac
QED

Triviality clamp_after_load:
  decode_abort_run
    [mk_inst 1 SSTORE [Lit 0w; Var "x"] [];
     mk_inst 2 LT [Var "x"; Var "n"] ["ok"];
     mk_inst 3 ASSERT [Var "ok"] []; mk_inst 4 STOP [] []] s <=>
  ~s.vs_call_ctx.cc_static /\
  ?x n. lookup_var "x" s = SOME x /\ lookup_var "n" s = SOME n /\
        w2n n <= w2n x
Proof
  Cases_on `lookup_var "x" s` >> Cases_on `s.vs_call_ctx.cc_static` >>
  simp[Once decode_abort_run_def, decode_fault_at_def, witness_opcodes,
       mk_inst_def, stepInstBaseLib.simp_opcode_clause ``SSTORE``,
       eval_operands_def, eval_operand_def, exec_write2_def] >>
  simp[GSYM mk_inst_def, clamp_suffix, lookup_var_def, sstore_def] >>
  gvs[lookup_var_def]
QED

Triviality sstore_witness_run:
  decode_abort_run dft_sstore_witness.bb_instructions s <=>
  IS_SOME (lookup_var "p" s) /\ ~s.vs_call_ctx.cc_static /\
  !x:bytes32. ?n. lookup_var "n" s = SOME n /\ w2n n <= w2n x
Proof
  Cases_on `lookup_var "p" s` >>
  simp[dft_sstore_witness_def, Once decode_abort_run_def, decode_fault_at_def,
       witness_opcodes, mk_inst_def, stepInstBaseLib.simp_opcode_clause ``MLOAD``,
       eval_operand_def, exec_read1_def] >>
  simp[GSYM mk_inst_def, clamp_after_load, lookup_var_def, update_var_def,
       FLOOKUP_UPDATE, optionTheory.IS_SOME_EXISTS, FORALL_AND_THM]
QED

Theorem dft_block_decode_abort_clamp:
  (!s. lookup_var "n" s = SOME 0w /\ IS_SOME (lookup_var "p" s) /\
       ~s.vs_call_ctx.cc_static ==>
       decode_abort_run dft_sstore_witness.bb_instructions s) /\
  (!s. lookup_var "n" s = SOME (-1w) /\ lookup_var "p" s <> NONE ==>
       ~decode_abort_run dft_sstore_witness.bb_instructions s)
Proof
  simp[sstore_witness_run] >> rpt strip_tac >>
  disj2_tac >> qexists_tac `0w` >> simp[arithmeticTheory.LESS_EQ_0]
QED

Triviality witness_data_deps:
  ~is_terminator inst.inst_opcode ==>
  inst_data_deps bi order inst = inst_data_deps bi [] inst
Proof
  simp[inst_data_deps_def]
QED

Triviality witness_deps:
  ~is_terminator inst.inst_opcode ==>
  inst_all_deps bi order eda inst = inst_all_deps bi [] eda inst
Proof
  simp[inst_all_deps_def, witness_data_deps]
QED

Triviality witness_stop_dep_outputs:
  FLOOKUP eda id = SOME [] /\
  MEM d (inst_all_deps bi order eda (mk_inst id STOP [] [])) ==>
  d.inst_outputs <> []
Proof
  simp[inst_all_deps_def, mk_inst_def, MEM_nub_first] >>
  strip_tac >> gvs[] >> metis_tac[inst_data_deps_has_outputs]
QED

Triviality sstore_stop_no_store_dep:
  ~MEM 1 (MAP (\d. d.inst_id)
    (inst_all_deps dft_sstore_witness.bb_instructions order
      (dft_eda dft_sstore_witness.bb_instructions) (mk_inst 4 STOP [] [])))
Proof
  simp[MEM_MAP] >> rpt strip_tac >>
  qabbrev_tac `bi = dft_sstore_witness.bb_instructions` >>
  `FLOOKUP (dft_eda bi) 4 = SOME []` by (unabbrev_all_tac >> EVAL_TAC) >>
  `MEM d bi` by metis_tac[inst_all_deps_mem, dft_eda_wf] >>
  `d.inst_outputs <> []` by metis_tac[witness_stop_dep_outputs] >>
  gvs[Abbr`bi`, dft_sstore_witness_def, mk_inst_def]
QED

Triviality sstore_nonterminal_deps:
  inst_all_deps dft_sstore_witness.bb_instructions []
    (dft_eda dft_sstore_witness.bb_instructions)
    (mk_inst 0 MLOAD [Var "p"] ["x"]) = [] /\
  inst_all_deps dft_sstore_witness.bb_instructions []
    (dft_eda dft_sstore_witness.bb_instructions)
    (mk_inst 1 SSTORE [Lit 0w; Var "x"] []) = [mk_inst 0 MLOAD [Var "p"] ["x"]] /\
  inst_all_deps dft_sstore_witness.bb_instructions []
    (dft_eda dft_sstore_witness.bb_instructions)
    (mk_inst 2 LT [Var "x"; Var "n"] ["ok"]) = [mk_inst 0 MLOAD [Var "p"] ["x"]] /\
  inst_all_deps dft_sstore_witness.bb_instructions []
    (dft_eda dft_sstore_witness.bb_instructions)
    (mk_inst 3 ASSERT [Var "ok"] []) = [mk_inst 2 LT [Var "x"; Var "n"] ["ok"]]
Proof
  EVAL_TAC
QED

Triviality sstore_witness_entries:
  entry_instructions dft_sstore_witness.bb_instructions order
    (dft_eda dft_sstore_witness.bb_instructions) =
    [mk_inst 1 SSTORE [Lit 0w; Var "x"] [];
     mk_inst 3 ASSERT [Var "ok"] []; mk_inst 4 STOP [] []]
Proof
  simp[entry_instructions_def, dft_sstore_witness_def,
       mk_inst_def, is_pseudo_def, read_effects_def, write_effects_def,
       witness_deps, is_terminator_def,
       SIMP_RULE (srw_ss()) [dft_sstore_witness_def, mk_inst_def] sstore_nonterminal_deps] >>
  simp[GSYM mk_inst_def,
       SIMP_RULE (srw_ss()) [dft_sstore_witness_def] sstore_stop_no_store_dep]
QED

Triviality dfs_step_output_prefix:
  IS_PREFIX (dfs_step bi order eda om T st).ds_output st.ds_output
Proof
  Cases_on `st.ds_stack` >> simp[dfs_step_def] >>
  Cases_on `h` >> simp[dfs_step_def, IS_PREFIX_APPEND3] >>
  rw[]
QED

Triviality dfs_output_prefix:
  !fuel st. IS_PREFIX
    (FUNPOW (dfs_step bi order eda om T) fuel st).ds_output st.ds_output
Proof
  Induct >> simp[arithmeticTheory.FUNPOW_SUC] >>
  metis_tac[dfs_step_output_prefix, IS_PREFIX_TRANS]
QED

Triviality sstore_witness_dfs_prefix:
  (FUNPOW
    (dfs_step dft_sstore_witness.bb_instructions order
      (dft_eda dft_sstore_witness.bb_instructions)
      (build_offspring_map dft_sstore_witness.bb_instructions order) T)
    9
    <|ds_stack := MAP DfsProcess
        (entry_instructions dft_sstore_witness.bb_instructions order
          (dft_eda dft_sstore_witness.bb_instructions));
      ds_output := []; ds_visited := []|>).ds_output =
  TAKE 4 dft_sstore_witness.bb_instructions
Proof
  simp[sstore_witness_entries] >> EVAL_TAC
QED

Triviality gas_nonterminal_deps:
  inst_all_deps dft_gas_witness.bb_instructions []
    (dft_eda dft_gas_witness.bb_instructions) (mk_inst 0 GAS [] ["g"]) = [] /\
  inst_all_deps dft_gas_witness.bb_instructions []
    (dft_eda dft_gas_witness.bb_instructions)
    (mk_inst 1 MLOAD [Var "p"] ["x"]) = [] /\
  inst_all_deps dft_gas_witness.bb_instructions []
    (dft_eda dft_gas_witness.bb_instructions)
    (mk_inst 2 LT [Var "x"; Var "g"] ["ok"]) =
      [mk_inst 0 GAS [] ["g"]; mk_inst 1 MLOAD [Var "p"] ["x"]] /\
  inst_all_deps dft_gas_witness.bb_instructions []
    (dft_eda dft_gas_witness.bb_instructions)
    (mk_inst 3 ASSERT [Var "ok"] []) = [mk_inst 2 LT [Var "x"; Var "g"] ["ok"]]
Proof
  EVAL_TAC
QED

Triviality gas_witness_entries:
  entry_instructions dft_gas_witness.bb_instructions order
    (dft_eda dft_gas_witness.bb_instructions) =
    [mk_inst 3 ASSERT [Var "ok"] []; mk_inst 4 STOP [] []]
Proof
  simp[entry_instructions_def, dft_gas_witness_def,
       mk_inst_def, is_pseudo_def, read_effects_def, write_effects_def,
       witness_deps, is_terminator_def,
       SIMP_RULE (srw_ss()) [dft_gas_witness_def, mk_inst_def] gas_nonterminal_deps]
QED

Triviality gas_witness_dfs_prefix:
  (FUNPOW
    (dfs_step dft_gas_witness.bb_instructions order
      (dft_eda dft_gas_witness.bb_instructions)
      (build_offspring_map dft_gas_witness.bb_instructions order) T)
    8
    <|ds_stack := MAP DfsProcess
        (entry_instructions dft_gas_witness.bb_instructions order
          (dft_eda dft_gas_witness.bb_instructions));
      ds_output := []; ds_visited := []|>).ds_output =
  TAKE 4 dft_gas_witness.bb_instructions
Proof
  simp[gas_witness_entries] >> EVAL_TAC
QED

Triviality dft_checked_prefix:
  FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions = [] /\
  (LENGTH bb.bb_instructions + 1) * (LENGTH bb.bb_instructions + 1) = later + now /\
  (FUNPOW (dfs_step bb.bb_instructions order (dft_eda bb.bb_instructions)
         (build_offspring_map bb.bb_instructions order) T) now
    <|ds_stack := MAP DfsProcess
        (entry_instructions bb.bb_instructions order (dft_eda bb.bb_instructions));
      ds_output := []; ds_visited := []|>).ds_output = prefix ==>
  IS_PREFIX (dft_block order bb).bb_instructions prefix
Proof
  strip_tac >>
  simp[dft_block_def, schedule_from_entries_def, arithmeticTheory.FUNPOW_ADD] >>
  metis_tac[dfs_output_prefix]
QED

Triviality dft_unfiltered:
  FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions = [] ==>
  FILTER (\i. ~is_pseudo i.inst_opcode) (dft_block order bb).bb_instructions =
    (dft_block order bb).bb_instructions /\
  FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions = bb.bb_instructions
Proof
  strip_tac >>
  conj_tac
  >- metis_tac[dft_block_suffix_decomposition, APPEND_NIL] >>
  qpat_x_assum `FILTER _ _ = []` mp_tac >>
  simp[FILTER_EQ_NIL, FILTER_EQ_ID, EVERY_MEM]
QED

Triviality dft_finish_witness:
  bb_well_formed bb /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  non_pseudo_defs_before_uses bb.bb_instructions /\
  FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions = [] /\
  bb.bb_instructions = prefix ++ [mk_inst sid STOP [] []] /\
  IS_PREFIX (dft_block order bb).bb_instructions prefix ==>
  (dft_block order bb).bb_instructions = bb.bb_instructions
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all dft_block_suffix_structure >>
  disch_then (qspec_then `order` strip_assume_tac) >>
  drule dft_unfiltered >> disch_then (qspec_then `order` strip_assume_tac) >>
  qpat_x_assum `IS_PREFIX _ _` (strip_assume_tac o REWRITE_RULE [IS_PREFIX_APPEND]) >>
  gvs[PERM_APPEND_IFF, EVERY_MEM, MEM_APPEND] >>
  irule from_block_nonflippable_identity >> conj_tac >- EVAL_TAC >>
  conj_tac >- metis_tac[] >>
  qexists_tac `prefix ++ [mk_inst sid STOP [] []]` >>
  gvs[mk_inst_def] >> metis_tac[]
QED

Triviality indices_five:
  (n:num) < 5 <=> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4
Proof
  decide_tac
QED

fun witness_shape_tac indices =
  simp[bb_well_formed_def, non_pseudo_defs_before_uses_def,
       np_defs_before_uses_def, is_pseudo_def, is_terminator_def, mk_inst_def] >>
  rpt strip_tac >>
  gvs[indices] >>
  gvs[is_pseudo_def, is_terminator_def, producing_inst_def] >>
  FIRST (map (fn idx => qexists_tac idx >> EVAL_TAC >> NO_TAC)
             [`0`, `1`, `2`, `3`, `4`])

Triviality closure_witness_shape:
  MEM bb [dft_sstore_witness; dft_gas_witness] ==>
  bb_well_formed bb /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  non_pseudo_defs_before_uses bb.bb_instructions /\
  FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions = []
Proof
  simp[] >> strip_tac >> gvs[dft_sstore_witness_def, dft_gas_witness_def] >>
  witness_shape_tac indices_five
QED

Triviality closure_witness_prefix:
  MEM bb [dft_sstore_witness; dft_gas_witness] ==>
  IS_PREFIX (dft_block order bb).bb_instructions (TAKE 4 bb.bb_instructions)
Proof
  simp[] >> strip_tac >> gvs[] >> irule dft_checked_prefix >>
  simp[closure_witness_shape]
  >- (qexistsl [`27`, `9`] >> simp[sstore_witness_dfs_prefix] >> EVAL_TAC)
  >- (qexistsl [`28`, `8`] >> simp[gas_witness_dfs_prefix] >> EVAL_TAC)
QED

Triviality closure_witness_schedule:
  MEM bb [dft_sstore_witness; dft_gas_witness] ==>
  (dft_block order bb).bb_instructions = bb.bb_instructions
Proof
  strip_tac >> irule dft_finish_witness >>
  simp[closure_witness_shape] >>
  qexistsl [`TAKE 4 bb.bb_instructions`, `4`] >>
  simp[closure_witness_prefix] >>
  fs[] >> gvs[] >> EVAL_TAC
QED

Theorem dft_block_decode_abort_witness:
  (!order s. decode_abort_run dft_sstore_witness.bb_instructions s <=>
             decode_abort_run (dft_block order dft_sstore_witness).bb_instructions s) /\
  (!order s. decode_abort_run dft_gas_witness.bb_instructions s <=>
             decode_abort_run (dft_block order dft_gas_witness).bb_instructions s)
Proof
  simp[closure_witness_schedule]
QED

Theorem dft_block_effectless_root_positions:
  bb_well_formed bb /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  non_pseudo_defs_before_uses bb.bb_instructions /\
  MEM root bb.bb_instructions /\ MEM later bb.bb_instructions /\
  ~is_pseudo root.inst_opcode /\ ~is_pseudo later.inst_opcode /\
  ~is_flippable root.inst_opcode /\ ~is_flippable later.inst_opcode /\
  root.inst_outputs = [] /\ read_effects root.inst_opcode = empty_effects /\
  write_effects root.inst_opcode = empty_effects /\
  id_before (MAP (\i. i.inst_id) bb.bb_instructions) root.inst_id later.inst_id ==>
  ?i j. i < j /\ j < LENGTH (dft_block order bb).bb_instructions /\
    EL i (dft_block order bb).bb_instructions = root /\
    EL j (dft_block order bb).bb_instructions = later
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `sched =
    FILTER (\i. ~is_pseudo i.inst_opcode) (dft_block order bb).bb_instructions` >>
  `id_before (MAP (\i. i.inst_id) sched) root.inst_id later.inst_id` by
    metis_tac[dft_block_suffix_root_order, Abbr`sched`] >>
  `EVERY (from_block bb.bb_instructions) sched` by
    metis_tac[dft_block_suffix_structure, Abbr`sched`] >>
  qpat_x_assum `id_before (MAP _ sched) _ _` mp_tac >>
  simp[id_before_def, EL_MAP] >> strip_tac >>
  rename1 `j < LENGTH sched` >> rename1 `i < j` >>
  `i < LENGTH sched` by decide_tac >>
  `EL i sched = root /\ EL j sched = later` by
    (gvs[EL_MAP, EVERY_EL] >>
     conj_tac >> irule from_block_nonflippable_identity >> simp[] >>
     qexists_tac `bb.bb_instructions` >> simp[]) >>
  qabbrev_tac `pseudos = FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions` >>
  `(dft_block order bb).bb_instructions = pseudos ++ sched` by
    metis_tac[dft_block_suffix_decomposition, Abbr`pseudos`, Abbr`sched`] >>
  pop_assum SUBST1_TAC >>
  qexistsl [`LENGTH pseudos + i`, `LENGTH pseudos + j`] >>
  simp[EL_APPEND2]
QED

Triviality indices_seven:
  (n:num) < 7 <=> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6
Proof
  decide_tac
QED

Triviality bound_witness_shape:
  MEM bb [dft_ext_return_witness; dft_builtin_witness] ==>
  bb_well_formed bb /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  non_pseudo_defs_before_uses bb.bb_instructions
Proof
  simp[] >> disch_then (strip_assume_tac) >> gvs[]
  >- (pure_rewrite_tac[dft_ext_return_witness_def, dft_decode_bound_witness_def] >>
      witness_shape_tac indices_seven)
  >- (pure_rewrite_tac[dft_builtin_witness_def, dft_decode_bound_witness_def] >>
      witness_shape_tac indices_seven)
QED

Triviality bound_witness_members:
  MEM bb [dft_ext_return_witness; dft_builtin_witness] ==>
  MEM (mk_inst 3 ASSERT [Var "ok"] []) bb.bb_instructions /\
  MEM (mk_inst 5 MLOAD [Var "addr"] ["len"]) bb.bb_instructions /\
  id_before (MAP (\i. i.inst_id) bb.bb_instructions) 3 5
Proof
  simp[] >> strip_tac >>
  gvs[dft_ext_return_witness_def, dft_builtin_witness_def,
      dft_decode_bound_witness_def, mk_inst_def, id_before_cons]
QED

Theorem dft_block_bound_assert_before_length_load:
  !order bb.
    MEM bb [dft_ext_return_witness; dft_builtin_witness] ==>
    ?i j. i < j /\
      j < LENGTH (dft_block order bb).bb_instructions /\
      (EL i (dft_block order bb).bb_instructions).inst_opcode = ASSERT /\
      (EL i (dft_block order bb).bb_instructions).inst_operands = [Var "ok"] /\
      (EL j (dft_block order bb).bb_instructions).inst_opcode = MLOAD /\
      (EL j (dft_block order bb).bb_instructions).inst_outputs = ["len"]
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`bb`, `mk_inst 3 ASSERT [Var "ok"] []`,
                `mk_inst 5 MLOAD [Var "addr"] ["len"]`, `order`]
    mp_tac (GENL [``bb:basic_block``, ``root:instruction``,
                  ``later:instruction``, ``order:string list``]
              dft_block_effectless_root_positions) >>
  impl_tac
  >- (simp[bound_witness_shape, bound_witness_members] >>
      simp[mk_inst_def, is_pseudo_def, is_flippable_def, is_commutative_def,
           is_comparator_def, read_effects_def, write_effects_def] >>
      metis_tac[bound_witness_members]) >>
  strip_tac >> rename1 `i < j` >> qexistsl [`i`, `j`] >>
  simp[mk_inst_def]
QED
