Theory o2DecodeMemoryWitness
Ancestors
  decodeMemoryRow o2DecodeAnchor contextRawReachable contextCodegenRel simplifyCfgDefs
  decodeAbortDefs ptrDiscipline unitMemInv unitTransformDefs unitShapeDefs
  venomExecSemantics venomInst venomState venomWf
  dftFinitePacketReachability dftGasFromListTraceDefs
  arithmetic list rich_list finite_map pair words relation byte vfmTypes

Definition e1_fn_def:
  e1_fn after_cse =
    mk_raw_function "main"
      [<| bb_label := "main"; bb_instructions :=
          [mk_inst 0 CALLDATALOAD [Lit 0w] ["a"];
           mk_inst 1 MUL [Var "a"; Var "a"] ["s"];
           mk_inst 2 CALLDATALOAD [Lit 32w] ["c"];
           mk_inst 3 JNZ [Var "c"; Label "b"; Label "other"] []] |>;
       <| bb_label := "b"; bb_instructions :=
          [mk_inst 4 ADD [Var "a"; Lit 1000000w] ["q"];
           mk_inst 5 MLOAD [Var "q"] ["r"]] ++
          (if after_cse then [mk_inst 6 ASSIGN [Var "s"] ["x"]] else []) ++
          [mk_inst 7 LT [Var "r"; Var (if after_cse then "x" else "s")] ["g"];
           mk_inst 8 ASSERT [Var "g"] [];
           mk_inst 9 MSTORE [Lit 0w; Var "s"] [];
           mk_inst 10 STOP [] []] |>;
       <| bb_label := "other"; bb_instructions :=
          [mk_inst 11 MSTORE [Lit 0w; Var "s"] []; mk_inst 12 STOP [] []] |>]
End

Definition e2_fn_def:
  e2_fn after_cse =
    mk_raw_function "main"
      [<| bb_label := "main"; bb_instructions :=
          [mk_inst 0 CALLDATALOAD [Lit 0w] ["a"];
           mk_inst 1 ISZERO [Var "a"] ["f"];
           mk_inst 2 ASSERT [Var "f"] [];
           mk_inst 3 CALLDATALOAD [Lit 32w] ["c"];
           mk_inst 4 JNZ [Var "c"; Label "b"; Label "other"] []] |>;
       <| bb_label := "b"; bb_instructions :=
          (if after_cse then [mk_inst 5 NOP [] []] else []) ++
          [mk_inst 6 MLOAD [Lit 1000000w] ["r"];
           mk_inst 7 XOR [Var "f"; Lit 1w] ["z"];
           mk_inst 8 MUL [Var "r"; Var "z"] ["g"];
           mk_inst 9 ASSERT [Var "g"] [];
           mk_inst 10 STOP [] []] |>;
       <| bb_label := "other"; bb_instructions := [mk_inst 11 STOP [] []] |>]
End

Triviality is_fn_path_snoc:
  !pre. is_fn_path fn (pre ++ [l]) <=>
    is_fn_path fn pre /\ (pre <> [] ==> fn_cfg_edge fn (LAST pre) l)
Proof
  Induct >> simp[is_fn_path_def] >>
  Cases_on `pre` >> fs[is_fn_path_def, CONJ_ASSOC]
QED

Triviality short_path_to_b:
  fn_entry_label func = SOME "main" /\
  (!x y. fn_cfg_edge func x y <=> x = "main" /\ (y = "b" \/ y = "other")) ==>
  (decode_entry_path_to func pre "b" <=> pre = ["main"])
Proof
  strip_tac >> eq_tac
  >- (Cases_on `pre` using SNOC_CASES >>
      gvs[decode_entry_path_to_def, is_fn_path_snoc, SNOC_APPEND,
          HD_APPEND, is_fn_path_def] >>
      rename1 `_ ==> xs = []` >>
      Cases_on `xs` >>
      fs[is_fn_path_snoc, is_fn_path_def]) >>
  simp[decode_entry_path_to_def, is_fn_path_def]
QED

Triviality e1_e2_path_to_b:
  (decode_entry_path_to (e1_fn phase) pre "b" <=> pre = ["main"]) /\
  (decode_entry_path_to (e2_fn phase) pre "b" <=> pre = ["main"])
Proof
  Cases_on `phase` >> rpt conj_tac >> irule short_path_to_b >>
  SIMP_TAC (srw_ss() ++ DNF_ss)
    [e1_fn_def, e2_fn_def, mk_raw_function_def, fn_entry_label_def,
     entry_block_def, fn_cfg_edge_def, bb_succs_def, mk_inst_def,
     get_successors_def, get_label_def, is_terminator_def, nub_def] >>
  metis_tac[]
QED

Triviality writes_between_slice:
  writes_between code v lo hi <=>
  MEM v (FLAT (MAP (\i. i.inst_outputs) (TAKE (hi - lo) (DROP lo code))))
Proof
  simp[writes_between_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  simp[MEM_EL, PULL_EXISTS] >>
  eq_tac >> rpt strip_tac
  >- (qexists_tac `i - lo` >>
      `i - lo + lo = i /\ i - lo < hi - lo /\
       i - lo < LENGTH code - lo` by decide_tac >>
      simp[LENGTH_TAKE_EQ, LENGTH_DROP, EL_TAKE, EL_DROP] >>
      qexists_tac `n` >> simp[]) >>
  rename1 `j < LENGTH (TAKE _ _)` >>
  `j < hi - lo /\ j + lo < LENGTH code` by
    (fs[LENGTH_TAKE_EQ, LENGTH_DROP, AllCaseEqs()] >> decide_tac) >>
  qexists_tac `j + lo` >> fs[EL_TAKE, EL_DROP] >>
  metis_tac[]
QED

Triviality e1_window:
  lookup_block "b" (e1_fn phase).fn_blocks = SOME bb ==>
  o2_read_window_anchored (e1_fn phase) bb 1 (if phase then 4 else 3)
Proof
  strip_tac >>
  `bb.bb_label = "b"` by metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  Cases_on `phase` >>
  simp[o2_read_window_anchored_def, e1_e2_path_to_b] >>
  gvs[decode_path_prefix_def, FRONT_DEF,
       decode_path_inst_def, e1_fn_def, mk_raw_function_def, lookup_block_def,
       mk_inst_def, FIND_def, INDEX_FIND_def, decode_path_window_def] >>
  rpt strip_tac >>
  `(p:num) = 5 \/ p = 6 \/ p = 7` by decide_tac >>
  gvs[pure_decode_opcode_def, operand_only_opcode_def, writes_between_slice] >>
  irule decode_path_anchored_before_pure >> qexists_tac `1` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def, writes_between_slice] >>
  irule decode_path_anchored_before_read >> qexists_tac `0` >>
  simp[o2_anchor_read_opcode_def, decode_read_writers_pinned_def, writes_between_slice]
QED

Triviality e2_window:
  lookup_block "b" (e2_fn phase).fn_blocks = SOME bb ==>
  o2_read_window_anchored (e2_fn phase) bb (if phase then 1 else 0)
    (if phase then 4 else 3)
Proof
  strip_tac >>
  `bb.bb_label = "b"` by metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  Cases_on `phase` >>
  simp[o2_read_window_anchored_def, e1_e2_path_to_b] >>
  gvs[decode_path_prefix_def, FRONT_DEF,
       decode_path_inst_def, e2_fn_def, mk_raw_function_def, lookup_block_def,
       mk_inst_def, FIND_def, INDEX_FIND_def, decode_path_window_def] >>
  rpt strip_tac >>
  `(p:num) = 5 \/ p = 6 \/ p = 7 \/ p = 8` by decide_tac >>
  gvs[pure_decode_opcode_def, operand_only_opcode_def, writes_between_slice] >>
  irule decode_path_anchored_before_use >> simp[] >> qexistsl_tac [`2`, `2`] >>
  simp[writes_between_slice, RTC_REFL]
QED

Definition decode_witness_entry_def:
  decode_witness_entry =
    init_venom_state "main" with <|
      vs_call_ctx := empty_call_context with cc_calldata :=
        word_to_bytes (0w:256 word) T ++ word_to_bytes (1w:256 word) T;
      vs_initial_fmp := 1000064w;
      vs_fmp := 1000064w;
      vs_call_entry_fmp := 1000064w |>
End

Definition e1_read_state_def:
  e1_read_state = decode_witness_entry with <|
    vs_current_bb := "b"; vs_prev_bb := SOME "main"; vs_inst_idx := 1;
    vs_vars := FEMPTY |+ ("a",0w) |+ ("s",0w) |+ ("c",1w) |+ ("q",1000000w) |>
End

Definition e2_read_state_def:
  e2_read_state phase = decode_witness_entry with <|
    vs_current_bb := "b"; vs_prev_bb := SOME "main";
    vs_inst_idx := if phase then 1 else 0;
    vs_vars := FEMPTY |+ ("a",0w) |+ ("f",1w) |+ ("c",1w) |>
End

val fixture_defs =
  [e1_fn_def, e2_fn_def, mk_raw_function_def, mk_venom_context_def,
   mk_inst_def, lookup_block_def, FIND_def, INDEX_FIND_def,
   get_instruction_def, e1_read_state_def, e2_read_state_def,
   decode_witness_entry_def, init_venom_state_def]

val fixture_opcodes =
  [``MLOAD``, ``ASSIGN``, ``LT``, ``XOR``, ``MUL``, ``ADD``,
   ``CALLDATALOAD``, ``ISZERO``, ``ASSERT``, ``JNZ``, ``NOP``]

val step_eqs =
  CONJUNCTS step_inst_base_opcode_eqs
  |> List.filter (fn th =>
       let val op_term = rhs (fst (dest_imp (snd (strip_forall (concl th)))))
       in List.exists (aconv op_term) fixture_opcodes end)

val run_defs =
  step_eqs @
  [exec_read1_def, exec_pure2_def, exec_pure1_def,
   eval_operand_def, decode_fault_at_def, pure_decode_run_def,
   pure_decode_opcode_def, operand_only_opcode_def, bool_to_word_def,
   WORD_XOR_CLAUSES, WORD_MULT_CLAUSES,
   update_var_def, lookup_var_def, FLOOKUP_UPDATE]

Triviality e1_e2_no_retpc:
  ~retpc_var (e1_fn phase) v /\ ~retpc_var (e2_fn phase) v
Proof
  Cases_on `phase` >> simp[retpc_var_def] >> rpt conj_tac >>
  irule (SPEC_ALL copy_phi_var_no_seed |> Q.SPEC `v` o UNDISCH |> DISCH_ALL) >>
  simp[fn_insts_def, fn_insts_blocks_def, e1_fn_def, e2_fn_def,
       mk_raw_function_def, mk_inst_def] >> rpt strip_tac >> gvs[]
QED

val choose_window_end =
  qpat_assum `o2_read_window_anchored _ _ _ _`
    (exists_tac o rand o concl)

Triviality e1_stop_clean:
  (!v. op_taint tn (Var v) = {}) ==>
  decode_stop_with o2_read_window_anchored FEMPTY tn
    (e1_fn phase) e1_read_state
Proof
  strip_tac >> mp_tac (Q.GEN `bb` e1_window) >>
  simp[decode_stop_with_def, in_decode_abort_prefix_with_def,
       decode_prefix_reloc_ok_with_def, decode_abort_prefix_at_with_def,
       e1_e2_no_retpc, reloc_var_val_def] >>
  Cases_on `phase` >>
  simp fixture_defs >> rpt strip_tac >> gvs[] >>
  choose_window_end >>
  simp run_defs >>
  qpat_x_assum `!v. lookup_var v t = _`
    (fn th => MAP_EVERY (fn key => mp_tac (Q.SPEC key th)) [`"q"`, `"s"`]) >>
  simp[lookup_var_def, FLOOKUP_UPDATE, reloc_var_val_def] >>
  rpt strip_tac >> fs run_defs
QED

Triviality e2_stop_clean:
  (!v. op_taint tn (Var v) = {}) ==>
  decode_stop_with o2_read_window_anchored FEMPTY tn
    (e2_fn phase) (e2_read_state phase)
Proof
  strip_tac >> mp_tac (Q.GEN `bb` e2_window) >>
  simp[decode_stop_with_def, in_decode_abort_prefix_with_def,
       decode_prefix_reloc_ok_with_def, decode_abort_prefix_at_with_def,
       e1_e2_no_retpc, reloc_var_val_def] >>
  Cases_on `phase` >>
  simp fixture_defs >> rpt strip_tac >> gvs[] >>
  choose_window_end >>
  simp run_defs >>
  qpat_x_assum `!v. lookup_var v t = _` (qspec_then `"f"` mp_tac) >>
  simp[lookup_var_def, FLOOKUP_UPDATE, reloc_var_val_def] >>
  rpt strip_tac >> fs run_defs
QED

Triviality e1_stop:
  decode_stop_with o2_read_window_anchored FEMPTY entry_taint
    (e1_fn phase) e1_read_state
Proof
  irule e1_stop_clean >> simp[entry_taint_def, op_taint_def]
QED

Triviality e2_stop:
  decode_stop_with o2_read_window_anchored FEMPTY entry_taint
    (e2_fn phase) (e2_read_state phase)
Proof
  irule e2_stop_clean >> simp[entry_taint_def, op_taint_def]
QED

Definition e1_read_def:
  e1_read = mk_inst 5 MLOAD [Var "q"] ["r"]
End

Definition e2_read_def:
  e2_read = mk_inst 6 MLOAD [Lit 1000000w] ["r"]
End

Triviality read_state_memory:
  active_inst fn inst s /\ MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\
  decode_stop_with anchor G tn fn s /\
  s.vs_alloca_next < dimword (:256) /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp ==>
  raw_mem_ok_with anchor C fn inst s
Proof
  strip_tac >>
  `decode_read_at_with anchor fn inst s` by
    (fs[decode_read_at_with_def, decode_stop_with_def,
        in_decode_abort_prefix_with_def, active_inst_def, get_instruction_def] >>
     metis_tac[optionTheory.SOME_11]) >>
  fs[raw_mem_ok_with_def, inst_mem_ok_in_fn_with_def, dalloca_no_wrap_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem e1_read_memory_row:
  raw_mem_ok_with o2_read_window_anchored
    (mk_venom_context [e1_fn phase] (SOME "main"))
    (e1_fn phase) e1_read e1_read_state /\
  decode_stop_with o2_read_window_anchored FEMPTY entry_taint
    (e1_fn phase) e1_read_state
Proof
  Cases_on `phase` >>
  (simp[e1_stop] >>
   irule read_state_memory >> rpt conj_tac
   >~ [`?G tn. decode_stop_with _ G tn _ _`]
   >- (qexistsl_tac [`FEMPTY`, `entry_taint`] >> simp[e1_stop]) >>
   SIMP_TAC (srw_ss() ++ DNF_ss) (active_inst_def :: e1_read_def :: fixture_defs))
QED

Theorem e2_read_memory_row:
  raw_mem_ok_with o2_read_window_anchored
    (mk_venom_context [e2_fn phase] (SOME "main"))
    (e2_fn phase) e2_read (e2_read_state phase) /\
  decode_stop_with o2_read_window_anchored FEMPTY entry_taint
    (e2_fn phase) (e2_read_state phase)
Proof
  Cases_on `phase` >>
  (simp[e2_stop] >>
   irule read_state_memory >> rpt conj_tac
   >~ [`?G tn. decode_stop_with _ G tn _ _`]
   >- (qexistsl_tac [`FEMPTY`, `entry_taint`] >> simp[e2_stop]) >>
   SIMP_TAC (srw_ss() ++ DNF_ss) (active_inst_def :: e2_read_def :: fixture_defs))
QED

Triviality decode_witness_calldata_words:
  !x y:256 word.
    word_of_bytes T (0w:256 word)
      (TAKE 32 ((word_to_bytes x T ++ word_to_bytes y T) ++ REPLICATE 32 0w)) = x /\
    word_of_bytes T (0w:256 word)
      (TAKE 32 (DROP 32 (word_to_bytes x T ++ word_to_bytes y T) ++ REPLICATE 32 0w)) = y
Proof
  simp[TAKE_APPEND, DROP_APPEND, TAKE_LENGTH_ID_rwt, DROP_LENGTH_NIL_rwt,
       LENGTH_word_to_bytes,
       word_to_bytes_word_of_bytes_256]
QED

Triviality e1_e2_visit:
  MEM (([],2,5), e1_fn phase, e1_read, e1_read_state)
    (trace_blocks [] 0 2 (mk_venom_context [e1_fn phase] (SOME "main"))
      (e1_fn phase) decode_witness_entry) /\
  MEM (([],2,6), e2_fn phase, e2_read, e2_read_state phase)
    (trace_blocks [] 0 2 (mk_venom_context [e2_fn phase] (SOME "main"))
      (e2_fn phase) decode_witness_entry)
Proof
  Cases_on `phase` >> rpt conj_tac >>
  simp (fixture_defs @
    [Once trace_defs, eval_phis_def, phi_prefix_length_def, MEM_APPEND]) >>
  disj2_tac >>
  NTAC 5 (simp (Once exec_block_def :: decode_witness_calldata_words ::
    (step_eqs @ [get_instruction_def, step_inst_non_invoke, is_terminator_def,
      exec_read1_def, exec_pure1_def, exec_pure2_def, eval_operand_def,
      lookup_var_def, update_var_def, FLOOKUP_UPDATE, bool_to_word_def,
      dimword_def, fcpLib.INDEX_CONV ``dimindex (:256)``,
      WORD_MULT_CLAUSES, jump_to_def]))) >>
  simp (fixture_defs @
    [Once trace_defs, eval_phis_def, phi_prefix_length_def, MEM_APPEND]) >>
  NTAC 2 (simp (Once trace_defs :: trace_step_noninvoke ::
    (run_defs @ [get_instruction_def, step_inst_non_invoke, is_terminator_def,
      e1_read_def, e2_read_def, mk_inst_def, WORD_ADD_0])))
QED

val entry_defs =
  [lookup_function_def, fn_entry_label_def, entry_block_def, mk_raw_function_def,
   mk_venom_context_def, e1_fn_def, e2_fn_def, decode_witness_entry_def,
   init_venom_state_def, FIND_def, INDEX_FIND_def]

Theorem e1_e2_reachable:
  raw_reachable decode_witness_entry (mk_venom_context [e1_fn phase] (SOME "main"))
    (e1_fn phase) e1_read e1_read_state /\
  raw_reachable decode_witness_entry (mk_venom_context [e2_fn phase] (SOME "main"))
    (e2_fn phase) e2_read (e2_read_state phase)
Proof
  conj_tac
  >- (irule dft_packet_trace_raw_reachable >> simp entry_defs >>
      qexistsl_tac [`2`, `([],2,5)`] >>
      ACCEPT_TAC (CONJUNCT1 (SIMP_RULE (srw_ss()) entry_defs e1_e2_visit))) >>
  irule dft_packet_trace_raw_reachable >> simp entry_defs >>
  qexistsl_tac [`2`, `([],2,6)`] >>
  ACCEPT_TAC (CONJUNCT2 (SIMP_RULE (srw_ss()) entry_defs e1_e2_visit))
QED

Theorem e1_e2_read_pointer_row:
  (!v. op_taint tn (Var v) = {}) ==>
  (ptr_state_ok 0 FEMPTY tn (e1_fn phase) e1_read e1_read_state \/
   decode_stop_with o2_read_window_anchored FEMPTY tn
     (e1_fn phase) e1_read_state) /\
  allocas_from 0 e1_read_state /\
  allocas_below_fmp e1_read_state /\
  (ptr_state_ok 0 FEMPTY tn (e2_fn phase) e2_read (e2_read_state phase) \/
   decode_stop_with o2_read_window_anchored FEMPTY tn
     (e2_fn phase) (e2_read_state phase)) /\
  allocas_from 0 (e2_read_state phase) /\
  allocas_below_fmp (e2_read_state phase)
Proof
  strip_tac >> drule e1_stop_clean >> drule e2_stop_clean >>
  simp (allocas_from_def :: allocas_below_fmp_def :: fixture_defs)
QED

Theorem e1_e2_read_exceeds_frontiers:
  ~inst_mem_below_frontiers e1_read e1_read_state /\
  ~inst_mem_below_frontiers e2_read (e2_read_state phase)
Proof
  simp[inst_mem_below_frontiers_def, e1_read_def, e2_read_def, mk_inst_def,
       source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def] >>
  simp[e1_read_state_def, e2_read_state_def, decode_witness_entry_def,
       init_venom_state_def, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
       dimword_def, fcpLib.INDEX_CONV ``dimindex (:256)``]
QED

Triviality not_anchored_before_unseen:
  k < p /\
  (!i. i <= k ==> ~MEM (Var v) (EL i insts).inst_operands /\
                  ~MEM v (EL i insts).inst_outputs) ==>
  ~anchored_before insts k p v
Proof
  strip_tac >> ONCE_REWRITE_TAC[anchored_before_cases] >> rpt strip_tac >>
  fs[MIN_DEF] >> metis_tac[LESS_EQ_TRANS, LESS_IMP_LESS_OR_EQ]
QED

Triviality o1_window_needs_seen_operand:
  MEM (Var v) (EL (SUC k) insts).inst_operands /\
  (!i. i <= k ==> ~MEM (Var v) (EL i insts).inst_operands /\
                  ~MEM v (EL i insts).inst_outputs) ==>
  ~read_window_anchored insts k m
Proof
  rpt strip_tac >> fs[read_window_anchored_def] >>
  `SUC k <= m` by decide_tac >>
  `~anchored_before insts k (SUC k) v` by
    (irule not_anchored_before_unseen >> simp[]) >>
  first_x_assum (qspec_then `SUC k` mp_tac) >> simp[] >>
  disj2_tac >> qexists_tac `v` >> simp[] >> qx_gen_tac `i` >>
  `i = k \/ ~(k <= i) \/ ~(i < SUC k)` by decide_tac >> gvs[] >>
  metis_tac[LESS_EQ_REFL]
QED

(* The per-block O1 anchor rejects both read windows, in both forms. *)
Theorem e1_e2_o1_anchor_fails:
  lookup_block "b" (e1_fn phase).fn_blocks = SOME bb1 /\
  lookup_block "b" (e2_fn phase).fn_blocks = SOME bb2 ==>
  ~read_window_anchored bb1.bb_instructions 1 m /\
  ~read_window_anchored bb2.bb_instructions (if phase then 1 else 0) m
Proof
  Cases_on `phase` >>
  simp[e1_fn_def, e2_fn_def, mk_raw_function_def, lookup_block_def,
       FIND_def, INDEX_FIND_def] >>
  strip_tac >> gvs[] >> rpt conj_tac >>
  irule o1_window_needs_seen_operand
  >~ [`XOR`] >- (qexists_tac `"f"` >> simp[mk_inst_def] >> rpt strip_tac >>
                 `i = 0 \/ i = 1` by decide_tac >> gvs[mk_inst_def])
  >~ [`XOR`] >- (qexists_tac `"f"` >> simp[mk_inst_def] >> rpt strip_tac >>
                 `i = 0` by decide_tac >> gvs[mk_inst_def]) >>
  qexists_tac `"s"` >> simp[mk_inst_def] >> rpt strip_tac >>
  `i = 0 \/ i = 1` by decide_tac >> gvs[mk_inst_def]
QED
