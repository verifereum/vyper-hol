Theory createWindowArrayTrial
Ancestors
  createWindowTrial createWindowLocalReads createWindowStraightTrial compileVyper alist integer_word
  venomExecSemantics venomExecProofs venomInst venomState venomEffects ptrDiscipline
  valueEncodingProps bodyPtrDefs unitMemInv unitTransformDefs memLocDefs
  codegenRel contextCodegenRel fragExecMem rich_list pred_set finite_map words
  arithmetic memoryValueDefs valueEncodingDefs ptrDisciplineEmptyTaint loweringStateRelDefs valueEncoding
  bodyPtrBopInMemoryContents vyperState compileEnv stateRelProj exprLoweringProps
Libs finite_mapLib computeLib intReduce

val () = computeLib.upd_compset finite_mapLib.add_finite_map_compset
val () = computeLib.upd_compset intReduce.add_int_compset
val () = computeLib.upd_compset (computeLib.add_thms
  [fmap_to_alist_FEMPTY, i2w_pos])

val uint_ty = ``BaseT (UintT 256)``
val array_ty = ``ArrayT ^uint_ty (Dynamic 4)``
val args = ``[("t",BaseT AddressT); ("a",^array_ty); ("i",^uint_ty)]``
val stmts = ``
  [Assign (BaseTarget (TopLevelNameTarget (NONE,"last")))
    (Call (BaseT AddressT) (CreateTarget CreateMinimalProxy F F [])
      [Name (BaseT AddressT) "t"; Literal ^uint_ty (IntL 0)] NONE);
   Assign (BaseTarget (TopLevelNameTarget (NONE,"value")))
    (Subscript ^uint_ty (Name ^array_ty "a") (Name ^uint_ty "i"))]``
val witness = ``[VariableDecl Private Storage "last" (BaseT AddressT) (SOME 0);
  VariableDecl Private Storage "value" ^uint_ty (SOME 1);
  FunctionDecl External Nonpayable F F "f" ^args [] NoneT ^stmts]``

val package = ``package_external_fn ^witness T (K global_nonreentrant_slot)
  (Nonpayable, F, F, "f", ^args, ([]:expr list), NoneT, ^stmts)``
val state = ``SND (compile_external_fn_bodies [^package] (initial_compile_state "__entry"))``
val blocks = ``REVERSE ((^state).cs_blocks) ++
  [<|bb_label := (^state).cs_current_bb; bb_instructions := (^state).cs_current_insts|>]``

Definition array_trial_suffix_def:
  array_trial_suffix =
    [mk_inst 43 CREATE [Lit 0w; Var "%27"; Lit 54w] ["%31"];
     mk_inst 44 SSTORE [Lit 0w; Var "%31"] [];
     mk_inst 45 MLOAD [Var "%23"] ["%32"];
     mk_inst 46 MLOAD [Var "%10"] ["%33"];
     mk_inst 47 LT [Var "%32"; Var "%33"] ["%34"];
     mk_inst 48 ISZERO [Var "%34"] ["%35"];
     mk_inst 49 OR [Lit 0w; Var "%35"] ["%36"];
     mk_inst 50 ISZERO [Var "%36"] ["%37"];
     mk_inst 51 ASSERT [Var "%37"] [];
     mk_inst 52 ADD [Var "%10"; Lit 32w] ["%38"];
     mk_inst 53 MUL [Var "%32"; Lit 32w] ["%39"];
     mk_inst 54 ADD [Var "%38"; Var "%39"] ["%40"];
     mk_inst 55 MLOAD [Var "%40"] ["%41"];
     mk_inst 56 SSTORE [Lit 1w; Var "%41"] [];
     mk_inst 57 STOP [] []]
End

Definition array_trial_block_def:
  array_trial_block = EL 1 ^blocks
End

Theorem array_trial_lowered_suffix:
  DROP 43 array_trial_block.bb_instructions = array_trial_suffix
Proof
  rewrite_tac[array_trial_block_def] >> EVAL_TAC
QED

val window_opcode_ss =
  [mk_inst_def, sole_successor_def, is_terminator_def, is_pseudo_def,
   window_dependent_def, window_write_effects_def, inst_uses_def,
   operand_vars_def, operand_var_def, read_effects_def, write_effects_def,
   all_effects_def, empty_effects_def, INSERT_UNION, INSERT_DIFF,
   DISJOINT_INSERT, IN_DIFF]

val window_exec_ss =
  [step_inst_base_opcode_eqs, mk_inst_def, exec_pure1_def, exec_pure2_def,
   exec_read1_def, GSYM mem_word_at_eq_mload, bool_to_word_eq_0w,
   eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]

val window_ghost_ss =
  [step_prov_def, set_prov_def, out_prov_def, first_prov_def, op_prov_def,
   step_taint_def, mem_taint_def, step_writes_def, source_memory_write_ranges_def,
   range_bytes_def, new_site_bytes_unchanged, written_taint_def, out_taint_def,
   store_taint_def, adopt_reset_def, imm_taint_def,
   set_var_taint_def, op_taint_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT,
   lookup_var_def, update_var_def, IN_COMPL,
   mk_inst_def, eval_operand_def]

val window_row_ss =
  [raw_mem_ok_def, ptr_state_ok_def, inst_mem_ok_in_fn_def,
   inst_mem_below_frontiers_def, dalloca_no_wrap_def, access_ok_def,
   taint_ok_def, source_memory_read_ranges_def, source_memory_write_ranges_def,
   mem_read_ops_def, mem_write_ops_def, op_prov_def, mk_inst_def,
   eval_operand_def, lookup_var_def]

val window_step =
  match_mp_tac straight_window_independent_step >>
  conj_tac >- simp (NoAsms :: window_opcode_ss)

val window_pure_row =
  BETA_TAC >> irule straight_window_pure_row >>
  simp (window_ghost_ss @ [FDOM_DRESTRICT, IN_INTER, source_memory_read_ranges_def])

val window_pure_step = window_step >> conj_tac >- window_pure_row

Triviality array_trial_address:
  val_wf (ArrayTV et (Dynamic n)) (ArrayV (DynArrayV xs)) /\
  memory_value_rel (ArrayTV et (Dynamic n)) (ArrayV (DynArrayV xs))
    (w2n a) s.vs_memory /\
  w2n idx < w2n (mem_word_at (w2n a) s.vs_memory) /\
  w2n a + 32 + 32 * n <= limit /\ limit < dimword (:256) ==>
  w2n a <= w2n (a + 32w + idx * 32w : 256 word) /\
  w2n (a + 32w + idx * 32w : 256 word) + 32 <= limit
Proof
  strip_tac >> drule_all create_window_array_element_address >> decide_tac
QED

Triviality array_trial_straight:
  DROP s.vs_inst_idx bb.bb_instructions = array_trial_suffix /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  lookup_var "%10" s = SOME a /\ lookup_var "%23" s = SOME i /\
  FLOOKUP G0 "%10" = SOME (base_a, sz_a) /\
  FLOOKUP G0 "%23" = SOME (base_i, sz_i) /\
  base_a <= w2n a /\ w2n a + 160 <= base_a + sz_a /\
  base_i <= w2n i /\ w2n i + 32 <= base_i + sz_i /\
  op_taint tn0 (Var "%10") = {} /\ op_taint tn0 (Var "%23") = {} /\
  mem_word_taint tn0.t_mem (w2n a) = {} /\
  mem_word_taint tn0.t_mem (w2n i) = {} /\
  w2n a + 160 <= s.vs_alloca_next /\ w2n i + 32 <= s.vs_alloca_next /\
  s.vs_alloca_next < dimword (:256) /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
  val_wf (ArrayTV (BaseTV (UintT 256)) (Dynamic 4)) (ArrayV (DynArrayV xs)) /\
  memory_value_rel (ArrayTV (BaseTV (UintT 256)) (Dynamic 4)) (ArrayV (DynArrayV xs))
    (w2n a) s.vs_memory ==>
  straight_window_started
    (\G tn fn x w. raw_mem_ok ctx fn x w /\ ptr_state_ok lo G tn fn x w)
    func PG (s with vs_gas_readings := rs) G0 tn0
Proof
  strip_tac >>
  fs[op_taint_def] >>
  simp[straight_window_started_def] >>
  rpt strip_tac >> gvs[] >>
  drule straight_window_instruction >> strip_tac >>
  gvs[array_trial_suffix_def] >>
  qpat_x_assum `lookup_var "%10" s = _` (assume_tac o REWRITE_RULE [lookup_var_def]) >>
  qpat_x_assum `lookup_var "%23" s = _` (assume_tac o REWRITE_RULE [lookup_var_def]) >>
  qabbrev_tac `idx = mem_word_at (w2n i) s.vs_memory` >>
  qabbrev_tac `len = mem_word_at (w2n a) s.vs_memory` >>
  match_mp_tac straight_window_skip_step >>
  conj_tac >- simp (NoAsms :: window_opcode_ss) >>
  simp (Once straight_window_def :: window_opcode_ss) >>
  conj_tac
  >- (simp (window_row_ss @ window_ghost_ss) >> decide_tac) >>
  simp window_exec_ss >>
  simp window_ghost_ss >>
  simp (Once straight_window_def :: window_opcode_ss) >>
  conj_tac
  >- (simp (window_row_ss @ window_ghost_ss) >> decide_tac) >>
  simp window_exec_ss >>
  simp window_ghost_ss >>
  window_pure_step >> (* LT *)
  simp (WORD_OR_CLAUSES :: window_exec_ss) >>
  simp window_ghost_ss >>
  window_pure_step >> (* ISZERO *)
  simp (WORD_OR_CLAUSES :: window_exec_ss) >>
  simp window_ghost_ss >>
  window_pure_step >> (* OR *)
  simp (WORD_OR_CLAUSES :: window_exec_ss) >>
  simp window_ghost_ss >>
  window_pure_step >> (* ISZERO *)
  simp (WORD_OR_CLAUSES :: window_exec_ss) >>
  simp window_ghost_ss >>
  window_pure_step >> (* ASSERT *)
  simp (WORD_OR_CLAUSES :: window_exec_ss) >>
  simp window_ghost_ss >>
  (* A cursor after ASSERT carries the successful bounds check. *)
  Cases_on `w2n idx < w2n len` >> simp[] >>
  simp window_ghost_ss >>
  window_pure_step >> (* ADD *)
  simp (WORD_OR_CLAUSES :: window_exec_ss) >>
  simp window_ghost_ss >>
  window_pure_step >> (* MUL *)
  simp (WORD_OR_CLAUSES :: window_exec_ss) >>
  simp window_ghost_ss >>
  window_pure_step >> (* ADD *)
  simp (WORD_OR_CLAUSES :: window_exec_ss) >>
  simp window_ghost_ss >>
  (* The element stays within the source reservation and the original site. *)
  `w2n a + 160 < dimword (:256)` by decide_tac >>
  `w2n a <= w2n (a + 32w + idx * 32w) /\
   w2n (a + 32w + idx * 32w) + 32 <= w2n a + 160` by
    (irule array_trial_address >> simp[] >>
     qexistsl_tac [`BaseTV (UintT 256)`, `4`, `s`, `xs`] >>
     simp[Abbr `len`]) >>
  window_step >>
  conj_tac
  >- (BETA_TAC >>
      irule (Q.INST [`p` |-> `"%40"`, `addr` |-> `a + 32w + idx * 32w`]
        create_window_covered_word) >>
      simp (ptr_covers_def :: window_ghost_ss) >>
      qexistsl_tac [`a`, `idx`] >> simp[] >> decide_tac) >>
  simp (NoAsms :: window_exec_ss) >>
  match_mp_tac straight_window_skip_step >>
  conj_tac >- simp (NoAsms :: window_opcode_ss) >>
  match_mp_tac straight_window_stop >>
  simp (NoAsms :: window_opcode_ss)
QED

Triviality array_trial_window_from_locals:
  DROP s.vs_inst_idx bb.bb_instructions = array_trial_suffix /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  local_ptrs_rel func cenv es.scopes s /\ ghost_inv_at D lo d cenv cx es G0 tn0 s /\
  lookup_scopes "a" es.scopes = SOME array_entry /\
  lookup_scopes "i" es.scopes = SOME index_entry /\
  FLOOKUP cenv.ce_vars "a" = SOME (PtrVar (Var "%10") cap_a) /\
  FLOOKUP cenv.ce_vars "i" = SOME (PtrVar (Var "%23") cap_i) /\
  array_entry.type = ArrayTV (BaseTV (UintT 256)) (Dynamic 4) /\
  array_entry.value = ArrayV (DynArrayV xs) /\
  index_entry.type = BaseTV (UintT 256) /\ index_entry.value = IntV ix /\
  s.vs_alloca_next < dimword (:256) /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp ==>
  !rs. create_window_ok
    (\G tn fn x w. raw_mem_ok ctx fn x w /\
                   (ptr_state_ok lo G tn fn x w \/ decode_stop G tn fn w))
    (\G tn fn w. ~decode_stop G tn fn w) func PG G0 tn0 (s with vs_gas_readings := rs)
Proof
  strip_tac >> gen_tac >>
  Q.SUBGOAL_THEN
    `create_window_ok
        (\G tn fn x w. raw_mem_ok ctx fn x w /\ ptr_state_ok lo G tn fn x w)
        (\G tn fn w. ~decode_stop G tn fn w)
        func PG G0 tn0 (s with vs_gas_readings := rs)` mp_tac
  >- (irule straight_window_at_cursor >>
      drule_all_then strip_assume_tac
        (Q.INST [`name` |-> `"a"`] create_window_local_resources) >>
      drule_all_then strip_assume_tac
        (Q.INST [`name` |-> `"i"`] create_window_local_resources) >>
      rename1 `lookup_var "%10" s = SOME a` >>
      rename1 `lookup_var "%23" s = SOME i` >>
      `160 <= cap_a /\ 32 <= cap_i` by gvs[type_memory_size_def] >>
      `mem_word_taint tn0.t_mem (w2n a) = {}` by
        (irule dynarray_memory_header_clean >> metis_tac[]) >>
      `mem_word_taint tn0.t_mem (w2n i) = {}` by
        (irule robust_scalar_memory_word_clean >> metis_tac[]) >>
      gvs[ptr_covers_def] >>
      irule array_trial_straight >>
      simp[] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS, arithmeticTheory.LESS_EQ_MONO_ADD_EQ]) >>
  simp[create_window_ok_def] >> metis_tac[]
QED

Theorem array_trial_compiled_window:
  s.vs_inst_idx = 43 /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME array_trial_block /\
  stmt_state_rel H ctx func cenv cx es s /\ ghost_inv_at D lo d cenv cx es G0 tn0 s /\
  lookup_scopes "a" es.scopes = SOME array_entry /\
  lookup_scopes "i" es.scopes = SOME index_entry /\
  FLOOKUP cenv.ce_vars "a" = SOME (PtrVar (Var "%10") cap_a) /\
  FLOOKUP cenv.ce_vars "i" = SOME (PtrVar (Var "%23") cap_i) /\
  array_entry.type = ArrayTV (BaseTV (UintT 256)) (Dynamic 4) /\
  array_entry.value = ArrayV (DynArrayV xs) /\
  index_entry.type = BaseTV (UintT 256) /\ index_entry.value = IntV ix /\
  w2n s.vs_initial_fmp <= w2n s.vs_fmp ==>
  !rs. create_window_ok
    (\G tn fn x w. raw_mem_ok ctx fn x w /\
                   (ptr_state_ok lo G tn fn x w \/ decode_stop G tn fn w))
    (\G tn fn w. ~decode_stop G tn fn w) func PG G0 tn0 (s with vs_gas_readings := rs)
Proof
  strip_tac >>
  drule stmt_state_rel_alloca_room >> strip_tac >>
  drule alloca_room_next_lt >> strip_tac >>
  drule stmt_state_rel_local_ptrs_alloca >> strip_tac >>
  qpat_assum `lookup_block _ _ = SOME _`
    (mp_then Any mp_tac array_trial_window_from_locals) >>
  simp[array_trial_lowered_suffix] >> metis_tac[]
QED
