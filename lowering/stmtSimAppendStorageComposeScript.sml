(* Source and code partitions for primitive storage Append composition. *)
Theory stmtSimAppendStorageCompose
Ancestors
  exprSimDefs exprSimProps exprSimStack loweringPosts stmtSimDefs stmtSimProps
  appendStorageRel stmtSimAppendStorage stmtSimAssignStorageFacts stmtSimForced fragExec gasOutcome gasStorage gasSummary gasSummaryCompose gasExemptCert gasContext stmtSimAssignStorage stmtSimAssignStorageCopy
  fragGasMode fragGasPath fragGasSeq fragGasSeqAbort list rich_list
  varsExt freshWrites stateFrame venomState finite_map 
  accountsRelProps vyperStorage vyperStorageBackend vyperValue vfmState
  vyperStorageTrace vyperStorageFootprint vyperFiniteStoragePreservation vyperStoragePlaceRegion exprOperandVar externalEntryShape loweringHalt context abiTupleProps
  placeStoreSlots placeStoreStorage stmtLoweringMono appendStorageAggregateRel localMemoryStorePath placeMemoryStaging exprSimAlloc exprSimOperands
  vyperInterpreter vyperState vyperExprNoControl stmtLowering exprLowering
  exprLoweringProps compileEnv loweringStateRelDefs emitHelper emitHelperProps venomInst venomExecSemantics
Libs
  monadsyntax

Theorem append_storage_word_code_parts:
  stmt_env cenv lctx ty (Append (TopLevelNameTarget nid) e) sa = (c,sf) /\
  FLOOKUP cenv.ce_module_vars nid =
    SOME (if tr then TransientLoc slot else StorageLoc slot) /\
  cenv.ce_module_var_type nid = SOME (ArrayT elem (Dynamic cap)) /\
  cenv.ce_hashmap_info nid = NONE /\
  cenv.ce_module_dynarray_capacity nid = cap /\
  is_word_type elem /\ type_memory_bytes cenv elem = 32 ==>
  c = cenv /\ ?sb op.
    lower_value compile_expr cenv elem e sa = (op,sb) /\
    compile_dynarray_append cenv (Lit slot) op 1 1 elem
      (lowered_value_type cenv e) cap T
      (if tr then LocTransient else LocStorage) sb = ((),sf)
Proof
  strip_tac >>
  drule_all compile_get_target_ptr_toplevel >> strip_tac >>
  qpat_x_assum `stmt_env _ _ _ _ _ = _` mp_tac >>
  Cases_on `tr` >>
  simp[stmt_env_def, declare_stmt_local_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, Once compile_stmt_def,
       compile_target_reference_def, compile_recheck_target_def, LET_THM] >>
  Cases_on `target_argument_overlap cenv.ce_modules (TopLevelNameTarget nid) e` >>
  simp[comp_return_def, compile_recheck_target_def, word_scale_def,
       elem_size_in_location_def, is_slot_addressed_def] >>
  Cases_on `lower_value compile_expr cenv elem e sa` >>
  rename1 `lower_value _ _ _ _ _ = (op,sb)` >> simp[] >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  rename1 `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = (u,_)` >>
  Cases_on `u` >> simp[]
QED

Theorem append_storage_copy_code_parts:
  stmt_env cenv lctx ty (Append (TopLevelNameTarget nid) e) sa = (c,sf) /\
  FLOOKUP cenv.ce_module_vars nid =
    SOME (if tr then TransientLoc slot else StorageLoc slot) /\
  cenv.ce_module_var_type nid = SOME (ArrayT elem (Dynamic cap)) /\
  cenv.ce_module_dynarray_capacity nid = cap /\
  cenv.ce_hashmap_info nid = NONE /\ ~is_word_type elem ==>
  c = cenv /\ ?sb raw tmp sc sd.
    lower_value compile_expr cenv elem e sa = (raw,sb) /\
    compile_alloc_buffer (type_memory_bytes cenv elem) sb = (tmp,sc) /\
    compile_store_memory cenv raw tmp.buf_operand elem
      (lowered_value_type cenv e) sc = ((),sd) /\
    compile_dynarray_append cenv (Lit slot) tmp.buf_operand 1
      ((type_memory_bytes cenv elem + 31) DIV 32) elem elem cap F
      (if tr then LocTransient else LocStorage) sd = ((),sf)
Proof
  strip_tac >>
  drule_all compile_get_target_ptr_toplevel >> strip_tac >>
  qpat_x_assum `stmt_env _ _ _ _ _ = _` mp_tac >>
  Cases_on `tr` >>
  simp[stmt_env_def, declare_stmt_local_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, Once compile_stmt_def,
       compile_target_reference_def, compile_recheck_target_def, LET_THM] >>
  Cases_on `target_argument_overlap cenv.ce_modules (TopLevelNameTarget nid) e` >>
  simp[comp_return_def, compile_recheck_target_def, word_scale_def,
       elem_size_in_location_def, is_slot_addressed_def] >>
  Cases_on `lower_value compile_expr cenv elem e sa` >>
  rename1 `lower_value _ _ _ _ _ = (raw,sb)` >> simp[] >>
  Cases_on `compile_alloc_buffer (type_memory_bytes cenv elem) sb` >>
  rename1 `compile_alloc_buffer _ _ = (tmp,sc)` >> simp[] >>
  Cases_on `compile_store_memory cenv raw tmp.buf_operand elem (lowered_value_type cenv e) sc` >>
  rename1 `compile_store_memory _ _ _ _ _ _ = (u,sd)` >>
  Cases_on `u` >> simp[] >> pairarg_tac >> simp[] >>
  strip_tac >> gvs[]
QED

Theorem append_storage_copy_suffix_parts:
  compile_dynarray_append cenv bop vop 1 stride dt st cap F
    (if tr then LocTransient else LocStorage) s0 = ((),s9) <=>
  ?lop valid dop off pop nop u s1 s2 s3 s4 s5 s6 s7 s8.
    emit_op (if tr then TLOAD else SLOAD) [bop] s0 = (lop,s1) /\
    emit_op LT [lop; Lit (n2w cap)] s1 = (valid,s2) /\
    emit_void ASSERT [valid] s2 = ((),s3) /\
    emit_op ADD [bop; Lit 1w] s3 = (dop,s4) /\
    emit_op MUL [lop; Lit (n2w stride)] s4 = (off,s5) /\
    emit_op ADD [dop; off] s5 = (pop,s6) /\
    compile_store_slots cenv vop pop dt tr s6 = ((),s7) /\
    emit_op ADD [lop; Lit 1w] s7 = (nop,s8) /\
    emit_void (if tr then TSTORE else SSTORE) [bop; nop] s8 = ((),s9)
Proof
  Cases_on `tr` >>
  simp[compile_dynarray_append_def, contextTheory.compile_ptr_load_def,
       contextTheory.compile_ptr_store_def, comp_ignore_bind_def, comp_bind_def,
       comp_return_def, emit_op_def, emit_void_def, emit_inst_def,
       fresh_var_def, fresh_id_def, emit_def] >>
  pairarg_tac >> simp[] >> eq_tac >> strip_tac >> gvs[] >>
  qpat_x_assum `(\(_0,cs'). _) _ = _` mp_tac >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem append_storage_copy_prefix_path:
  emit_op (if tr then TLOAD else SLOAD) [bop] s0 = (lop,s1) /\
  emit_op LT [lop; Lit (n2w cap)] s1 = (valid,s2) /\
  emit_void ASSERT [valid] s2 = ((),s3) /\
  emit_op ADD [bop; Lit 1w] s3 = (dop,s4) /\
  emit_op MUL [lop; Lit (n2w stride)] s4 = (off,s5) /\
  emit_op ADD [dop; off] s5 = (pop,s6) /\
  fn_has_code s0 s6 func /\ cap < dimword (:256) /\
  eval_operand bop s = SOME slot /\ eval_operand vop s = SOME b /\
  (!x. bop = Var x \/ vop = Var x ==> not_fresh_at s0 x) /\
  ~s.vs_halted /\ s.vs_current_bb = s0.cs_current_bb /\
  s.vs_inst_idx = LENGTH s0.cs_current_insts ==>
  let len = if tr then tload slot s else sload slot s in
  (!x. lop = Var x \/ pop = Var x ==> not_fresh_at s6 x) /\
  (if w2n len < cap then
    ?t. gas_marked_path F ctx func s 0 (OK t) /\
      ~t.vs_halted /\ t.vs_current_bb = s6.cs_current_bb /\
      t.vs_inst_idx = LENGTH s6.cs_current_insts /\
      eval_operand lop t = SOME len /\
      eval_operand pop t = SOME (slot + 1w + len * n2w stride) /\
      eval_operand vop t = SOME b /\ store_copy_normalize s t = s /\
      (!x. not_fresh_at s0 x ==> lookup_var x t = lookup_var x s)
   else ?t. gas_marked_path F ctx func s 0 (Abort Revert_abort t))
Proof
  strip_tac >>
  gvs[emit_op_def, emit_void_def, emit_inst_def, comp_bind_def,
      comp_ignore_bind_def, comp_return_def, fresh_var_def, fresh_id_def,
      emit_def] >>
  conj_tac >- (rw[not_fresh_at_def] >>
    goal_assum (drule_at Any) >> simp[]) >>
  qmatch_goalsub_abbrev_tac `w2n len < cap` >>
  qmatch_asmsub_abbrev_tac `fn_has_code s0 sf func` >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX (emitted_insts s0 sf) (DROP s.vs_inst_idx bb.bb_instructions)` by
    (gvs[fn_has_code_def, Abbr `sf`, IS_PREFIX_APPEND] >>
     qexists_tac `l` >>
     simp[emitted_insts_def] >>
     pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC,
                      rich_listTheory.DROP_LENGTH_APPEND] >> simp[]) >>
  qmatch_asmsub_abbrev_tac `isPREFIX code _` >>
  `code = emitted_insts s0 sf` by simp[Abbr `code`] >>
  qpat_x_assum `Abbrev (code = _)` kall_tac >>
  `code = [
    mk_inst s0.cs_next_id (if tr then TLOAD else SLOAD) [bop]
      [STRING #"%" (toString s0.cs_next_var)];
    mk_inst (s0.cs_next_id+1) LT
      [Var (STRING #"%" (toString s0.cs_next_var)); Lit (n2w cap)]
      [STRING #"%" (toString (s0.cs_next_var+1))];
    mk_inst (s0.cs_next_id+2) ASSERT
      [Var (STRING #"%" (toString (s0.cs_next_var+1)))] [];
    mk_inst (s0.cs_next_id+3) ADD [bop; Lit 1w]
      [STRING #"%" (toString (s0.cs_next_var+2))];
    mk_inst (s0.cs_next_id+4) MUL
      [Var (STRING #"%" (toString s0.cs_next_var)); Lit (n2w stride)]
      [STRING #"%" (toString (s0.cs_next_var+3))];
    mk_inst (s0.cs_next_id+5) ADD
      [Var (STRING #"%" (toString (s0.cs_next_var+2)));
       Var (STRING #"%" (toString (s0.cs_next_var+3)))]
      [STRING #"%" (toString (s0.cs_next_var+4))]]` by
    (simp[emitted_insts_def, Abbr `sf`] >>
     pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC,
                      rich_listTheory.DROP_LENGTH_APPEND] >> simp[]) >>
  `!n w u. s0.cs_next_var <= n ==>
    eval_operand bop (update_var (STRING #"%" (toString n)) w u) =
      eval_operand bop u /\
    eval_operand vop (update_var (STRING #"%" (toString n)) w u) =
      eval_operand vop u` by
    (rpt strip_tac >> irule exprSimWordBuiltinsTheory.eval_operand_update_not_fresh >>
     metis_tac[]) >>
  `?u. run_inst_seq code s =
    (if w2n len < cap then OK u else
      Abort Revert_abort (revert_state (set_returndata [] u))) /\
    (w2n len < cap ==>
      ~u.vs_halted /\ u.vs_current_bb = s.vs_current_bb /\
      eval_operand (Var (STRING #"%" (toString s0.cs_next_var))) u = SOME len /\
      eval_operand (Var (STRING #"%" (toString (s0.cs_next_var+4)))) u =
        SOME (slot+1w+len*n2w stride) /\
      eval_operand vop u = SOME b /\ store_copy_normalize s u = s /\
      (!x. not_fresh_at s0 x ==> lookup_var x u = lookup_var x s))` by
    (qpat_x_assum `code = [_;_;_;_;_;_]` SUBST1_TAC >>
     Cases_on `tr` >>
     simp[run_inst_seq_def, mk_inst_def, step_inst_base_opcode_eqs,
          exec_read1_def, exec_pure2_def, eval_operand_update_var,
          eval_operand_update_other, eval_operand_def, lookup_var_update_var,
          wordsTheory.w2n_n2w, bool_to_word_def, Abbr `len`] >>
     (IF_CASES_TAC >- (simp[lookup_var_update_var] >> metis_tac[]) >>
      simp[lookup_var_update_var] >>
      simp[update_var_def,
           stmtSimStoreCopyTheory.store_copy_normalize_def,
           venom_state_component_equality] >>
      rpt strip_tac >> fs[not_fresh_at_def] >> metis_tac[])) >>
  `EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE /\
     ~is_terminator i.inst_opcode) code /\
   LENGTH (FILTER (\i. i.inst_opcode = GAS) code) = 0 /\
   LENGTH code = 6` by
    (qpat_x_assum `code = [_;_;_;_;_;_]` SUBST1_TAC >>
     Cases_on `tr` >> simp[mk_inst_def, is_terminator_def]) >>
  IF_CASES_TAC >> fs[]
  >- (qspecl_then [`code`, `s`, `u`, `ctx`, `func`, `bb`]
        mp_tac tuple_run_inst_seq_gas_path >>
      impl_tac >- (fs[EVERY_MEM] >> metis_tac[]) >> strip_tac >>
      qexists_tac `u with vs_inst_idx := s.vs_inst_idx + 6` >>
      simp[gas_marked_path_def, eval_operand_def, lookup_var_def] >>
      fs[eval_operand_def, lookup_var_def] >> gvs[]) >>
  drule_at (Pat `run_inst_seq _ _ = Abort _ _`) run_inst_seq_abort_zero_path >>
  disch_then (qspecl_then [`ctx`, `func`, `bb`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem append_storage_copy_header_path:
  emit_op ADD [lop; Lit 1w] s7 = (nop,s8) /\
  emit_void (if tr then TSTORE else SSTORE) [bop;nop] s8 = ((),s9) /\
  fn_has_code s7 s9 func /\
  eval_operand bop s = SOME slot /\ eval_operand lop s = SOME len /\
  (!x. bop = Var x \/ lop = Var x ==> not_fresh_at s7 x) /\
  ~s.vs_halted /\ ~s.vs_call_ctx.cc_static /\
  s.vs_current_bb = s7.cs_current_bb /\
  s.vs_inst_idx = LENGTH s7.cs_current_insts ==>
  ?t. gas_marked_path F ctx func s 0 (OK t) /\
    ~t.vs_halted /\ t.vs_current_bb = s9.cs_current_bb /\
    t.vs_inst_idx = LENGTH s9.cs_current_insts /\
    (!x. not_fresh_at s7 x ==> lookup_var x t = lookup_var x s) /\
    store_copy_normalize s t =
      (if tr then tstore else sstore) slot (len+1w) s
Proof
  strip_tac >>
  gvs[emit_op_def, emit_void_def, emit_inst_def, comp_bind_def,
      comp_ignore_bind_def, comp_return_def, fresh_var_def, fresh_id_def,
      emit_def] >>
  qmatch_asmsub_abbrev_tac `fn_has_code s7 sf func` >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX (emitted_insts s7 sf) (DROP s.vs_inst_idx bb.bb_instructions)` by
    (gvs[fn_has_code_def, Abbr `sf`, IS_PREFIX_APPEND] >>
     qexists_tac `l` >> simp[emitted_insts_def] >>
     pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC,
                      rich_listTheory.DROP_LENGTH_APPEND] >> simp[]) >>
  qmatch_asmsub_abbrev_tac `isPREFIX code _` >>
  `code = [mk_inst s7.cs_next_id ADD [lop; Lit 1w]
       [STRING #"%" (toString s7.cs_next_var)];
     mk_inst (s7.cs_next_id+1) (if tr then TSTORE else SSTORE)
       [bop; Var (STRING #"%" (toString s7.cs_next_var))] []]` by
    (simp[Abbr `code`, emitted_insts_def, Abbr `sf`] >>
     pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC,
                      rich_listTheory.DROP_LENGTH_APPEND] >> simp[]) >>
  `!w u. eval_operand bop
       (update_var (STRING #"%" (toString s7.cs_next_var)) w u) =
       eval_operand bop u` by
    (rpt strip_tac >> irule
       (cj 1 exprSimWordBuiltinsTheory.eval_operand_update_not_fresh) >>
     qexists_tac `s7` >> simp[] >> metis_tac[]) >>
  `?u. run_inst_seq code s = OK u /\ ~u.vs_halted /\
     u.vs_current_bb = s.vs_current_bb /\
     (!x. not_fresh_at s7 x ==> lookup_var x u = lookup_var x s) /\
     store_copy_normalize s u =
       (if tr then tstore else sstore) slot (len+1w) s` by
    (qpat_x_assum `code = [_;_]` SUBST1_TAC >>
     Cases_on `tr` >>
     simp[run_inst_seq_def, mk_inst_def, step_inst_base_opcode_eqs,
          exec_pure2_def, exec_write2_def, eval_operand_def,
          eval_operand_update_var, lookup_var_update_var] >>
     `eval_operand bop
       (s with vs_vars := s.vs_vars |+
         (STRING #"%" (toString s7.cs_next_var), len+1w)) = SOME slot` by
       metis_tac[update_var_def] >>
     simp[update_var_def, FLOOKUP_UPDATE] >>
     simp[sstore_def, tstore_def, LET_THM, lookup_var_def,
          stmtSimStoreCopyTheory.store_copy_normalize_def,
          venom_state_component_equality] >>
     rpt strip_tac >> fs[not_fresh_at_def, FLOOKUP_UPDATE] >> metis_tac[]) >>
  `EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE /\
     ~is_terminator i.inst_opcode) code /\
   LENGTH (FILTER (\i. i.inst_opcode = GAS) code) = 0 /\
   LENGTH code = 2` by
    (qpat_x_assum `code = [_;_]` SUBST1_TAC >>
     Cases_on `tr` >> simp[mk_inst_def, is_terminator_def]) >>
  qspecl_then [`code`, `s`, `u`, `ctx`, `func`, `bb`]
    mp_tac tuple_run_inst_seq_gas_path >>
  impl_tac >- (fs[EVERY_MEM] >> metis_tac[]) >> strip_tac >>
  qexists_tac `u with vs_inst_idx := s.vs_inst_idx + 2` >>
  simp[gas_marked_path_def, lookup_var_def,
       stmtSimStoreCopyTheory.store_copy_normalize_def] >>
  gvs[stmtSimStoreCopyTheory.store_copy_normalize_def, lookup_var_def]
QED

Theorem append_copy_prefix_call_ctx[local]:
  !n. (store_copy_prefix loc b k s n).vs_call_ctx = s.vs_call_ctx /\
      (store_copy_prefix loc b k s n).vs_labels = s.vs_labels
Proof
  Induct >> fs[stmtSimStoreCopyTheory.store_copy_prefix_def,
    COUNT_LIST_SNOC, FOLDL_SNOC] >>
  Cases_on `loc = LocStorage` >> gvs[sstore_def, tstore_def, LET_THM]
QED

Theorem append_copy_normalize_store[local]:
  store_copy_normalize a ((if tr then tstore else sstore) k v c) =
  (if tr then tstore else sstore) k v (store_copy_normalize a c)
Proof
  Cases_on `tr` >>
  simp[stmtSimStoreCopyTheory.store_copy_normalize_def, sstore_def, tstore_def]
QED

Theorem append_copy_normalize_nest[local]:
  store_copy_normalize a (store_copy_normalize d c) = store_copy_normalize a c
Proof
  simp[stmtSimStoreCopyTheory.store_copy_normalize_def]
QED

Theorem append_storage_copy_suffix_path:
  compile_dynarray_append cenv bop vop 1 stride dt st cap F
    (if tr then LocTransient else LocStorage) sa = ((),sf) /\
  fn_has_code sa sf func /\ fn_inst_ids_distinct func /\
  cap < dimword (:256) /\ stride < dimword (:256) /\
  evaluate_type tenv dt = SOME tv /\ value_has_type tv v /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields tenv /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !tv.
      evaluate_type tenv fty = SOME tv ==> sz = type_memory_size tv) fields) /\
  val_in_memory tv v (w2n b) s.vs_memory /\ encode_value tv v = SOME writes /\
  w2n b + type_memory_size tv < dimword (:256) /\
  (w2n (if tr then tload slot s else sload slot s) < cap ==>
   w2n (slot+1w+(if tr then tload slot s else sload slot s)*n2w stride) +
     type_slot_size tv <= dimword (:256)) /\
  eval_operand bop s = SOME slot /\ eval_operand vop s = SOME b /\
  (!x. bop = Var x \/ vop = Var x ==> not_fresh_at sa x) /\
  ~s.vs_halted /\ ~s.vs_call_ctx.cc_static /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  let len = if tr then tload slot s else sload slot s in
  if w2n len < cap then
    ?t ks. gas_marked_path F ctx func s 0 (OK t) /\
      ~t.vs_halted /\ t.vs_current_bb = sf.cs_current_bb /\
      t.vs_inst_idx = LENGTH sf.cs_current_insts /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
      (!j. MEM j ks <=> MEM j (MAP FST writes)) /\
      store_copy_normalize s t =
        (if tr then tstore else sstore) slot (len+1w)
          (FOLDL (\q j. (if tr then tstore else sstore)
            (slot+1w+len*n2w stride+n2w j) (mload (w2n b+32*j) s) q) s ks)
  else ?t. gas_marked_path F ctx func s 0 (Abort Revert_abort t)
Proof
  simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  qpat_x_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = _`
    (strip_assume_tac o REWRITE_RULE [append_storage_copy_suffix_parts]) >>
  `ci_mono sa s1 /\ ci_mono s1 s2 /\ ci_mono s2 s3 /\
   ci_mono s3 s4 /\ ci_mono s4 s5 /\ ci_mono s5 s6 /\
   ci_mono s6 s7 /\ ci_mono s7 s8 /\ ci_mono s8 sf` by
    (metis_tac[ci_mono_emit_op, ci_mono_emit_void,
               ci_mono_compile_store_slots, pairTheory.SND]) >>
  `cs_extends sa s6 /\ cs_extends s6 s7 /\ cs_extends s7 sf /\
   sa.cs_next_var <= s6.cs_next_var /\ s6.cs_next_var <= s7.cs_next_var` by
    (fs[ci_mono_def] >> metis_tac[cs_extends_trans, arithmeticTheory.LESS_EQ_TRANS]) >>
  `fn_has_code sa s6 func /\ fn_has_code s6 s7 func /\ fn_has_code s7 sf func` by
    metis_tac[fn_has_code_split, cs_extends_trans] >>
  drule_all append_storage_copy_prefix_path >>
  simp_tac (srw_ss()) [LET_THM] >>
  disch_then (qspec_then `ctx` strip_assume_tac) >>
  qmatch_goalsub_abbrev_tac `w2n len < cap` >>
  reverse IF_CASES_TAC >- metis_tac[] >>
  fs[] >> rename1 `gas_marked_path F ctx func s 0 (OK pre)` >>
  `~pre.vs_call_ctx.cc_static` by
    (qpat_x_assum `store_copy_normalize s pre = s` mp_tac >>
     simp[stmtSimStoreCopyTheory.store_copy_normalize_def,
          venom_state_component_equality] >> metis_tac[]) >>
  `!x. vop = Var x \/ pop = Var x ==> not_fresh_at s6 x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `store_slots_entry cenv ctx dt tv v` by
    (irule store_slots_rank_entry >> metis_tac[]) >>
  `pre.vs_memory = s.vs_memory` by
    (qpat_x_assum `store_copy_normalize s pre = s` mp_tac >>
     simp[stmtSimStoreCopyTheory.store_copy_normalize_def,
          venom_state_component_equality] >> metis_tac[]) >>
  qpat_x_assum `store_slots_entry _ _ _ _ _` mp_tac >>
  simp_tac std_ss [store_slots_entry_def] >>
  disch_then (qspecl_then [`vop`, `pop`, `tr`, `s6`, `s7`, `func`,
    `pre`, `b`, `slot+1w+len*n2w stride`, `writes`] mp_tac) >>
  (impl_tac >- (simp[] >> metis_tac[])) >>
  disch_then (qx_choosel_then [`copied`, `ks`] strip_assume_tac) >>
  `copied.vs_call_ctx = pre.vs_call_ctx /\
   copied.vs_labels = pre.vs_labels` by
    (qpat_x_assum `store_copy_normalize pre copied = _` mp_tac >>
     simp[stmtSimStoreCopyTheory.store_copy_normalize_def,
          venom_state_component_equality, append_copy_prefix_call_ctx]) >>
  `!x. bop = Var x \/ lop = Var x ==> not_fresh_at s7 x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono,
              arithmeticTheory.LESS_EQ_TRANS] >>
  `pre.vs_labels = s.vs_labels` by
    (qpat_x_assum `store_copy_normalize s pre = s` mp_tac >>
     simp[stmtSimStoreCopyTheory.store_copy_normalize_def,
          venom_state_component_equality]) >>
  `!x. bop = Var x ==> not_fresh_at s6 x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `eval_operand bop copied = SOME slot /\ eval_operand lop copied = SOME len` by
    (Cases_on `bop` >> Cases_on `lop` >>
     gvs[eval_operand_def] >> metis_tac[]) >>
  `~copied.vs_call_ctx.cc_static` by metis_tac[] >>
  drule_all append_storage_copy_header_path >>
  disch_then (qspec_then `ctx` strip_assume_tac) >>
  rename1 `gas_marked_path F ctx func copied 0 (OK t)` >>
  `store_copy_normalize s copied =
    FOLDL (\q j. (if tr then tstore else sstore)
      (slot+1w+len*n2w stride+n2w j) (mload (w2n b+32*j) s) q) s ks` by
    (qpat_x_assum `store_copy_normalize pre copied = _`
       (mp_tac o AP_TERM ``store_copy_normalize s``) >>
     simp[append_copy_normalize_nest, placeStoreSlotsTheory.store_slots_normalize_fold, mload_def]) >>
  `store_copy_normalize s t =
    (if tr then tstore else sstore) slot (len+1w)
      (FOLDL (\q j. (if tr then tstore else sstore)
        (slot+1w+len*n2w stride+n2w j) (mload (w2n b+32*j) s) q) s ks)` by
    (qpat_x_assum `store_copy_normalize copied t = _`
       (mp_tac o AP_TERM ``store_copy_normalize s``) >>
     simp[append_copy_normalize_nest, append_copy_normalize_store]) >>
  qexistsl_tac [`t`, `ks`] >> simp[] >> conj_tac
  >- metis_tac[gas_marked_path_then, arithmeticTheory.ADD_0] >>
  metis_tac[freshWritesTheory.not_fresh_at_mono]
QED

Theorem append_storage_word_suffix_structure:
  compile_dynarray_append cenv bop vop 1 1 dt st cap T
    (if tr then LocTransient else LocStorage) sa = ((),sf) ==>
  same_blocks sa sf /\ inst_extends sa sf /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
              ~is_ext_call_op i.inst_opcode) (emitted_insts sa sf)
Proof
  Cases_on `tr` >>
  simp[compile_dynarray_append_def, contextTheory.compile_ptr_load_def,
       contextTheory.compile_ptr_store_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_op_def, emit_void_def, fresh_id_def, fresh_var_def,
       emit_def] >> strip_tac >> gvs[] >>
  simp[same_blocks_def, inst_extends_def, emitted_insts_def] >>
  pure_rewrite_tac [GSYM listTheory.APPEND_ASSOC,
                   rich_listTheory.DROP_LENGTH_APPEND] >>
  simp[mk_inst_def, is_terminator_def, is_ext_call_op_def]
QED

Theorem append_storage_word_code_frame:
  lower_value compile_expr cenv elem e sa = (op,sb) /\
  compile_dynarray_append cenv (Lit slot) op 1 1 elem
    (lowered_value_type cenv e) cap T
    (if tr then LocTransient else LocStorage) sb = ((),sf) /\
  fn_has_code sa sf func ==>
  cs_extends sa sb /\ cs_extends sb sf /\
  fn_has_code sa sb func /\ fn_has_code sb sf func
Proof
  strip_tac >>
  `cs_extends sa sb` by
    metis_tac[cj 2 exprLoweringPropsTheory.compile_expr_grows] >>
  drule append_storage_word_suffix_structure >> strip_tac >>
  `cs_extends sb sf` by
    (simp[cs_extends_def] >> qexists_tac `[]` >>
     gvs[same_blocks_def, inst_extends_def]) >>
  metis_tac[fn_has_code_split]
QED

Theorem stmt_state_rel_reserved_frame:
  stmt_state_rel H ctx func cenv cx es s /\ local_ptrs_reserved cenv sa /\
  state_frame t = state_frame s /\
  (!x w. not_fresh_at sa x /\ lookup_var x s = SOME w ==>
         lookup_var x t = SOME w) ==>
  stmt_state_rel H ctx func cenv cx es t
Proof
  strip_tac >> irule stmt_state_rel_operand_frame >>
  qexists_tac `drop_fresh sa s` >> conj_tac
  >- (Cases >> simp[eval_operand_def] >> rpt strip_tac >>
      fs[lookup_var_def, drop_fresh_def, FLOOKUP_DRESTRICT, IN_DEF] >>
      metis_tac[lookup_var_def]) >>
  conj_tac >- asm_simp_tac bool_ss [drop_fresh_def, state_frame_vars] >>
  metis_tac[stmt_state_rel_drop_fresh]
QED

Theorem append_storage_word_frame_fields[local]:
  state_frame u = state_frame
    (if tr then tstore slot h (tstore addr w s)
     else sstore slot h (sstore addr w s)) ==>
  u.vs_current_bb = s.vs_current_bb /\
  u.vs_halted = s.vs_halted /\ u.vs_allocas = s.vs_allocas
Proof
  Cases_on `tr` >>
  simp[state_frame_def, sstore_def, tstore_def, LET_THM,
       venom_state_component_equality]
QED

Theorem append_storage_word_suffix_open[local]:
  compile_dynarray_append cenv bop vop 1 1 dt vt cap T
    (if tr then LocTransient else LocStorage) sb = ((),sf) ==>
  ~block_is_terminated sf
Proof
  Cases_on `tr` >>
  simp[compile_dynarray_append_def, contextTheory.compile_ptr_load_def,
       contextTheory.compile_ptr_store_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_op_def, emit_void_def, fresh_id_def, fresh_var_def,
       emit_def] >> strip_tac >> gvs[] >>
  pure_rewrite_tac [GSYM listTheory.APPEND_ASSOC] >>
  Cases_on `sb.cs_current_insts` >>
  simp[block_is_terminated_def, mk_inst_def, is_terminator_def,
       listTheory.LAST_CONS_cond, rich_listTheory.LAST_APPEND_NOT_NIL]
QED

(* ===== Counted source action ===== *)

Theorem get_storage_gas_obs:
  get_storage cx (st with gas_obs := g) b = get_storage cx st b
Proof
  Cases_on `b` >> simp[get_storage_def]
QED

Theorem set_storage_gas_obs:
  set_storage cx (st with gas_obs := g) b x =
  set_storage cx st b x with gas_obs := g
Proof
  Cases_on `b` >> simp[set_storage_def]
QED

Theorem append_storage_place_not_halt:
  append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v st =
    (res, st') ==> res <> INR HaltException
Proof
  simp[Once append_place_def, get_storage_backend_eq, bind_def, LET_THM,
       ignore_bind_def, check_def, assert_def, return_def, raise_def,
       write_storage_slot_eq] >>
  rpt (BasicProvers.FULL_CASE_TAC >> gvs[return_def, raise_def])
QED

(* Appending to a storage array reads no gas. *)
Theorem append_storage_place_gas_obs:
  append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v st =
    (res, st') ==>
  append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v
    (st with gas_obs := g) = (res, st' with gas_obs := g)
Proof
  strip_tac >>
  qpat_x_assum `append_place _ _ _ _ = _` mp_tac >>
  simp[append_place_def, get_storage_backend_eq, bind_def, LET_THM,
       ignore_bind_def, check_def, assert_def, return_def, raise_def,
       write_storage_slot_eq, get_storage_gas_obs] >>
  rpt (BasicProvers.FULL_CASE_TAC >>
       gvs[get_storage_gas_obs, set_storage_gas_obs, raise_def,
           return_def])
QED

(* A storage root resolves to the same place from every state. *)
Theorem append_toplevel_place_any:
  eval_target_place cx (TopLevelNameTarget nid) es =
    (INL (StoragePlace tr slot tv),
     es with storage_trace := es.storage_trace ++ [StorageRoot tr offset tv]) ==>
  slot = n2w offset /\
  !st. eval_target_place cx (TopLevelNameTarget nid) st =
    (INL (StoragePlace tr slot tv),
     st with storage_trace := st.storage_trace ++ [StorageRoot tr offset tv])
Proof
  PairCases_on `nid` >>
  `!st. eval_target_place cx (TopLevelNameTarget (nid0,nid1)) st =
        bind (lookup_global cx nid0 nid1) get_place st` by
    (gen_tac >> simp[Once eval_target_place_eq, Once evaluate_def] >>
     simp[Once eval_base_place_eqs, Once evaluate_def, bind_def]) >>
  pop_assum (fn th => rewrite_tac[th]) >>
  Cases_on `get_module_code cx nid0` >>
  simp[bind_def, ignore_bind_def, lookup_global_def, record_storage_event_def,
       lift_option_type_def, return_def, raise_def, LET_THM] >>
  rename1 `find_var_decl_by_name nid1 ts` >>
  Cases_on `find_var_decl_by_name nid1 ts`
  >- (simp[get_immutables_def, get_address_immutables_def, bind_def,
           lift_option_type_def, return_def, raise_def] >>
      Cases_on `ALOOKUP es.immutables cx.txn.target` >>
      simp[return_def, raise_def] >>
      rename1 `get_source_immutables nid0 imms` >>
      Cases_on `FLOOKUP (get_source_immutables nid0 imms) nid1` >>
      simp[get_place_def, return_def, raise_def]) >>
  rename1 `find_var_decl_by_name nid1 ts = SOME decl` >> PairCases_on `decl` >> Cases_on `decl0` >>
  simp[] >>
  rename1 `lookup_var_slot_from_layout cx istr nid0 decl1` >>
  Cases_on `lookup_var_slot_from_layout cx istr nid0 decl1` >>
  simp[bind_def, get_place_def, return_def, raise_def] >>
  rename1 `evaluate_type (get_tenv cx) vty` >>
  Cases_on `evaluate_type (get_tenv cx) vty` >>
  simp[bind_def, get_place_def, record_storage_event_def, return_def, raise_def,
       evaluation_state_component_equality] >>
  rpt strip_tac >> gvs[]
QED

Theorem eval_append_storage_bind:
  (!st. eval_target_place cx (TopLevelNameTarget nid) st =
     (INL p, st with storage_trace := st.storage_trace ++ [observation])) ==>
  eval_stmt cx (Append (TopLevelNameTarget nid) e) =
    ignore_bind (record_storage_event observation)
      (bind (bind (eval_expr cx e) (read_result cx)) (append_place cx p))
Proof
  strip_tac >>
  `recheck_target_indices cx [] = return ()` by
    simp[FUN_EQ_THM, recheck_target_indices_def] >>
  PairCases_on `nid` >> simp[FUN_EQ_THM] >> gen_tac >>
  qpat_x_assum `!st. eval_target_place _ _ st = _` (qspec_then `x` mp_tac) >>
  simp[eval_target_place_eq, eval_base_place_eqs, Once evaluate_def,
       bind_def, ignore_bind_def, record_storage_event_def, return_def] >>
  rename1 `lookup_global cx src id x` >>
  Cases_on `lookup_global cx src id x` >> rename1 `_ = (raw,mid)` >>
  Cases_on `raw` >> simp[] >>
  rename1 `get_place v mid` >> Cases_on `v` >>
  simp[get_place_def, return_def, raise_def, recheck_target_indices_def] >>
  strip_tac >> gvs[] >>
  simp[Once evaluate_def, bind_def, get_place_def, return_def,
       recheck_target_indices_def, pairTheory.UNCURRY_VAR] >>
  rpt CASE_TAC >> simp[bind_def, return_def, recheck_target_indices_def]
QED

Theorem append_forced_admissible:
  eval_stmt cx (Append (TopLevelNameTarget nid) e) =
    ignore_bind (record_storage_event observation)
      (bind (bind (eval_expr cx e) (read_result cx)) (append_place cx p)) /\
  gas_admissible (eval_stmt cx (Append (TopLevelNameTarget nid) e))
    (stmt_res_ok lctx) es ==>
  gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok
    (es with storage_trace := es.storage_trace ++ [observation])
Proof
  strip_tac >> rw[gas_admissible_def] >>
  Cases_on `res` >- simp[expr_res_ok_def] >>
  rename1 `INR ex` >>
  `eval_stmt cx (Append (TopLevelNameTarget nid) e) (es with gas_obs := gs) =
     (INR ex, ee)` by
    fs[bind_def, ignore_bind_def, record_storage_event_def, return_def] >>
  `stmt_res_ok lctx (INR ex)` by metis_tac[gas_admissible_result] >>
  qpat_x_assum `bind _ _ _ = _` mp_tac >> simp[bind_def] >>
  Cases_on `eval_expr cx e (es with <|gas_obs := gs;
    storage_trace := es.storage_trace ++ [observation]|>)` >>
  rename1 `_ = (raw, est)` >> Cases_on `raw` >> simp[] >> strip_tac >>
  imp_res_tac read_result_no_control >>
  imp_res_tac (cj 1 eval_expr_no_control) >>
  gvs[no_control_exc_def, expr_res_ok_def, stmt_res_ok_def]
QED

(* ===== Counted target suffix ===== *)

Theorem storage_load_drop_fresh[local]:
  tload slot (drop_fresh sb s) = tload slot s /\
  sload slot (drop_fresh sb s) = sload slot s
Proof
  simp[drop_fresh_def, tload_def, sload_def,
       contract_transient_def, contract_storage_def]
QED

Theorem append_storage_word_suffix_no_gas[local]:
  compile_dynarray_append cenv bop vop 1 1 dt st cap T
    (if tr then LocTransient else LocStorage) sa = ((),sf) ==>
  EVERY (\i. i.inst_opcode <> GAS) (emitted_insts sa sf)
Proof
  Cases_on `tr` >>
  simp[compile_dynarray_append_def, contextTheory.compile_ptr_load_def,
       contextTheory.compile_ptr_store_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_op_def, emit_void_def, fresh_id_def, fresh_var_def,
       emit_def] >> strip_tac >> gvs[] >>
  simp[emitted_insts_def] >>
  pure_rewrite_tac [GSYM listTheory.APPEND_ASSOC,
                   rich_listTheory.DROP_LENGTH_APPEND] >>
  simp[mk_inst_def]
QED

Theorem append_storage_word_suffix_code[local]:
  compile_dynarray_append cenv bop vop 1 1 dt vt cap T
    (if tr then LocTransient else LocStorage) sb = ((),sf) /\
  fn_has_code sb sf func /\ s.vs_current_bb = sb.cs_current_bb /\
  s.vs_inst_idx = LENGTH sb.cs_current_insts ==>
  ?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX (emitted_insts sb sf) (DROP s.vs_inst_idx bb.bb_instructions) /\
    s.vs_inst_idx + LENGTH (emitted_insts sb sf) = LENGTH sf.cs_current_insts /\
    EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE /\
               ~is_terminator i.inst_opcode /\ ~is_ext_call_op i.inst_opcode)
      (emitted_insts sb sf)
Proof
  strip_tac >>
  drule append_storage_word_suffix_no_gas >> strip_tac >>
  drule append_storage_word_suffix_structure >> strip_tac >>
  gvs[fn_has_code_def, same_blocks_def, inst_extends_def, IS_PREFIX_APPEND] >>
  conj_tac
  >- (qexists_tac `l` >>
      REWRITE_TAC[GSYM listTheory.APPEND_ASSOC, rich_listTheory.DROP_LENGTH_APPEND]) >>
  fs[EVERY_MEM]
QED

(* From the operand's state, the suffix either aborts on a full array or
   stores the element and the new length, along an actual path with no GAS
   reads. *)
Theorem append_storage_word_abort_path[local]:
  compile_dynarray_append cenv (Lit slot) op 1 1 dt vt cap T
    (if tr then LocTransient else LocStorage) sb = ((),sf) /\
  fn_has_code sb sf func /\ (!x. op = Var x ==> not_fresh_at sb x) /\
  eval_operand op s = SOME w /\ cap < dimword (:256) /\
  ~s.vs_halted /\ s.vs_current_bb = sb.cs_current_bb /\
  s.vs_inst_idx = LENGTH sb.cs_current_insts /\
  (cap <= w2n (if tr then tload slot s else sload slot s) \/
   s.vs_call_ctx.cc_static) ==>
  !ctx. ?a t. gas_marked_path F ctx func s 0 (Abort a t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> gen_tac >>
  drule_all append_storage_word_suffix_code >> strip_tac >>
  `fresh_vars_wrt sb (drop_fresh sb s)` by simp[fresh_vars_wrt_drop_fresh] >>
  `eval_operand (Lit slot) (drop_fresh sb s) = SOME slot /\
   eval_operand op (drop_fresh sb s) = SOME w` by
    simp[eval_operand_def, eval_operand_drop_fresh] >>
  `vars_ext_result (run_inst_seq (emitted_insts sb sf) (drop_fresh sb s))
     (run_inst_seq (emitted_insts sb sf) s)` by
    (irule run_inst_seq_vars_ext >> simp[vars_ext_drop_fresh] >> fs[EVERY_MEM]) >>
  `?a t'. run_inst_seq (emitted_insts sb sf) (drop_fresh sb s) = Abort a t'` by
    (Cases_on `cap <= w2n (if tr then tload slot s else sload slot s)`
     >- (`cap <= w2n (if tr then tload slot (drop_fresh sb s)
                     else sload slot (drop_fresh sb s))` by
           simp[storage_load_drop_fresh] >>
         drule_all compile_dynarray_append_word_abort >> metis_tac[]) >>
     `w2n (if tr then tload slot (drop_fresh sb s)
           else sload slot (drop_fresh sb s)) < cap` by
       (simp[storage_load_drop_fresh] >> decide_tac) >>
     `(drop_fresh sb s).vs_call_ctx.cc_static` by fs[drop_fresh_def] >>
     drule_all compile_dynarray_append_word_static >> metis_tac[]) >>
  `?a t'. run_inst_seq (emitted_insts sb sf) s = Abort a t'` by
    (qpat_x_assum `vars_ext_result _ _` mp_tac >>
     simp[vars_ext_result_def] >> metis_tac[]) >>
  rename1 `run_inst_seq (emitted_insts sb sf) s = Abort actual_abort actual_state` >>
  qspecl_then [`emitted_insts sb sf`, `s`, `actual_state`, `actual_abort`, `ctx`, `func`, `bb`]
    mp_tac run_inst_seq_abort_zero_path >>
  impl_tac >- fs[EVERY_MEM] >>
  disch_then (qx_choose_then `j` assume_tac) >>
  qexistsl_tac [`actual_abort`, `actual_state with vs_inst_idx := j`] >>
  first_assum ACCEPT_TAC
QED

Theorem append_storage_word_suffix_path:
  compile_dynarray_append cenv (Lit slot) op 1 1 dt vt cap T
    (if tr then LocTransient else LocStorage) sb = ((),sf) /\
  fn_has_code sb sf func /\ (!x. op = Var x ==> not_fresh_at sb x) /\
  eval_operand op s = SOME w /\ cap < dimword (:256) /\
  ~s.vs_halted /\ ~s.vs_call_ctx.cc_static /\ s.vs_current_bb = sb.cs_current_bb /\
  s.vs_inst_idx = LENGTH sb.cs_current_insts ==>
  !ctx.
  (cap <= w2n (if tr then tload slot s else sload slot s) ==>
     ?a t. gas_marked_path F ctx func s 0 (Abort a t)) /\
  (!len. len = w2n (if tr then tload slot s else sload slot s) /\ len < cap ==>
     ?u. gas_marked_path F ctx func s 0
           (OK (u with vs_inst_idx := LENGTH sf.cs_current_insts)) /\
         state_frame u = state_frame
           (if tr then tstore slot (n2w len+1w) (tstore (slot+1w+n2w len) w s)
            else sstore slot (n2w len+1w) (sstore (slot+1w+n2w len) w s)) /\
         (!x a. not_fresh_at sb x /\ lookup_var x s = SOME a ==>
                lookup_var x u = SOME a))
Proof
  strip_tac >> gen_tac >>
  drule_all append_storage_word_suffix_code >> strip_tac >>
  `fresh_vars_wrt sb (drop_fresh sb s)` by simp[fresh_vars_wrt_drop_fresh] >>
  `eval_operand (Lit slot) (drop_fresh sb s) = SOME slot` by
    simp[eval_operand_def] >>
  `eval_operand op (drop_fresh sb s) = SOME w` by
    simp[eval_operand_drop_fresh] >>
  `vars_ext_result (run_inst_seq (emitted_insts sb sf) (drop_fresh sb s))
     (run_inst_seq (emitted_insts sb sf) s)` by
    (irule run_inst_seq_vars_ext >> simp[vars_ext_drop_fresh] >>
     fs[EVERY_MEM]) >>
  conj_tac
  >- suspend "abort" >>
  suspend "store"
QED

Resume append_storage_word_suffix_path[abort]:
  strip_tac >>
  qpat_assum `cap <= w2n (if tr then tload slot s else sload slot s)`
    (fn th => assume_tac (DISJ1 th ``s.vs_call_ctx.cc_static``)) >>
  drule_all append_storage_word_abort_path >> simp[]
QED

Resume append_storage_word_suffix_path[store]:
  rpt strip_tac >>
  `len = w2n (if tr then tload slot (drop_fresh sb s)
              else sload slot (drop_fresh sb s))` by
    simp[storage_load_drop_fresh] >>
  `~(drop_fresh sb s).vs_call_ctx.cc_static` by simp[drop_fresh_def] >>
  drule_all compile_dynarray_append_word_run >> strip_tac >>
  `?u. run_inst_seq (emitted_insts sb sf) s = OK u /\ vars_ext t u` by
    (qpat_x_assum `vars_ext_result _ _` mp_tac >>
     simp[vars_ext_result_def]) >>
  qspecl_then [`emitted_insts sb sf`, `s`, `u`, `ctx`, `func`, `bb`]
    mp_tac tuple_run_inst_seq_gas_path >>
  impl_tac >- fs[EVERY_MEM] >> strip_tac >>
  `LENGTH (FILTER (\i. i.inst_opcode = GAS) (emitted_insts sb sf)) = 0` by
    (simp[listTheory.LENGTH_NIL, listTheory.FILTER_EQ_NIL] >> fs[EVERY_MEM]) >>
  qexists_tac `u` >> conj_tac
  >- (simp[gas_marked_path_def] >> metis_tac[]) >>
  conj_tac
  >- (`state_frame u = state_frame t` by
        (qpat_x_assum `vars_ext t u` mp_tac >>
         simp_tac bool_ss [vars_ext_def] >> strip_tac >>
         qpat_x_assum `u = _` (fn th => once_rewrite_tac [th]) >>
         rewrite_tac [state_frame_vars]) >>
      qpat_x_assum `state_frame u = _` (fn th => pure_once_rewrite_tac [th]) >>
      qpat_x_assum `state_frame t = _` (fn th => pure_once_rewrite_tac [th]) >>
      Cases_on `tr` >>
      simp_tac (srw_ss()) [drop_fresh_def, sstore_def, tstore_def, LET_THM]) >>
  rpt strip_tac >>
  `eval_operand (Var x) (drop_fresh sb s) = SOME a` by
    simp[eval_operand_def, lookup_var_drop_fresh] >>
  `eval_operand (Var x) t = SOME a` by metis_tac[] >>
  fs[vars_ext_def, eval_operand_def, lookup_var_def] >>
  metis_tac[FLOOKUP_SUBMAP]
QED

Finalise append_storage_word_suffix_path[local]

(* The stored state relates to the source after the append. *)
Theorem append_storage_word_success_post[local]:
  !ctx func cenv cx es s u sb tr slot w tv cap v res es'.
  state_frame u = state_frame
    (if tr then tstore slot (n2w (w2n (lookup_storage slot (get_storage cx es tr)))+1w)
                  (tstore (slot+1w+n2w (w2n (lookup_storage slot (get_storage cx es tr)))) w s)
     else sstore slot (n2w (w2n (lookup_storage slot (get_storage cx es tr)))+1w)
                  (sstore (slot+1w+n2w (w2n (lookup_storage slot (get_storage cx es tr)))) w s)) /\
  (!x a. not_fresh_at sb x /\ lookup_var x s = SOME a ==>
         lookup_var x u = SOME a) /\
  local_ptrs_reserved cenv sb /\
  ~cx.txn.is_static /\
  well_formed_type_value (ArrayTV tv (Dynamic cap)) /\
  type_slot_size tv = 1 /\
  w2n (lookup_storage slot (get_storage cx es tr)) < cap /\
  encode_value tv v = SOME [(0,w)] /\ value_has_type tv v /\
  append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v es =
    (res,es') ==>
  !H. stmt_state_rel H ctx func cenv cx es s /\
  storage_well_formed_on cx es (FST H) /\
  MEM (tr,slot,ArrayTV tv (Dynamic cap)) (FST H) /\
  regions_consistent (FST H) ==>
  res = INL () /\ stmt_state_rel H ctx func cenv cx es' u /\
  storage_well_formed_on cx es' (FST H) /\
  u.vs_current_bb = s.vs_current_bb /\ u.vs_halted = s.vs_halted /\
  u.vs_allocas = s.vs_allocas
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  `storage_well_formed_on cx es' (FST H)` by
    (mp_tac (Q.INST
       [`cx` |-> `cx`,
        `regions` |-> `FST (H : (bool # 256 word # type_value) list # num list)`,
        `st` |-> `es`, `st'` |-> `es'`,
        `b` |-> `tr`, `root` |-> `slot`, `tv` |-> `ArrayTV tv (Dynamic cap)`,
        `path` |-> `[]`, `delta` |-> `0`, `slot` |-> `slot`,
        `etv` |-> `tv`, `n` |-> `cap`, `v` |-> `v`, `res` |-> `res`]
       append_subregion_preserves_storage_well_formed_on) >>
     simp[storage_subregion_def]) >>
  drule append_storage_word_frame_fields >> strip_tac >>
  qmatch_asmsub_abbrev_tac `state_frame u = state_frame su` >>
  `w2n (lookup_storage slot (get_storage cx es tr)) =
   w2n (lookup_storage slot (get_storage cx es tr))` by simp[] >>
  drule_all stmt_state_rel_append_storage_word >> strip_tac >>
  `stmt_state_rel H ctx func cenv cx es' su` by
    (qpat_x_assum `stmt_state_rel _ _ _ _ _ es' _` mp_tac >>
     simp_tac bool_ss [Abbr `su`, GSYM wordsTheory.word_add_n2w,
                      wordsTheory.WORD_ADD_ASSOC, arithmeticTheory.ADD_COMM]) >>
  simp[] >>
  irule stmt_state_rel_reserved_frame >> qexistsl_tac [`su`, `sb`] >>
  asm_simp_tac bool_ss [] >> rpt strip_tac >>
  qpat_x_assum `lookup_var _ su = SOME _` mp_tac >>
  Cases_on `tr` >>
  simp_tac (srw_ss()) [Abbr `su`, sstore_def, tstore_def, LET_THM,
                       lookup_var_def] >>
  strip_tac >>
  qpat_x_assum `!x a. _ ==> lookup_var x u = SOME a`
    (qspec_then `x` mp_tac) >> simp[lookup_var_def]
QED

(* storage.append(e) for a word element: e's fragment, whose errors exit,
   then the bounds check and the two stores, from the readings the actual
   target path selects. *)
Theorem compile_append_storage_word_stmt_frag:
  eval_target_place cx (TopLevelNameTarget nid) es =
    (INL (StoragePlace tr slot (ArrayTV tv (Dynamic cap))),
     es with storage_trace := es.storage_trace ++
       [StorageRoot tr offset (ArrayTV tv (Dynamic cap))]) /\
  declared_storage_region cx mid n [] = SOME (tr,slot,ArrayTV tv (Dynamic cap)) /\
  FLOOKUP cenv.ce_module_vars nid =
    SOME (if tr then TransientLoc slot else StorageLoc slot) /\
  cenv.ce_module_var_type nid = SOME (ArrayT elem (Dynamic cap)) /\
  cenv.ce_hashmap_info nid = NONE /\
  cenv.ce_module_dynarray_capacity nid = cap /\
  is_word_type elem /\ type_memory_bytes cenv elem = 32 /\
  is_word_type (expr_type e) /\ evaluate_type (get_tenv cx) (expr_type e) = SOME etv /\
  type_slot_size tv = 1 /\ cap < dimword (:256) /\
  well_formed_type_value (ArrayTV tv (Dynamic cap)) /\
  (!gs v es1.
     bind (eval_expr cx e) (read_result cx)
       (es with <|gas_obs := gs; storage_trace := es.storage_trace ++
          [StorageRoot tr offset (ArrayTV tv (Dynamic cap))]|>) =
       (INL v,es1) ==>
     encode_value tv v = SOME [(0,typed_val_to_w256 etv v)] /\
     value_has_type tv v) /\
  expr_sim ctx func cenv cx elem e
    (es with storage_trace := es.storage_trace ++
      [StorageRoot tr offset (ArrayTV tv (Dynamic cap))]) ==>
  stmt_frag ctx func cx lctx RetQ cenv
    (stmt_env cenv lctx ty (Append (TopLevelNameTarget nid) e))
    (eval_stmt cx (Append (TopLevelNameTarget nid) e)) es
Proof
  strip_tac >> simp[stmt_frag_def, stmt_framed_frag_def] >>
  rpt gen_tac >> strip_tac >>
  drule_all append_storage_word_code_parts >> strip_tac >>
  rename1 `lower_value _ _ _ _ sa = (op,sB)` >>
  rpt (qpat_x_assum `cenv' = cenv` SUBST_ALL_TAC) >>
  drule_all append_storage_word_code_frame >> strip_tac >>
  drule append_toplevel_place_any >> strip_tac >>
  drule eval_append_storage_bind >> disch_then (qspec_then `e` assume_tac) >>
  qmatch_asmsub_abbrev_tac `expr_sim ctx func cenv cx elem e es_rhs` >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es_rhs` by
    (simp[Abbr `es_rhs`] >> metis_tac[append_forced_admissible]) >>
  `!x. op = Var x ==> not_fresh_at sB x` by metis_tac[compile_lower_value_var] >>
  `sa.cs_next_var <= sB.cs_next_var` by
    (drule (cj 2 compile_expr_grows) >> simp[]) >>
  `local_ptrs_reserved cenv sB` by metis_tac[local_ptrs_reserved_next_var] >>
  qpat_x_assum `eval_stmt _ _ = _` SUBST1_TAC >>
  irule gas_outcome_record_storage_event >> simp[] >> suspend "rhs"
QED

Resume compile_append_storage_word_stmt_frag[rhs]:
  match_mp_tac (Q.INST [`P` |-> `\H v ee t.
      expr_post H ctx func cenv cx e es_rhs sa sB s0 ee v op t /\
      t.vs_current_bb = sB.cs_current_bb /\
      t.vs_inst_idx = LENGTH sB.cs_current_insts`]
    (SPEC_ALL forced_then_outcome)) >>
  conj_tac
  >- (qpat_x_assum `expr_sim _ _ _ _ _ _ _`
        (mp_tac o REWRITE_RULE [expr_sim_def]) >>
      disch_then (qspecl_then [`st0`, `sa`, `sB`, `op`, `s0`] mp_tac) >>
      impl_tac
      >- (simp[] >> rpt strip_tac >>
          `valid_horizon cx st0 H es.storage_trace` by
            fs[Abbr `es_rhs`, valid_horizon_def] >>
          `stmt_state_rel H ctx func cenv cx es s0 /\
           storage_well_formed_on cx es (FST H)` by metis_tac[] >>
          `storage_well_formed_on cx es_rhs (FST H) <=>
           storage_well_formed_on cx es (FST H)` by
            (irule storage_well_formed_on_backends >> simp[Abbr `es_rhs`]) >>
          simp[Abbr `es_rhs`]) >> simp[]) >>
  conj_tac >- simp[storage_trace_frame_append_place] >>
  conj_tac >- suspend "operand" >>
  rpt strip_tac >> simp[stmt_exit_def] >>
  conj_tac
  >- (gen_tac >> disj1_tac >> metis_tac[expr_exit_INR_type]) >>
  fs[halt_exit_def]
QED

Resume compile_append_storage_word_stmt_frag[operand]:
  rpt gen_tac >> BETA_TAC >> strip_tac >>
  rename1 `valid_horizon cx st0 H0 es_end.storage_trace` >>
  `es_end with gas_obs := [] = es_end` by
    simp[evaluation_state_component_equality] >>

  `expr_post H0 ctx func cenv cx e es_rhs sa sB s0 es_end v op t /\
   t.vs_current_bb = sB.cs_current_bb /\
   t.vs_inst_idx = LENGTH sB.cs_current_insts` by metis_tac[] >>

  `storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
    simp[storage_trace_frame_bind, evaluate_storage_trace_frame,
         storage_trace_frame_read_result] >>
  `!H. valid_horizon cx st0 H es_end.storage_trace ==>
       valid_horizon cx st0 H es_rhs.storage_trace` by
    (rpt strip_tac >>
     `valid_horizon cx st0 H (es_rhs with gas_obs := gs).storage_trace` by
       metis_tac[valid_horizon_frame] >> fs[]) >>
  `!H. valid_horizon cx st0 H es_end.storage_trace ==>
       MEM (tr,slot,ArrayTV tv (Dynamic cap)) (FST H)` by
    (rpt strip_tac >>
     `valid_horizon cx st0 H es_rhs.storage_trace` by metis_tac[] >>
     fs[Abbr `es_rhs`, valid_horizon_def, storage_observations_ok_def,
        storage_trace_regions_def, EVERY_MEM]) >>
  `MEM (tr,slot,ArrayTV tv (Dynamic cap)) (FST H0) /\
   regions_consistent (FST H0)` by metis_tac[valid_horizon_def] >>
  qpat_x_assum `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
  `eval_operand op t = SOME (typed_val_to_w256 etv v)` by
    (gvs[expr_val_rel_def] >> metis_tac[]) >>
  `encode_value tv v = SOME [(0,typed_val_to_w256 etv v)] /\
   value_has_type tv v` by metis_tac[] >>
  `(if tr then tload slot t else sload slot t) =
   lookup_storage slot (get_storage cx (es_end with gas_obs := []) tr)` by
    (qpat_x_assum `stmt_state_rel _ _ _ _ _ _ t`
       (assume_tac o CONJUNCT1 o REWRITE_RULE [stmt_state_rel_def]) >>
     drule_at (Pat `MEM _ _`) accountsRelPropsTheory.observed_storage_head_agree >>
     disch_then (drule_at (Pat `state_rel _ _ _ _ _ _`)) >>
     impl_tac >- simp[type_slot_size_def] >> strip_tac >> gvs[]) >>
  Cases_on `cx.txn.is_static`
  >- (`t.vs_call_ctx.cc_static` by
        fs[stmt_state_rel_def, state_rel_def, call_ctx_rel_def] >>
      mp_tac (Q.INST
        [`s` |-> `t`, `sb` |-> `sB`, `sf` |-> `sb`,
         `dt` |-> `elem`, `vt` |-> `lowered_value_type cenv e`,
         `w` |-> `typed_val_to_w256 etv v`]
        append_storage_word_abort_path) >>
      impl_tac >- simp[] >>
      disch_then (qspec_then `ctx` strip_assume_tac) >>
      rename1 `gas_marked_path F ctx func t 0 (Abort a ta)` >>
      `?m. !tail.
        append_place cx (StoragePlace tr slot
          (ArrayTV tv (Dynamic (cenv.ce_module_dynarray_capacity nid)))) v
          (es_end with gas_obs := tail) =
          (INR (Error (RuntimeError m)), es_end with gas_obs := tail)` by
        (Cases_on `w2n (lookup_storage slot (get_storage cx es_end tr)) <
                    cenv.ce_module_dynarray_capacity nid`
         >- (qexists_tac `"write in static context"` >> gen_tac >>
             irule append_storage_static >> gvs[get_storage_gas_obs]) >>
         qexists_tac `"append full storage array"` >> gen_tac >>
         irule append_storage_full >> gvs[get_storage_gas_obs] >> decide_tac) >>
      `gas_marked_exec F (ctx,func)
        (append_place cx (StoragePlace tr slot
          (ArrayTV tv (Dynamic (cenv.ce_module_dynarray_capacity nid)))) v)
        (es_end with gas_obs := [], t) []
        (INR (Error (RuntimeError m))) es_end (Abort a ta)` by
        gvs[gas_marked_exec_def, gas_explicit_def] >>
      qexistsl_tac [`INR (Error (RuntimeError m))`, `es_end`, `Abort a ta`] >>
      gvs[exit_result_def, stmt_exit_def, expr_exit_def, halt_exit_def]) >>
  `~t.vs_call_ctx.cc_static` by
    fs[stmt_state_rel_def, state_rel_def, call_ctx_rel_def] >>
  drule_all append_storage_word_suffix_path >>
  disch_then (qspec_then `ctx` strip_assume_tac) >>
  Cases_on `append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic (cenv.ce_module_dynarray_capacity nid)))) v
              (es_end with gas_obs := [])` >>
  rename1 `_ = (res1, ee1)` >>
  `!tail. append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic (cenv.ce_module_dynarray_capacity nid)))) v
            (es_end with gas_obs := tail) = (res1, ee1 with gas_obs := tail)` by
    (gen_tac >> drule append_storage_place_gas_obs >>
     disch_then (qspec_then `tail` mp_tac) >> simp[]) >>
  `ee1 with gas_obs := [] = ee1` by
    (qpat_assum `!tail. append_place _ _ _ _ = _` (qspec_then `[]` mp_tac) >>
     strip_tac >>
     metis_tac[pairTheory.PAIR_EQ]) >>
  Cases_on `w2n (lookup_storage slot
                   (get_storage cx (es_end with gas_obs := []) tr)) < cenv.ce_module_dynarray_capacity nid`
  >- suspend "stored" >>
  suspend "full"
QED

Resume compile_append_storage_word_stmt_frag[full]:
  `cenv.ce_module_dynarray_capacity nid <= w2n (lookup_storage slot
                 (get_storage cx (es_end with gas_obs := []) tr))` by
    decide_tac >>
  `cap <= w2n (if tr then tload slot t else sload slot t)` by metis_tac[] >>
  qpat_x_assum `cap <= w2n (if _ then _ else _) ==> _` drule >> strip_tac >>
  rename1 `gas_marked_path F ctx func t 0 (Abort a ta)` >>
  `res1 = INR (Error (RuntimeError "append full storage array"))` by
    (drule append_storage_full >>
     disch_then (qspecl_then [`v`, `tv`] mp_tac) >> simp[]) >>
  pop_assum SUBST_ALL_TAC >>
  qexistsl_tac [`INR (Error (RuntimeError "append full storage array"))`, `ee1`,
                `Abort a ta`] >>
  simp[exit_result_def, stmt_exit_def, expr_exit_def, halt_exit_def] >> gvs[]
QED

Resume compile_append_storage_word_stmt_frag[stored]:
  qpat_x_assum `!len. _`
    (qspec_then `w2n (lookup_storage slot
                        (get_storage cx (es_end with gas_obs := []) tr))` mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  `!H. stmt_state_rel H ctx func cenv cx es_end t /\
       storage_well_formed_on cx es_end (FST H) /\
       MEM (tr,slot,ArrayTV tv (Dynamic cap)) (FST H) /\
       regions_consistent (FST H) ==>
       res1 = INL () /\ stmt_state_rel H ctx func cenv cx ee1 u /\
       storage_well_formed_on cx ee1 (FST H) /\
       u.vs_current_bb = t.vs_current_bb /\ u.vs_halted = t.vs_halted /\
       u.vs_allocas = t.vs_allocas` by
    (match_mp_tac append_storage_word_success_post >>
     qexistsl_tac [`sB`, `typed_val_to_w256 etv v`, `v`] >>
     asm_simp_tac bool_ss [] >> rpt conj_tac >> metis_tac[]) >>
  `res1 = INL () /\ u.vs_current_bb = t.vs_current_bb /\
   u.vs_halted = t.vs_halted /\ u.vs_allocas = t.vs_allocas` by
    (first_x_assum (qspec_then `H0` mp_tac) >> simp[]) >>
  qexistsl_tac [`res1`, `ee1`,
                `OK (u with vs_inst_idx := LENGTH sb.cs_current_insts)`] >>
  conj_tac >- (gvs[]) >> conj_tac >- simp[] >>
  disj1_tac >> simp[] >> gen_tac >> strip_tac >>
  `valid_horizon cx st0 H es_end.storage_trace` by
    (`valid_horizon cx st0 H (es_end with gas_obs := []).storage_trace` by
       metis_tac[valid_horizon_frame, storage_trace_frame_append_place] >> fs[]) >>
  `expr_post H ctx func cenv cx e es_rhs sa sB s0 es_end v op t` by
    metis_tac[] >>
  `MEM (tr,slot,ArrayTV tv (Dynamic cap)) (FST H) /\
   regions_consistent (FST H)` by metis_tac[valid_horizon_def] >>
  `stmt_state_rel H ctx func cenv cx ee1 u /\
   storage_well_formed_on cx ee1 (FST H)` by
    (qpat_x_assum `expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
     qpat_x_assum `!H. stmt_state_rel H _ _ _ _ es_end t /\ _ ==> _`
       (qspec_then `H` mp_tac) >> simp[]) >>
  `sb.cs_current_bb = sB.cs_current_bb` by
    (drule append_storage_word_suffix_structure >> simp[same_blocks_def]) >>
  `!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
         lookup_var x (u with vs_inst_idx := LENGTH sb.cs_current_insts) = SOME w` by
    (rpt strip_tac >> simp[lookup_var_def] >>
     `lookup_var x t = SOME w` by metis_tac[] >>
     `not_fresh_at sB x` by metis_tac[not_fresh_at_mono] >>
     `lookup_var x u = SOME w` by metis_tac[] >>
     fs[lookup_var_def]) >>
  `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
           FLOOKUP u.vs_allocas aid = SOME b` by
    (rpt strip_tac >> qpat_x_assum `u.vs_allocas = _` SUBST1_TAC >>
     qpat_x_assum `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> _` irule >>
     first_assum ACCEPT_TAC) >>
  `u.vs_memory = t.vs_memory` by
    (qpat_x_assum `state_frame u = _` mp_tac >>
     rpt (pop_assum kall_tac) >>
     Cases_on `tr` >> simp[state_frame_def, sstore_def, tstore_def,
       LET_THM, venom_state_component_equality]) >>
  `MAP FDOM es_end.scopes = MAP FDOM es.scopes` by
    (drule stmtSimDefsTheory.eval_read_preserves_scopes_dom >>
     simp[Abbr `es_rhs`]) >>
  `MAP FDOM ee1.scopes = MAP FDOM es.scopes` by
    (qpat_x_assum `append_place _ _ _ (es_end with gas_obs := []) = _`
       (assume_tac o MATCH_MP vyperScopePreservationTheory.append_place_scopes_dom) >>
     fs[]) >>
  `!aid off sz.
     FLOOKUP s0.vs_allocas aid = SOME (off, sz) /\ aid < sa.cs_next_id /\
     (!n b sz'. local_region cenv es.scopes s0 n b sz' ==>
                off + sz <= b \/ b + sz' <= off) ==>
     mem_bytes_at off sz (u with vs_inst_idx := LENGTH sb.cs_current_insts).vs_memory =
     mem_bytes_at off sz s0.vs_memory` by
    (rpt strip_tac >> simp[] >> qpat_x_assum `u.vs_memory = _` SUBST1_TAC >>
     qpat_x_assum `!aid off sz. _ ==> mem_bytes_at off sz t.vs_memory = _`
       (qspecl_then [`aid`, `off`, `sz`] mp_tac) >>
     impl_tac
     >- (rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
         rpt strip_tac >>
         qpat_x_assum `!n b sz'. local_region cenv es.scopes s0 _ _ _ ==> _` irule >>
         qexists_tac `n'` >> fs[Abbr `es_rhs`]) >>
     disch_then ACCEPT_TAC) >>
  `valid_horizon cx st0 H es.storage_trace` by
    (`valid_horizon cx st0 H es_rhs.storage_trace` by metis_tac[] >>
     fs[Abbr `es_rhs`, valid_horizon_def]) >>
  `stmt_state_rel H ctx func cenv cx es s0` by metis_tac[] >>
  `alloca_frame cenv es sa s0 cenv ee1
     (u with vs_inst_idx := LENGTH sb.cs_current_insts)` by
    (irule (INST_TYPE [alpha |-> ``:256``] alloca_frame_of_mem_frame) >>
     rpt conj_tac
     >- (simp[] >> metis_tac[])
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC >>
     goal_assum (drule_at Any)) >>
  simp[stmt_post_def, stmt_lands_def, stmt_state_rel_inst_idx] >>
  simp[cenv_top_ext_refl] >>
  metis_tac[append_storage_word_suffix_open]
QED

Finalise compile_append_storage_word_stmt_frag

Theorem append_storage_copy_static_path[local]:
  compile_dynarray_append cenv bop vop 1 stride dt vt cap F
    (if tr then LocTransient else LocStorage) sa = ((),sf) /\
  fn_has_code sa sf func /\ fn_inst_ids_distinct func /\
  cap < dimword (:256) /\
  evaluate_type tenv dt = SOME tv /\ value_has_type tv v /\ val_wf tv v /\
  0 < type_slot_size tv /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields tenv /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !tv.
      evaluate_type tenv fty = SOME tv ==> sz = type_memory_size tv) fields) /\
  val_in_memory tv v (w2n b) s.vs_memory /\
  w2n b + type_memory_size tv < dimword (:256) /\
  (w2n (if tr then tload slot s else sload slot s) < cap ==>
    w2n (slot+1w+(if tr then tload slot s else sload slot s)*n2w stride) +
      type_slot_size tv <= dimword (:256)) /\
  eval_operand bop s = SOME slot /\ eval_operand vop s = SOME b /\
  (!x. bop = Var x \/ vop = Var x ==> not_fresh_at sa x) /\
  ~s.vs_halted /\ s.vs_call_ctx.cc_static /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?r. gas_marked_path F ctx func s 0 r /\ exit_result r /\
    expr_exit (INR (Error (RuntimeError m))) r
Proof
  strip_tac >>
  drule (iffLR append_storage_copy_suffix_parts) >>
  disch_then (qx_choosel_then [`lop`, `valid`, `dop`, `off`, `pop`, `nop`, `u`,
    `s1`, `s2`, `s3`, `s4`, `s5`, `s6`, `s7`, `s8`] strip_assume_tac) >>
  `ci_mono sa s1 /\ ci_mono s1 s2 /\ ci_mono s2 s3 /\
   ci_mono s3 s4 /\ ci_mono s4 s5 /\ ci_mono s5 s6 /\
   ci_mono s6 s7 /\ ci_mono s7 s8 /\ ci_mono s8 sf` by
    metis_tac[ci_mono_emit_op, ci_mono_emit_void,
      cj 1 stmtLoweringMonoTheory.ci_mono_compile_store_slots, pairTheory.SND] >>
  `cs_extends sa s6 /\ cs_extends s6 s7 /\ cs_extends s7 sf /\
   sa.cs_next_var <= s6.cs_next_var` by
    (fs[ci_mono_def] >> metis_tac[cs_extends_trans, arithmeticTheory.LESS_EQ_TRANS]) >>
  `fn_has_code sa s6 func /\ fn_has_code s6 s7 func` by
    metis_tac[fn_has_code_split, cs_extends_trans] >>
  drule_all append_storage_copy_prefix_path >>
  simp_tac (srw_ss()) [LET_THM] >>
  disch_then (qspec_then `ctx` strip_assume_tac) >>
  Cases_on `w2n (if tr then tload slot s else sload slot s) < cap`
  >- suspend "nonfull" >>
  fs[] >> qexists_tac `Abort Revert_abort t` >>
  simp[exit_result_def, expr_exit_def]
QED

Resume append_storage_copy_static_path[nonfull]:
  fs[] >> rename1 `gas_marked_path F ctx func s 0 (OK pre)` >>
  `pre.vs_memory = s.vs_memory /\ pre.vs_call_ctx = s.vs_call_ctx` by
    (qpat_x_assum `store_copy_normalize s pre = s` mp_tac >>
     simp[stmtSimStoreCopyTheory.store_copy_normalize_def,
          venom_state_component_equality]) >>
  `!x. vop = Var x \/ pop = Var x ==> not_fresh_at s6 x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `?r. gas_marked_path F ctx func pre 0 r /\ exit_result r /\
       stmt_exit RetQ ee (INR (Error (RuntimeError "write in static context"))) r` by
    (irule placeStoreSlotsTheory.place_store_slots_static_exit >>
     simp[] >>
     qexistsl_tac [`cenv`,
       `slot + 1w + (if tr then tload slot s else sload slot s) * n2w stride`,
       `s6`, `s7`, `pop`, `vop`, `b`, `tenv`, `tr`, `tv`, `dt`, `v`] >>
     simp[] >> conj_tac >> first_assum ACCEPT_TAC) >>
  qexists_tac `r` >>
  conj_tac >- metis_tac[gas_marked_path_then, arithmeticTheory.ADD_0] >>
  Cases_on `r` >> gvs[stmt_exit_def, expr_exit_def]
QED

Finalise append_storage_copy_static_path[local]
Theorem append_storage_copy_success_post:
  ~cx.txn.is_static /\
  stmt_state_rel H ctx func cenv cx es s /\ local_ptrs_reserved cenv sb /\
  storage_well_formed_on cx es (FST H) /\
  MEM (tr,slot,ArrayTV tv (Dynamic cap)) (FST H) /\
  regions_consistent (FST H) /\ storage_locks_separated (FST H) (SND H) /\
  0 < type_slot_size tv /\ well_formed_type_value tv /\ value_has_type tv v /\
  encode_value tv v = SOME writes /\ val_in_memory tv v (w2n b) s.vs_memory /\
  w2n b + 32 * type_slot_size tv <= dimword (:256) /\
  len = w2n (lookup_storage slot (get_storage cx es tr)) /\ len < cap /\
  (!i. MEM i ks <=> MEM i (MAP FST writes)) /\
  store_copy_normalize s u =
    (if tr then tstore else sstore) slot (n2w (len+1))
      (FOLDL (\t i. (if tr then tstore else sstore)
        (slot+n2w (1+len*type_slot_size tv)+n2w i)
        (mem_word_at (w2n b+32*i) s.vs_memory) t) s ks) /\
  (!x. not_fresh_at sb x ==> lookup_var x u = lookup_var x s) /\
  append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v es = (res,es') ==>
  res = INL () /\ stmt_state_rel H ctx func cenv cx es' u /\
  storage_well_formed_on cx es' (FST H)
Proof
  strip_tac >>
  `w2n slot + type_slot_size (ArrayTV tv (Dynamic cap)) <= dimword (:256)` by
    metis_tac[regions_consistent_def] >>
  `cap <= cap * type_slot_size tv` by
    (Cases_on `type_slot_size tv` >> gvs[arithmeticTheory.MULT_CLAUSES]) >>
  `cap < dimword (:256)` by
    (qpat_x_assum `w2n slot + type_slot_size (ArrayTV tv (Dynamic cap)) <= _`
       mp_tac >>
     simp_tac std_ss [type_slot_size_def] >> decide_tac) >>
  `well_formed_type_value (ArrayTV tv (Dynamic cap))` by
    (gvs[vyperTypingTheory.well_formed_type_value_def, type_slot_size_def] >>
     decide_tac) >>
  `storage_well_formed_on cx es' (FST H)` by
    (mp_tac (Q.INST
       [`regions` |-> `FST (H : (bool # 256 word # type_value) list # num list)`,
        `st` |-> `es`, `st'` |-> `es'`, `b` |-> `tr`,
        `root` |-> `slot`, `tv` |-> `ArrayTV tv (Dynamic cap)`,
        `path` |-> `[]`, `delta` |-> `0`, `slot` |-> `slot`,
        `etv` |-> `tv`, `n` |-> `cap`, `v` |-> `v`, `res` |-> `res`]
       append_subregion_preserves_storage_well_formed_on) >>
     simp[storage_subregion_def]) >>
  drule_all stmt_state_rel_append_storage_aggregate >> strip_tac >>
  simp[] >>
  irule placeStoreStorageTheory.place_store_normalized_stmt_state >>
  qexistsl_tac [`s`, `sb`] >> gvs[]
QED


Theorem append_sparse_staging_frame[local]:
  compile_alloc_buffer n sb = (buf,sc) /\
  compile_store_memory cenv raw buf.buf_operand elem elem sc = ((),sd) /\
  n = type_memory_bytes cenv elem /\ 0 < n /\ n < dimword (:256) /\
  ~is_word_type elem /\ ~is_bytestring_type elem /\
  val_wf tv v /\ val_in_memory tv v (w2n sw) s.vs_memory /\
  val_footprint tv v <= n /\ eval_operand raw s = SOME sw /\
  (!x. raw = Var x ==> not_fresh_at sb x) /\
  (?H. valid_horizon cx st0 H ee.storage_trace) /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    stmt_state_rel H ctx func cenv cx ee s) /\
  local_ptrs_reserved cenv sb /\
  fn_inst_ids_distinct func /\ fn_has_code sb sd func /\
  ~s.vs_halted /\ s.vs_current_bb = sb.cs_current_bb /\
  s.vs_inst_idx = LENGTH sb.cs_current_insts ==>
  ?u w. gas_marked_path F ctx func s 0 (OK u) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      stmt_state_rel H ctx func cenv cx ee u) /\
    eval_operand buf.buf_operand u = SOME w /\
    val_in_memory tv v (w2n w) u.vs_memory /\
    (!x. not_fresh_at sb x ==> lookup_var x u = lookup_var x s) /\
    (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
                 FLOOKUP u.vs_allocas aid = SOME entry) /\
    ~u.vs_halted /\ u.vs_current_bb = sd.cs_current_bb /\
    u.vs_inst_idx = LENGTH sd.cs_current_insts /\
    (?p. buf.buf_operand = Var p /\ not_fresh_at sd p) /\
    w2n w + n < dimword (:256) /\ alloca_frame cenv ee sb s cenv ee u
Proof
  strip_tac >>
  `cs_extends sb sc` by metis_tac[compile_alloc_buffer_extends] >>
  `compile_copy_memory buf.buf_operand raw n sc = ((),sd)` by
    gvs[compile_store_memory_def, same_memory_layout_def, punnable_reflexive] >>
  `cs_extends sc sd` by
    (drule compile_copy_memory_extends >> strip_tac >>
     gvs[same_blocks_def] >> irule cs_extends_same_block >> simp[IS_PREFIX_APPEND]) >>
  drule_all fn_has_code_split >> strip_tac >>
  drule_all buffer_alloc_code >> strip_tac >>
  qabbrev_tac `p = STRING #"%" (toString sb.cs_next_var)` >>
  qabbrev_tac `pre = sb with cs_next_var := sb.cs_next_var + 1` >>
  `buf.buf_operand = Var p /\
   emit_inst ALLOCA [Lit (n2w n)] [p] pre = ((),sc)` by
    (qpat_x_assum `compile_alloc_buffer _ _ = _` mp_tac >>
     simp[compile_alloc_buffer_def, emit_op_def, emit_inst_def,
          comp_bind_def, comp_return_def, fresh_var_def, fresh_id_def,
          emit_def, comp_ignore_bind_def, Abbr `p`, Abbr `pre`] >>
     strip_tac >> gvs[]) >>
  `~not_fresh_at sb p` by simp[not_fresh_at_def, Abbr `p`] >>
  `raw <> Var p` by metis_tac[] >>
  `not_local_ptr cenv ee.scopes p` by metis_tac[fresh_not_local_ptr] >>
  `emit_void MCOPY [Var p; raw; Lit (n2w n)] sc = ((),sd)` by
    (Cases_on `n` >> gvs[compile_copy_memory_def]) >>
  `fn_has_code pre sc func /\
   MEM (mk_inst pre.cs_next_id ALLOCA [Lit (n2w n)] [p]) (fn_insts func) /\
   s.vs_current_bb = pre.cs_current_bb /\
   s.vs_inst_idx = LENGTH pre.cs_current_insts` by
    gvs[Abbr `pre`, fn_has_code_def, emitted_blocks_def] >>
  qspecl_then [`cx`, `st0`, `ctx`, `func`, `cenv`, `ee`, `pre`, `sc`, `sd`,
    `s`, `p`, `raw`, `n`, `sw`, `tv`, `v`]
    mp_tac alloc_copy_memory_framed_bounded_path >>
  impl_tac
  >- (asm_rewrite_tac[] >> qexists_tac `H` >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `not_fresh_at sd p` by
    (qpat_x_assum `emit_inst ALLOCA _ _ _ = _` mp_tac >>
     simp[emit_inst_def, comp_bind_def, fresh_id_def, emit_def,
          comp_ignore_bind_def, comp_return_def, Abbr `pre`] >>
     strip_tac >>
     qpat_x_assum `emit_void MCOPY _ _ = _` mp_tac >>
     simp[emit_void_def, comp_bind_def, fresh_id_def, emit_def,
          comp_ignore_bind_def, comp_return_def] >>
     strip_tac >> gvs[not_fresh_at_def, Abbr `p`] >> decide_tac) >>
  `allocas_non_overlapping s2` by
    (rename1 `valid_horizon cx st0 H0 ee.storage_trace` >>
     `stmt_state_rel H0 ctx func cenv cx ee s2` by metis_tac[] >>
     fs[stmt_state_rel_def, venomMemDefsTheory.alloca_inv_def]) >>
  `alloca_frame cenv ee sb s cenv ee s2` by
    (irule (INST_TYPE [alpha |-> ``:256``] alloca_frame_owned_copy) >>
     conj_tac
     >- (rpt strip_tac >> `x <> p` by metis_tac[] >> metis_tac[]) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac
     >- (qexistsl_tac [`w2n w`, `pre.cs_next_id`, `n`] >> gvs[Abbr `pre`] >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[] >> qexistsl_tac [`H`, `ctx`, `cx`, `func`] >> simp[]) >>
  qexistsl_tac [`s2`, `w`] >> simp[eval_operand_def] >> metis_tac[]
QED

Theorem append_sparse_single_projections[local]:
  !tr k v s. ((if tr then tstore else sstore) k v s).vs_allocas = s.vs_allocas /\
    ((if tr then tstore else sstore) k v s).vs_memory = s.vs_memory
Proof
  rpt gen_tac >> Cases_on `tr` >> simp[sstore_def, tstore_def, LET_THM]
QED

Theorem append_sparse_store_projections[local]:
  !ks base tr (addr:num->bytes32) (rd:num->bytes32) k v.
    let u = (if tr then tstore else sstore) k v
      (FOLDL (\q i. (if tr then tstore else sstore) (addr i) (rd i) q) base ks)
    in u.vs_allocas = base.vs_allocas /\ u.vs_memory = base.vs_memory
Proof
  `!ks base tr (addr:num->bytes32) (rd:num->bytes32).
       (FOLDL (\q i. (if tr then tstore else sstore) (addr i) (rd i) q) base ks).vs_allocas = base.vs_allocas /\
       (FOLDL (\q i. (if tr then tstore else sstore) (addr i) (rd i) q) base ks).vs_memory = base.vs_memory`
    suffices_by (rpt strip_tac >> simp[LET_THM, append_sparse_single_projections]) >>
  Induct >> simp[append_sparse_single_projections]
QED

Theorem append_sparse_destination_bound[local]:
  !(slot:bytes32) len stride cap.
    w2n slot + (1 + cap * stride) <= dimword (:256) /\
    0 < stride /\ len < cap ==>
    w2n (slot + 1w + n2w len * n2w stride) + stride <= dimword (:256)
Proof
  rpt strip_tac >>
  `len * stride + stride <= cap * stride` by
    (irule vyperLookupStorageTheory.array_index_element_end_bound >> simp[]) >>
  `w2n slot + (1 + len * stride) < dimword (:256)` by decide_tac >>
  pure_rewrite_tac[wordsTheory.word_mul_n2w,
    wordsTheory.WORD_ADD_ASSOC, GSYM wordsTheory.word_add_n2w] >>
  simp[wordsTheory.word_add_def, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  decide_tac
QED

Theorem compile_append_storage_aggregate_stmt_frag:
  cenv.ce_hashmap_info nid = NONE /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !tv.
      evaluate_type (get_tenv cx) fty = SOME tv ==> sz = type_memory_size tv) fields) /\
  eval_target_place cx (TopLevelNameTarget nid) es =
    (INL (StoragePlace tr slot (ArrayTV tv (Dynamic cap))),
     es with storage_trace := es.storage_trace ++
       [StorageRoot tr offset (ArrayTV tv (Dynamic cap))]) /\
  FLOOKUP cenv.ce_module_vars nid =
    SOME (if tr then TransientLoc slot else StorageLoc slot) /\
  cenv.ce_module_var_type nid = SOME (ArrayT elem (Dynamic cap)) /\
  cenv.ce_module_dynarray_capacity nid = cap /\
  ~is_word_type elem /\ ~is_bytestring_type elem /\
  lowered_value_type cenv e = elem /\ post_value_type cenv e = elem /\
  evaluate_type (get_tenv cx) elem = SOME tv /\
  0 < type_slot_size tv /\
  type_memory_bytes cenv elem = 32 * type_slot_size tv /\
  type_memory_bytes cenv elem < dimword (:256) /\ cap < dimword (:256) /\
  (!gs v ee.
    bind (eval_expr cx e) (read_result cx)
      (es with <|gas_obs := gs; storage_trace := es.storage_trace ++
        [StorageRoot tr offset (ArrayTV tv (Dynamic cap))]|>) = (INL v,ee) ==>
    value_has_type tv v /\ val_wf tv v /\ val_footprint tv v <= type_memory_bytes cenv elem) /\
  (!H ee s u cut (b:bytes32) len v writes ks res ee'.
    ~cx.txn.is_static /\
    stmt_state_rel H ctx func cenv cx ee s /\ local_ptrs_reserved cenv cut /\
    storage_well_formed_on cx ee (FST H) /\
    MEM (tr,slot,ArrayTV tv (Dynamic cap)) (FST H) /\
    regions_consistent (FST H) /\ storage_locks_separated (FST H) (SND H) /\
    value_has_type tv v /\ val_in_memory tv v (w2n b) s.vs_memory /\
    encode_value tv v = SOME writes /\
    (!i. MEM i ks <=> MEM i (MAP FST writes)) /\
    w2n b + 32 * type_slot_size tv <= dimword (:256) /\
    len = w2n (lookup_storage slot (get_storage cx ee tr)) /\ len < cap /\
    store_copy_normalize s u =
      (if tr then tstore else sstore) slot (n2w (len+1))
        (FOLDL (\t i. (if tr then tstore else sstore)
          (slot+n2w (1+len*type_slot_size tv)+n2w i)
          (mem_word_at (w2n b+32*i) s.vs_memory) t) s ks) /\
    (!x. not_fresh_at cut x ==> lookup_var x u = lookup_var x s) /\
    append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v ee = (res,ee') ==>
    res = INL () /\ stmt_state_rel H ctx func cenv cx ee' u /\
    storage_well_formed_on cx ee' (FST H)) /\
  expr_sim ctx func cenv cx elem e
    (es with storage_trace := es.storage_trace ++
      [StorageRoot tr offset (ArrayTV tv (Dynamic cap))]) ==>
  stmt_frag ctx func cx lctx RetQ cenv
    (stmt_env cenv lctx ty (Append (TopLevelNameTarget nid) e))
    (eval_stmt cx (Append (TopLevelNameTarget nid) e)) es
Proof
  strip_tac >> simp[stmt_frag_def, stmt_framed_frag_def] >>
  rpt gen_tac >> strip_tac >>
  drule_all append_storage_copy_code_parts >> strip_tac >>
  rename1 `lower_value _ _ _ _ sa = (raw,sB)` >>
  rpt (qpat_x_assum `cenv' = cenv` SUBST_ALL_TAC) >>
  `cs_extends sa sB` by metis_tac[cj 2 compile_expr_grows] >>
  `cs_extends sB sc` by metis_tac[compile_alloc_buffer_extends] >>
  `compile_copy_memory tmp.buf_operand raw (type_memory_bytes cenv elem) sc = ((),sd)` by
    gvs[compile_store_memory_def, same_memory_layout_def, punnable_reflexive] >>
  `cs_extends sc sd` by
    (drule compile_copy_memory_extends >> strip_tac >>
     gvs[same_blocks_def] >> irule cs_extends_same_block >> simp[IS_PREFIX_APPEND]) >>
  `cs_extends sd sb` by metis_tac[compile_dynarray_append_labels, pairTheory.SND] >>
  `fn_has_code sa sB func /\ fn_has_code sB sd func /\ fn_has_code sd sb func` by
    metis_tac[fn_has_code_split, cs_extends_trans] >>
  drule append_toplevel_place_any >> strip_tac >>
  drule eval_append_storage_bind >> disch_then (qspec_then `e` assume_tac) >>
  qmatch_asmsub_abbrev_tac `expr_sim ctx func cenv cx elem e es_rhs` >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es_rhs` by
    (simp[Abbr `es_rhs`] >> metis_tac[append_forced_admissible]) >>
  `!x. raw = Var x ==> not_fresh_at sB x` by metis_tac[compile_lower_value_var] >>
  `sa.cs_next_var <= sB.cs_next_var` by
    (drule (cj 2 compile_expr_grows) >> simp[]) >>
  `local_ptrs_reserved cenv sB` by metis_tac[local_ptrs_reserved_next_var] >>
  qpat_x_assum `eval_stmt _ _ = _` SUBST1_TAC >>
  irule gas_outcome_record_storage_event >> simp[] >> suspend "rhs"
QED

Resume compile_append_storage_aggregate_stmt_frag[rhs]:
  match_mp_tac (Q.INST [`P` |-> `\H v ee t.
      expr_post H ctx func cenv cx e es_rhs sa sB s0 ee v raw t /\
      t.vs_current_bb = sB.cs_current_bb /\
      t.vs_inst_idx = LENGTH sB.cs_current_insts`]
    (SPEC_ALL forced_then_outcome)) >>
  conj_tac
  >- (qpat_x_assum `expr_sim _ _ _ _ _ _ _`
        (mp_tac o REWRITE_RULE [expr_sim_def]) >>
      disch_then (qspecl_then [`st0`, `sa`, `sB`, `raw`, `s0`] mp_tac) >>
      impl_tac
      >- (asm_rewrite_tac[] >> rpt strip_tac >>
          `valid_horizon cx st0 H es.storage_trace` by
            fs[Abbr `es_rhs`, valid_horizon_def] >>
          `stmt_state_rel H ctx func cenv cx es s0 /\
           storage_well_formed_on cx es (FST H)` by metis_tac[] >>
          `storage_well_formed_on cx es_rhs (FST H) <=>
           storage_well_formed_on cx es (FST H)` by
            (irule storage_well_formed_on_backends >> simp[Abbr `es_rhs`]) >>
          simp[Abbr `es_rhs`]) >> simp[]) >>
  conj_tac >- simp[storage_trace_frame_append_place] >>
  conj_tac >- suspend "operand" >>
  rpt strip_tac >> simp[stmt_exit_def] >>
  conj_tac
  >- (gen_tac >> disj1_tac >> metis_tac[expr_exit_INR_type]) >>
  fs[halt_exit_def]
QED

Resume compile_append_storage_aggregate_stmt_frag[operand]:
  rpt gen_tac >> BETA_TAC >> strip_tac >>
  rename1 `valid_horizon cx st0 H0 es_end.storage_trace` >>
  `es_end with gas_obs := [] = es_end` by
    simp[evaluation_state_component_equality] >>
  `expr_post H0 ctx func cenv cx e es_rhs sa sB s0 es_end v raw t /\
   t.vs_current_bb = sB.cs_current_bb /\
   t.vs_inst_idx = LENGTH sB.cs_current_insts` by metis_tac[] >>
  `storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
    simp[storage_trace_frame_bind, evaluate_storage_trace_frame,
         storage_trace_frame_read_result] >>
  `!H. valid_horizon cx st0 H es_end.storage_trace ==>
    MEM (tr,slot,ArrayTV tv (Dynamic cap)) (FST H) /\
    regions_consistent (FST H) /\ storage_locks_separated (FST H) (SND H)` by
    (rpt strip_tac >>
     `valid_horizon cx st0 H (es_rhs with gas_obs := gs).storage_trace` by
       metis_tac[valid_horizon_frame] >>
     fs[Abbr `es_rhs`, valid_horizon_def, storage_observations_ok_def,
        storage_trace_regions_def, EVERY_MEM]) >>
  `!H. valid_horizon cx st0 H es_end.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es_end t /\
    storage_well_formed_on cx es_end (FST H)` by
    (rpt strip_tac >>
     `expr_post H ctx func cenv cx e es_rhs sa sB s0 es_end v raw t` by metis_tac[] >>
     fs[expr_post_def]) >>
  `?sw. eval_operand raw t = SOME sw /\ val_in_memory tv v (w2n sw) t.vs_memory` by
    (fs[expr_post_def, expr_val_rel_def] >> metis_tac[]) >>
  `value_has_type tv v /\ val_wf tv v /\ val_footprint tv v <= 32 * type_slot_size tv` by
    metis_tac[] >>
  `compile_store_memory cenv raw tmp.buf_operand elem elem sc = ((),sd)` by
    metis_tac[] >>
  `0 < type_memory_bytes cenv elem` by
    (qpat_assum `type_memory_bytes cenv elem = _`
       (fn th => REWRITE_TAC [th]) >> simp[]) >>
  `val_footprint tv v <= type_memory_bytes cenv elem` by metis_tac[] >>
  `!H. valid_horizon cx st0 H es_end.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es_end t` by
    (rpt strip_tac >>
     qpat_x_assum `!H. valid_horizon cx st0 H es_end.storage_trace ==>
       stmt_state_rel H ctx func cenv cx es_end t /\ _`
       (fn th => qpat_assum `valid_horizon cx st0 H es_end.storage_trace`
         (fn vh => ACCEPT_TAC (CONJUNCT1 (MP (Q.SPEC `H` th) vh))))) >>
  mp_tac (Q.INST
    [`n` |-> `type_memory_bytes cenv elem`, `sb` |-> `sB`,
     `buf` |-> `tmp`, `s` |-> `t`, `ee` |-> `es_end`]
    append_sparse_staging_frame) >>
  impl_tac
  >- (asm_rewrite_tac[] >> qexists_tac `H0` >> simp[]) >>
  strip_tac >>
  rename1 `gas_marked_path F ctx func t 0 (OK staged)` >>
  `stmt_state_rel H0 ctx func cenv cx es_end staged` by metis_tac[] >>
  `(if tr then tload slot staged else sload slot staged) =
   lookup_storage slot (get_storage cx es_end tr)` by
    (`MEM (tr,slot,ArrayTV tv (Dynamic cap)) (FST H0)` by metis_tac[] >>
     qpat_x_assum `stmt_state_rel _ _ _ _ _ _ staged`
       (assume_tac o CONJUNCT1 o REWRITE_RULE [stmt_state_rel_def]) >>
     drule_at (Pat `MEM _ _`) accountsRelPropsTheory.observed_storage_head_agree >>
     disch_then (drule_at (Pat `state_rel _ _ _ _ _ _`)) >>
     impl_tac >- simp[type_slot_size_def] >> strip_tac >> pop_assum ACCEPT_TAC) >>
  `w2n slot + type_slot_size (ArrayTV tv (Dynamic cap)) <= dimword (:256)` by
    (`MEM (tr,slot,ArrayTV tv (Dynamic cap)) (FST H0) /\
      regions_consistent (FST H0)` by metis_tac[] >>
     qpat_x_assum `regions_consistent (FST H0)`
       (mp_tac o CONJUNCT1 o REWRITE_RULE [regions_consistent_def]) >>
     disch_then (qspecl_then [`tr`, `slot`, `ArrayTV tv (Dynamic cap)`] mp_tac) >>
     simp[]) >>
  `local_ptrs_reserved cenv sd` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sB` >>
     simp[] >>
     `ci_mono sB sc /\ ci_mono sc sd` by
       metis_tac[ci_mono_compile_alloc_buffer, ci_mono_compile_copy_memory, pairTheory.SND] >>
     fs[ci_mono_def]) >>
  `((32 * type_slot_size tv + 31) DIV 32) = type_slot_size tv` by
    simp[Once arithmeticTheory.MULT_COMM, arithmeticTheory.ADD_DIV_ADD_DIV] >>
  `w2n w + type_memory_size tv < dimword (:256)` by
    simp[valueEncodingPropsTheory.type_memory_size_slots] >>
  `w2n (if tr then tload slot staged else sload slot staged) < cap ==>
   w2n (slot+1w+(if tr then tload slot staged else sload slot staged)*
          n2w (type_slot_size tv)) + type_slot_size tv <= dimword (:256)` by
    (strip_tac >>
     qspecl_then [`slot`,
       `w2n (if tr then tload slot staged else sload slot staged)`,
       `type_slot_size tv`, `cap`] mp_tac append_sparse_destination_bound >>
     impl_tac
     >- (asm_rewrite_tac[] >>
         qpat_assum `w2n slot + type_slot_size (ArrayTV tv (Dynamic cap)) <= _`
           mp_tac >> simp_tac std_ss [type_slot_size_def] >>
         asm_rewrite_tac[]) >>
     simp[wordsTheory.n2w_w2n]) >>
  Cases_on `cx.txn.is_static`
  >- suspend "static" >>
  `~staged.vs_call_ctx.cc_static` by
    (qpat_assum `stmt_state_rel _ _ _ _ _ _ staged` mp_tac >>
     qpat_assum `~cx.txn.is_static` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[stmt_state_rel_def, state_rel_def, call_ctx_rel_def]) >>
  `?writes. encode_value tv v = SOME writes` by
    metis_tac[vyperTypingTheory.value_has_type_equiv, optionTheory.IS_SOME_EXISTS] >>
  drule_at (Pat `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = _`)
    append_storage_copy_suffix_path >>
  disch_then (drule_at (Pat `fn_has_code sd sb func`)) >>
  disch_then (drule_at (Pat `encode_value tv v = SOME writes`)) >>
  disch_then (drule_at (Pat `val_in_memory tv v (w2n w) staged.vs_memory`)) >>
  disch_then (drule_at (Pat `evaluate_type _ _ = SOME _`)) >>
  disch_then (qspecl_then [`slot`, `ctx`] mp_tac) >>
  impl_tac
  >- (simp[eval_operand_def] >> conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `w2n (if tr then tload slot staged else sload slot staged) < cap ==> _`
        mp_tac >>
      qpat_assum `(if tr then tload slot staged else sload slot staged) = _`
        (fn th => REWRITE_TAC [th]) >>
      qpat_assum `slot = n2w offset` (fn th => REWRITE_TAC [th]) >>
      simp_tac std_ss [arithmeticTheory.ADD_COMM]) >>
  simp_tac pure_ss [LET_THM] >>
  qpat_assum `(if tr then tload slot staged else sload slot staged) = _`
    (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `slot = n2w offset`
    (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  qpat_assum `type_memory_bytes cenv elem = _`
    (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `(32 * type_slot_size tv + 31) DIV 32 = _`
    (fn th => PURE_REWRITE_TAC [th]) >>
  Cases_on `append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v es_end` >>
  rename1 `_ = (res1,ee1)` >>
  `!tail. append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v
     (es_end with gas_obs := tail) = (res1,ee1 with gas_obs := tail)` by
    (gen_tac >> drule append_storage_place_gas_obs >>
     disch_then (qspec_then `tail` mp_tac) >> simp[]) >>
  `ee1 with gas_obs := [] = ee1` by
    (qpat_assum `!tail. append_place _ _ _ _ = _` (qspec_then `[]` mp_tac) >>
     strip_tac >> metis_tac[pairTheory.PAIR_EQ]) >>
  Cases_on `w2n (lookup_storage slot (get_storage cx es_end tr)) < cap`
  >- suspend "stored" >> suspend "full"
QED

Resume compile_append_storage_aggregate_stmt_frag[static]:
  `staged.vs_call_ctx.cc_static` by
    fs[stmt_state_rel_def, state_rel_def, call_ctx_rel_def] >>
  `?m. !tail. append_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) v
    (es_end with gas_obs := tail) =
    (INR (Error (RuntimeError m)),es_end with gas_obs := tail)` by
    (Cases_on `w2n (lookup_storage slot (get_storage cx es_end tr)) < cap`
     >- (qexists_tac `"write in static context"` >> gen_tac >>
         irule append_storage_static >>
         asm_rewrite_tac[get_storage_gas_obs] >> metis_tac[]) >>
     qexists_tac `"append full storage array"` >> gen_tac >>
     irule append_storage_full >>
     pure_rewrite_tac[get_storage_gas_obs] >>
     qpat_assum `slot = n2w offset`
       (fn th => PURE_REWRITE_TAC [GSYM th]) >> decide_tac) >>
  `?r. gas_marked_path F ctx func staged 0 r /\ exit_result r /\
    expr_exit (INR (Error (RuntimeError m))) r` by
    (irule append_storage_copy_static_path >>
     rpt (goal_assum (drule_at Any)) >> simp[eval_operand_def] >>
     qexistsl_tac [`Lit slot`, `elem`] >>
     qpat_x_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     simp[eval_operand_def] >> metis_tac[]) >>
  `gas_marked_path F ctx func t 0 r` by
    metis_tac[gas_marked_path_then, arithmeticTheory.ADD_0] >>
  qexistsl_tac [`INR (Error (RuntimeError m))`, `es_end`, `r`] >>
  simp[stmt_exit_def, halt_exit_def] >>
  conj_tac >- metis_tac[] >> disj2_tac >>
  metis_tac[stmtSimPropsTheory.expr_exit_INR_type]
QED

Resume compile_append_storage_aggregate_stmt_frag[stored]:
  qpat_assum `w2n (lookup_storage slot (get_storage cx es_end tr)) < cap`
    (fn th => PURE_REWRITE_TAC [th, COND_CLAUSES]) >> strip_tac >>
  rename1 `gas_marked_path F ctx func staged 0 (OK fin)` >>
  `store_copy_normalize staged fin =
    (if tr then tstore else sstore) slot
      (n2w (w2n (lookup_storage slot (get_storage cx es_end tr))+1))
      (FOLDL (\q i. (if tr then tstore else sstore)
        (slot+n2w (1+w2n (lookup_storage slot (get_storage cx es_end tr))*type_slot_size tv)+n2w i)
        (mem_word_at (w2n w+32*i) staged.vs_memory) q) staged ks)` by
    (qpat_x_assum `store_copy_normalize staged fin = _` mp_tac >>
     rpt (pop_assum kall_tac) >>
     pure_rewrite_tac[GSYM wordsTheory.word_add_n2w,
       GSYM wordsTheory.word_mul_n2w, wordsTheory.n2w_w2n] >>
     simp_tac bool_ss [valueEncodingPropsTheory.mem_word_at_eq_mload,
       arithmeticTheory.ADD_COMM, wordsTheory.WORD_ADD_ASSOC]) >>
  `!H. valid_horizon cx st0 H es_end.storage_trace ==>
    res1 = INL () /\ stmt_state_rel H ctx func cenv cx ee1 fin /\
    storage_well_formed_on cx ee1 (FST H)` by
    (rpt strip_tac >>
     qpat_x_assum `!H ee s u cut b len v writes ks res ee'. _`
       (qspecl_then [`H`, `es_end`, `staged`, `fin`, `sd`, `w`,
         `w2n (lookup_storage slot (get_storage cx es_end tr))`, `v`,
         `writes`, `ks`, `res1`, `ee1`] mp_tac) >>
     impl_tac >- (simp[] >> metis_tac[]) >> simp[]) >>
  `res1 = INL ()` by metis_tac[] >>
  `gas_marked_path F ctx func t 0 (OK fin)` by
    metis_tac[gas_marked_path_then, arithmeticTheory.ADD_0] >>
  qexistsl_tac [`res1`, `ee1`, `OK fin`] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  disj1_tac >> simp[] >> gen_tac >> strip_tac >>
  `valid_horizon cx st0 H es_end.storage_trace` by
    metis_tac[valid_horizon_frame, storage_trace_frame_append_place] >>
  `expr_post H ctx func cenv cx e es_rhs sa sB s0 es_end v raw t` by metis_tac[] >>
  qpat_x_assum `expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
  `stmt_state_rel H ctx func cenv cx ee1 fin /\
   storage_well_formed_on cx ee1 (FST H)` by metis_tac[] >>
  simp[stmt_post_def, stmt_lands_def, cenv_top_ext_refl] >>
  conj_tac
  >- (qpat_x_assum `compile_dynarray_append _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
      rewrite_tac[append_storage_copy_suffix_parts] >> strip_tac >>
      drule exprOpenPrimitivesTheory.emit_void_terminated >>
      Cases_on `tr` >> simp[is_terminator_def]) >>
  conj_tac
  >- (rpt strip_tac >>
      `not_fresh_at sB x /\ not_fresh_at sd x` by
        (`ci_mono sB sc /\ ci_mono sc sd` by
           metis_tac[ci_mono_compile_alloc_buffer, ci_mono_compile_copy_memory, pairTheory.SND] >>
         fs[ci_mono_def] >> metis_tac[not_fresh_at_mono]) >>
      metis_tac[]) >>
  `fin.vs_allocas = staged.vs_allocas /\ fin.vs_memory = staged.vs_memory` by
    (qpat_x_assum `store_copy_normalize staged fin = _` mp_tac >>
     rpt (pop_assum kall_tac) >>
     disch_then (mp_tac o AP_TERM ``\s:venom_state. (s.vs_allocas,s.vs_memory)``) >>
     simp[stmtSimStoreCopyTheory.store_copy_normalize_def,
       SIMP_RULE std_ss [LET_THM] append_sparse_store_projections]) >>
  conj_tac
  >- (rpt strip_tac >> simp[] >>
      qpat_x_assum `!aid entry. FLOOKUP t.vs_allocas aid = SOME entry ==> _` irule >>
      qpat_x_assum `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> _` irule >>
      first_assum ACCEPT_TAC) >>
  `MAP FDOM es_end.scopes = MAP FDOM es.scopes` by
    (fs[loweringPostsTheory.locals_kept_def, Abbr `es_rhs`]) >>
  `ee1.scopes = es_end.scopes` by
    (drule vyperScopePreservationTheory.append_storage_place_scopes_immutables >> simp[]) >>
  `sa.cs_next_id <= sB.cs_next_id /\ sB.cs_next_id <= sd.cs_next_id` by
    (`ci_mono sa sB /\ ci_mono sB sc /\ ci_mono sc sd` by
       metis_tac[ci_mono_lower_value_compile_expr, ci_mono_compile_alloc_buffer,
         ci_mono_compile_copy_memory, pairTheory.SND] >>
     fs[ci_mono_def] >> decide_tac) >>
  `valid_horizon cx st0 H es.storage_trace` by
    (`valid_horizon cx st0 H (es_rhs with gas_obs := gs).storage_trace` by
       (irule (INST_TYPE [alpha |-> ``:value``] valid_horizon_frame) >>
        qexistsl_tac [`bind (eval_expr cx e) (read_result cx)`, `INL v`, `es_end`] >>
        asm_rewrite_tac[]) >>
     fs[Abbr `es_rhs`, valid_horizon_def]) >>
  `stmt_state_rel H ctx func cenv cx es s0` by metis_tac[] >>
  `alloca_frame cenv es sa s0 cenv es_end t` by
    (irule (INST_TYPE [alpha |-> ``:256``] alloca_frame_of_mem_frame) >> simp[] >>
     reverse conj_tac
     >- (qexistsl_tac [`H`, `ctx`, `cx`, `func`] >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `!aid off sz. _` mp_tac >>
     simp[Abbr `es_rhs`]) >>
  `alloca_frame cenv es_end sd staged cenv ee1 fin` by
    (irule (INST_TYPE [alpha |-> ``:256``] alloca_frame_of_mem_frame) >> simp[] >>
     qexistsl_tac [`H0`, `ctx`, `cx`, `func`] >> first_assum ACCEPT_TAC) >>
  `alloca_frame cenv es sa s0 cenv es_end staged` by
    (irule alloca_frame_trans >>
     qexistsl_tac [`cenv`, `es_end`, `t`, `sB`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  irule alloca_frame_trans >>
  qexistsl_tac [`cenv`, `es_end`, `staged`, `sd`] >> simp[] >> metis_tac[]
QED

Resume compile_append_storage_aggregate_stmt_frag[full]:
  qpat_assum `~(w2n (lookup_storage slot (get_storage cx es_end tr)) < cap)`
    (fn th => PURE_REWRITE_TAC [th, COND_CLAUSES]) >> strip_tac >>
  `cap <= w2n (lookup_storage slot (get_storage cx es_end tr))` by decide_tac >>
  rename1 `gas_marked_path F ctx func staged 0 (Abort Revert_abort fin)` >>
  `gas_marked_path F ctx func t 0 (Abort Revert_abort fin)` by
    metis_tac[gas_marked_path_then, arithmeticTheory.ADD_0] >>
  `res1 = INR (Error (RuntimeError "append full storage array")) /\ ee1 = es_end` by
    (drule append_storage_full >>
     qpat_x_assum `append_place _ _ _ _ = (res1,ee1)` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[pairTheory.PAIR_EQ]) >>
  qexistsl_tac [`res1`, `ee1`, `Abort Revert_abort fin`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disj2_tac >>
  qpat_x_assum `res1 = _` SUBST_ALL_TAC >>
  rpt (pop_assum kall_tac) >>
  simp[exit_result_def, stmt_exit_def, expr_exit_def, halt_exit_def]
QED

Finalise compile_append_storage_aggregate_stmt_frag
