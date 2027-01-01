(* Replay the zero phase between memory-observing instructions. *)
Theory mmLocalZeroWindowProofs
Ancestors
  loadElimOccurrence gasEvents
  mmLocalStructureProofs mmSupplyWfProofs mmSupplySsaProofs mmTraceProofs
  venomExecutionReplayProps venomWriteReplayProps mmWfProofs mmCopyEquiv
  mmCopy mmScan mmTransform mmTransformSupply dftIndexedExec
  venomInst venomState venomExecSemantics venomEffects venomWf stateEquiv execEquivProofs
  list rich_list pair words arithmetic sorting
Libs
  wordsLib stepInstBaseLib

Overload static_mem_ok[local] = ``mmTraceProofs$mm_static_mem_ok``

Theorem mm_zero_window_retains:
  ALL_DISTINCT (MAP (\j. j.inst_id) bb.bb_instructions) /\
  MEM i bb.bb_instructions /\
  ~is_zero_store i /\ ~is_calldatasize_copy dfg i /\
  memzero_group_edits (scan_block_memzero dfg bb).mz_flushed = (ns,rs) ==>
  apply_memzero_inst_supply ns rs supply i = ([i],supply)
Proof
  strip_tac >>
  `!g. MEM g (scan_block_memzero dfg bb).mz_flushed ==>
       ~MEM i.inst_id g.cg_inst_ids` by
    (rpt strip_tac >> drule_all mm_local_memzero_group_roles >> strip_tac >>
     `i' = i` by metis_tac[all_distinct_map_inv] >> gvs[]) >>
  drule_all mm_memzero_group_edits_avoids >>
  simp[apply_memzero_inst_supply_def]
QED

Triviality mm_zero_window_emit_store:
  P (mk_zero_store_inst i d) s ==>
  mm_local_safe_exec_prefix P fuel ctx [mk_zero_store_inst i d] s
    ((write_memory_with_expansion (w2n (n2w d : 256 word)) (REPLICATE 32 0w) s)
      with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  simp[mm_local_safe_exec_prefix_def, mk_zero_store_inst_def,
    is_terminator_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
    exec_write2_def, eval_operand_def, mstore_0w_eq_write]
QED

Triviality mm_zero_window_emit_copy:
  c = <| inst_id := id; inst_opcode := CALLDATASIZE;
         inst_operands := []; inst_outputs := [v]; inst_error_msg := NONE; inst_alloc_pin := NONE |> /\
  j = mk_memzero_calldatacopy i g v /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  P c s /\
  u = update_var v (n2w (LENGTH s.vs_call_ctx.cc_calldata)) s /\
  P j (u with vs_inst_idx := SUC s.vs_inst_idx) ==>
  mm_local_safe_exec_prefix P fuel ctx [c;j] s
    ((write_memory_with_expansion (w2n (n2w g.cg_dst : 256 word))
      (REPLICATE (w2n (n2w g.cg_length : 256 word)) 0w) u)
       with vs_inst_idx := SUC (SUC s.vs_inst_idx))
Proof
  strip_tac >>
  simp[mm_local_safe_exec_prefix_def, mk_memzero_calldatacopy_def,
    is_terminator_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
    exec_read0_def, eval_operand_def] >>
  gvs[calldatacopy_past_end_bytes, lookup_var_def, update_var_def,
    mk_memzero_calldatacopy_def,
    finite_mapTheory.FLOOKUP_UPDATE, write_memory_with_expansion_def]
QED

Triviality mm_zero_window_nonvolatile_step:
  state_equiv excluded
    (s with <|vs_memory := t.vs_memory; vs_inst_idx := t.vs_inst_idx|>) t /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  ~is_volatile_memory i /\ ~is_terminator i.inst_opcode /\
  step_inst fuel ctx i s = OK u ==>
  ?v. step_inst fuel ctx i t = OK v /\
    u.vs_memory = s.vs_memory /\ v.vs_memory = t.vs_memory /\
    state_equiv excluded (u with <|vs_memory := v.vs_memory;
                                   vs_inst_idx := v.vs_inst_idx|>) v
Proof
  strip_tac >>
  `i.inst_opcode <> INVOKE /\ ~is_ext_call_op i.inst_opcode /\
   Eff_MEMORY NOTIN read_effects i.inst_opcode /\
   Eff_MEMORY NOTIN write_effects i.inst_opcode` by
    (Cases_on `i.inst_opcode` >>
     fs[is_volatile_memory_def, read_effects_def, write_effects_def,
        is_ext_call_op_def, all_effects_def]) >>
  `step_inst fuel ctx i (s with vs_memory := t.vs_memory) =
   OK (u with vs_memory := t.vs_memory)` by
    (Cases_on `i.inst_opcode = ALLOCA` >- metis_tac[alloca_memory_frame] >>
     `~is_alloca_op i.inst_opcode` by
       (Cases_on `i.inst_opcode` >> fs[is_alloca_op_def]) >>
     irule passSharedFieldTheory.step_inst_mem_frame >> metis_tac[]) >>
  `step_inst fuel ctx i
     (s with <|vs_memory := t.vs_memory; vs_inst_idx := t.vs_inst_idx|>) =
   OK (u with <|vs_memory := t.vs_memory; vs_inst_idx := t.vs_inst_idx|>)` by
    (`step_inst fuel ctx i
        ((s with vs_memory := t.vs_memory) with vs_inst_idx := t.vs_inst_idx) =
      OK ((u with vs_memory := t.vs_memory) with vs_inst_idx := t.vs_inst_idx)` by
       simp[analysisSimProofsBaseTheory.step_inst_idx_indep,
            instIdxIndepTheory.exec_result_map_def] >>
     fs[]) >>
  drule_all step_inst_result_equiv_full >>
  disch_then (qspecl_then [`fuel`,`ctx`] mp_tac) >>
  Cases_on `step_inst fuel ctx i t` >> simp[result_equiv_def] >> strip_tac >>
  rename1 `step_inst fuel ctx i t = OK v` >>
  `u.vs_memory = s.vs_memory /\ v.vs_memory = t.vs_memory` by
    (Cases_on `i.inst_opcode = ALLOCA`
     >- metis_tac[venomMemPropsTheory.step_inst_alloca_preserves_memory,
                  is_alloca_op_def] >>
     `~is_alloca_op i.inst_opcode` by
       (Cases_on `i.inst_opcode` >> fs[is_alloca_op_def]) >>
     metis_tac[passSharedFieldTheory.step_inst_preserves_all]) >>
  `t.vs_inst_idx = v.vs_inst_idx` by
    metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
  gvs[]
QED

Triviality mm_zero_window_copy_operands:
  is_calldatasize_copy dfg i ==>
  i.inst_opcode = CALLDATACOPY /\
  ?dst v len. i.inst_operands = [Lit dst; Var v; Lit len]
Proof
  simp[is_calldatasize_copy_def] >>
  rpt (CASE_TAC >> gvs[]) >>
  gvs[oneline operand_lit_val_def, oneline operand_var_def, AllCaseEqs()] >>
  rename1 `i.inst_operands = [dst; Var _; len]` >>
  Cases_on `dst` >> Cases_on `len` >> simp[]
QED

Triviality mm_zero_window_retained_ceiling:
  state_equiv excluded
    (s with <|vs_memory := t.vs_memory; vs_inst_idx := t.vs_inst_idx|>) t /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  static_mem_ok eom ctx fn i s /\
  (in_revert_forward fn s ==> in_revert_forward fn' t) ==>
  mm_mem_ok L eom ctx fn' i t
Proof
  strip_tac >>
  `inst_mem_ranges i s = inst_mem_ranges i t` by
    (irule o1ContractCfgNormTheory.supply_inst_mem_ranges_cong >>
     fs[state_equiv_def, execution_equiv_def, lookup_var_def] >>
     rpt strip_tac >> Cases_on `op` >>
     gvs[eval_operand_def, lookup_var_def] >> metis_tac[]) >>
  fs[mm_mem_ok_def, mm_static_mem_ok_def] >> metis_tac[]
QED

Triviality mm_zero_window_emitted_copy_ceiling:
  ssa_form fn /\ MEM bb fn.fn_blocks /\ MEM c bb.bb_instructions /\
  c.inst_opcode = CALLDATASIZE /\ MEM v c.inst_outputs /\
  t.vs_current_bb IN L ==>
  mm_mem_ok L eom ctx fn (mk_memzero_calldatacopy i cg v) t
Proof
  strip_tac >>
  `MEM c (fn_insts fn)` by
    metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  drule_all dfgCorrectnessProofTheory.dfg_build_function_defs_complete_proof >>
  disch_then (qx_choose_then `producer` assume_tac) >>
  drule dfgCorrectnessProofTheory.dfg_build_function_correct_proof >>
  strip_tac >>
  `c = producer` by
    (fs[ssa_form_def] >>
     metis_tac[venomWfPropsTheory.distinct_projection_member_eq]) >>
  gvs[mm_mem_ok_def, mm_zero_write_def, mk_memzero_calldatacopy_def,
    is_calldatasize_copy_def, operand_lit_val_def, operand_var_def]
QED

Triviality mm_zero_window_state_after_writes:
  state_equiv excluded
    (s with <|vs_memory := t.vs_memory; vs_inst_idx := t.vs_inst_idx|>) t /\
  (target = t \/ ?v a. v IN excluded /\ target = update_var v a t) ==>
  state_equiv excluded
    (s with <|vs_memory := right; vs_inst_idx := pc|>)
    (target with <|vs_memory := right; vs_inst_idx := pc|>)
Proof
  strip_tac >>
  gvs[state_equiv_def, execution_equiv_def, lookup_var_def, update_var_def,
      finite_mapTheory.FLOOKUP_UPDATE] >>
  rpt strip_tac >> IF_CASES_TAC >> gvs[]
QED

Triviality mm_zero_window_store_operands:
  is_zero_store i ==>
  i.inst_opcode = MSTORE /\
  ?dst. i.inst_operands = [Lit dst; Lit 0w]
Proof
  simp[is_zero_store_def] >>
  rpt (CASE_TAC >> gvs[]) >>
  gvs[oneline operand_lit_val_def, AllCaseEqs()] >>
  rename1 `i.inst_operands = [dst; valop]` >>
  Cases_on `dst` >> Cases_on `valop` >> simp[]
QED

Triviality mm_zero_window_source_store:
  is_zero_store i /\ step_inst fuel ctx i s = OK t ==>
  ?dst. i.inst_operands = [Lit dst; Lit 0w] /\
    t = write_memory_with_expansion (w2n dst) (REPLICATE 32 0w) s
Proof
  strip_tac >> drule mm_zero_window_store_operands >> strip_tac >>
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_write2_def,
      eval_operand_def, mstore_0w_eq_write]
QED

Triviality mm_zero_window_source_copy:
  is_calldatasize_copy dfg i /\
  i.inst_operands = [Lit dst; Var v; Lit len] /\
  lookup_var v s = SOME (n2w (LENGTH s.vs_call_ctx.cc_calldata)) /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) /\
  step_inst fuel ctx i s = OK t ==>
  t = write_memory_with_expansion (w2n dst) (REPLICATE (w2n len) 0w) s
Proof
  strip_tac >> drule mm_zero_window_copy_operands >> strip_tac >>
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, eval_operand_def,
      calldatacopy_past_end_bytes, TAKE_LENGTH_ID_rwt]
QED

Triviality mm_zero_window_log_byte:
  EVERY (\(d,bs). EVERY ($= 0w) bs) ws ==>
  read_byte a
    (FOLDL (\st (d,bs). write_memory_with_expansion d bs st) s ws).vs_memory =
  if ?d bs. MEM (d,bs) ws /\ d <= a /\ a < d + LENGTH bs
    then 0w else read_byte a s.vs_memory
Proof
  strip_tac >> irule write_log_byte >> rpt strip_tac >>
  fs[EVERY_MEM, EVERY_EL, pairTheory.FORALL_PROD] >>
  `a - d < LENGTH bs` by decide_tac >>
  metis_tac[EL_MEM]
QED

Triviality mm_zero_window_log_memory:
  s.vs_memory = t.vs_memory /\
  EVERY (\(d,bs). EVERY ($= 0w) bs) left /\
  EVERY (\(d,bs). EVERY ($= 0w) bs) right /\
  MAX_LIST (MAP (\(d,bs). d + LENGTH bs) left) =
    MAX_LIST (MAP (\(d,bs). d + LENGTH bs) right) /\
  (!a. (?d bs. MEM (d,bs) left /\ d <= a /\ a < d + LENGTH bs) <=>
       (?d bs. MEM (d,bs) right /\ d <= a /\ a < d + LENGTH bs)) ==>
  (FOLDL (\st (d,bs). write_memory_with_expansion d bs st) s left).vs_memory =
  (FOLDL (\st (d,bs). write_memory_with_expansion d bs st) t right).vs_memory
Proof
  strip_tac >>
  simp[LIST_EQ_REWRITE, write_log_length] >>
  qx_gen_tac `n` >> strip_tac >>
  mp_tac (Q.INST [`ws` |-> `left`, `a` |-> `n`] mm_zero_window_log_byte) >>
  mp_tac (Q.INST [`ws` |-> `right`, `a` |-> `n`, `s` |-> `t`]
    mm_zero_window_log_byte) >>
  simp[codegenRelTheory.read_byte_def, write_log_length]
QED

Overload mm_zero_group_geometry[local] =
  ``\addr width g.
    g.cg_dst + g.cg_length =
      MAX_LIST (MAP (\id. addr id + width id) g.cg_inst_ids) /\
    (!a. (g.cg_dst <= a /\ a < g.cg_dst + g.cg_length) <=>
          ?id. MEM id g.cg_inst_ids /\ addr id <= a /\ a < addr id + width id)``

Triviality mm_zero_window_geometry_merge:
  a.cg_dst <= b.cg_dst /\ copy_can_merge a b /\
  mm_zero_group_geometry addr width a /\
  mm_zero_group_geometry addr width b ==>
  mm_zero_group_geometry addr width (copy_merge a b)
Proof
  strip_tac >>
  `(copy_merge a b).cg_dst + (copy_merge a b).cg_length =
   MAX (a.cg_dst + a.cg_length) (b.cg_dst + b.cg_length)` by
    (simp[copy_merge_def, MAX_DEF] >> decide_tac) >>
  conj_tac
  >- (fs[copy_merge_def, MAP_APPEND, MAX_LIST_APPEND, MAX_DEF] >>
      rpt (IF_CASES_TAC >> fs[]) >> decide_tac) >>
  qx_gen_tac `p` >>
  `((copy_merge a b).cg_dst <= p /\
     p < (copy_merge a b).cg_dst + (copy_merge a b).cg_length) <=>
    (a.cg_dst <= p /\ p < a.cg_dst + a.cg_length) \/
    (b.cg_dst <= p /\ p < b.cg_dst + b.cg_length)` by
    (qpat_x_assum `!p. _` kall_tac >>
     qpat_x_assum `!p. _` kall_tac >>
     fs[copy_can_merge_def] >>
     simp[copy_merge_def, MAX_DEF] >>
     rpt (IF_CASES_TAC >> fs[]) >> decide_tac) >>
  pop_assum SUBST1_TAC >>
  fs[copy_merge_def, MEM_APPEND] >>
  metis_tac[]
QED

Triviality mm_zero_window_geometry_coalesce:
  !cs. SORTED (\a b. a.cg_dst <= b.cg_dst) cs /\
  EVERY (mm_zero_group_geometry addr width) cs ==>
  EVERY (mm_zero_group_geometry addr width) (merge_adjacent cs)
Proof
  recInduct merge_adjacent_ind >> simp[merge_adjacent_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `copy_can_merge c1 c2`
  >- (gvs[] >>
      `SORTED (\a b. a.cg_dst <= b.cg_dst) (copy_merge c1 c2::rest)` by
        (gvs[SORTED_EQ, relationTheory.transitive_def, copy_merge_def] >>
         metis_tac[LESS_EQ_TRANS]) >>
      `mm_zero_group_geometry addr width (copy_merge c1 c2)` by
        (irule mm_zero_window_geometry_merge >> gvs[SORTED_DEF]) >>
      first_x_assum irule >> simp[]) >>
  gvs[] >> first_x_assum irule >> gvs[SORTED_DEF]
QED

Theorem mm_zero_scan_group_geometry:
  (!i dst. MEM i bb.bb_instructions /\ is_zero_store i /\
           i.inst_operands = [Lit dst; Lit 0w] ==>
    addr i.inst_id = w2n dst /\ width i.inst_id = 32) /\
  (!i dst v len. MEM i bb.bb_instructions /\ is_calldatasize_copy dfg i /\
           i.inst_operands = [Lit dst; Var v; Lit len] ==>
    addr i.inst_id = w2n dst /\ width i.inst_id = w2n len) ==>
  EVERY (mm_zero_group_geometry addr width) (scan_block_memzero dfg bb).mz_flushed
Proof
  strip_tac >>
  simp[scan_block_memzero_def, memzero_barrier_def] >>
  mp_tac (Q.SPECL [`bb.bb_instructions`,`empty_memzero_state`]
    (Q.INST [`P` |-> `mm_zero_group_geometry addr width`] mm_local_zero_fold_certificate)) >>
  simp[empty_memzero_state_def] >> impl_tac
  >- (conj_tac
      >- (rpt strip_tac >> simp[add_copy_def] >>
          irule mm_zero_window_geometry_coalesce >>
          simp[mm_local_insert_sorted_order] >>
          irule mm_local_insert_every >> simp[]) >>
      simp[EVERY_MEM, copy_memzero_def] >>
      rpt strip_tac >> metis_tac[]) >>
  simp[]
QED

Triviality mm_zero_window_max_bound:
  !xs. MAX_LIST (MAP end_of xs) <= b <=> !x. MEM x xs ==> end_of x <= b
Proof
  Induct >> simp[MAX_LE] >> metis_tac[]
QED

Triviality mm_zero_window_same_write_geometry:
  s.vs_memory = t.vs_memory /\
  EVERY (mm_zero_group_geometry addr width) groups /\
  (!d bs. MEM (d,bs) left <=>
    ?g id. MEM g groups /\ MEM id g.cg_inst_ids /\
      d = addr id /\ bs = REPLICATE (width id) 0w) /\
  (!d bs. MEM (d,bs) right <=>
    ?g. MEM g groups /\ d = g.cg_dst /\ bs = REPLICATE g.cg_length 0w) ==>
  (FOLDL (\st (d,bs). write_memory_with_expansion d bs st) s left).vs_memory =
  (FOLDL (\st (d,bs). write_memory_with_expansion d bs st) t right).vs_memory
Proof
  strip_tac >> irule mm_zero_window_log_memory >> simp[] >>
  simp[EVERY_MEM, pairTheory.FORALL_PROD, PULL_EXISTS, EVERY_REPLICATE] >>
  conj_tac
  >- (gen_tac >> fs[EVERY_MEM] >> metis_tac[]) >>
  `!b. MAX_LIST (MAP (\(d,bs). d + LENGTH bs) left) <= b <=>
           MAX_LIST (MAP (\(d,bs). d + LENGTH bs) right) <= b` suffices_by
    (POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[LESS_EQ_REFL, EQ_LESS_EQ]) >>
  gen_tac >>
  simp[mm_zero_window_max_bound, pairTheory.FORALL_PROD, PULL_EXISTS] >>
  fs[EVERY_MEM] >>
  `!g. MEM g groups ==>
    (g.cg_dst + g.cg_length <= b <=>
     !id. MEM id g.cg_inst_ids ==> addr id + width id <= b)` by
    (rpt strip_tac >> res_tac >> simp[mm_zero_window_max_bound]) >>
  metis_tac[]
QED

Triviality mm_zero_window_barrier_step:
  state_equiv excluded (s with vs_inst_idx := t.vs_inst_idx) t /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  ~is_terminator i.inst_opcode /\ step_inst fuel ctx i s = OK u ==>
  ?v. step_inst fuel ctx i t = OK v /\
      state_equiv excluded (u with vs_inst_idx := v.vs_inst_idx) v
Proof
  strip_tac >>
  `step_inst fuel ctx i (s with vs_inst_idx := t.vs_inst_idx) =
   OK (u with vs_inst_idx := t.vs_inst_idx)` by
    (Cases_on `i.inst_opcode = INVOKE`
     >- simp[analysisSimProofsBaseTheory.invoke_step_inst_idx_OK_only] >>
     simp[analysisSimProofsBaseTheory.step_inst_idx_indep,
          instIdxIndepTheory.exec_result_map_def]) >>
  drule_all step_inst_result_equiv_full >>
  disch_then (qspecl_then [`fuel`,`ctx`] mp_tac) >>
  Cases_on `step_inst fuel ctx i t` >> simp[result_equiv_def] >> strip_tac >>
  rename1 `step_inst fuel ctx i t = OK v` >>
  `v.vs_inst_idx = t.vs_inst_idx` by
    metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
  simp[]
QED

Triviality mm_zero_window_output_ssa:
  ssa_form fn /\ ir_supply_covers_fn supply fn /\
  index < LENGTH fn.fn_blocks /\ bb = EL index fn.fn_blocks /\
  transform_block_memzero_supply dfg supply bb = (bb',supply') ==>
  ssa_form (fn with fn_blocks := LUPDATE bb' index fn.fn_blocks)
Proof
  strip_tac >>
  `fn.fn_blocks = TAKE index fn.fn_blocks ++ bb :: DROP (SUC index) fn.fn_blocks` by
    (qspec_then `index` (qspec_then `fn.fn_blocks` mp_tac)
       rich_listTheory.TAKE_DROP_SUC >> simp[]) >>
  `list_subset (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) supply.irs_used_vars` by
    (simp[fn_insts_def] >> irule mmSupplySsaProofsTheory.mm_outputs_covered_blocks >>
     fs[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
        irSupplyTheory.fn_ir_vars_def]) >>
  qpat_x_assum `_ = TAKE _ _ ++ _ :: _`
    (fn th =>
       qpat_x_assum `ssa_form fn`
         (assume_tac o SIMP_RULE (srw_ss()) [Once th, block_outputs_projection,
           MAP_APPEND, FLAT_APPEND] o REWRITE_RULE [ssa_form_def, fn_insts_def]) >>
       qpat_x_assum `list_subset _ _`
         (assume_tac o SIMP_RULE (srw_ss()) [Once th, block_outputs_projection,
           MAP_APPEND, FLAT_APPEND] o REWRITE_RULE [fn_insts_def])) >>
  drule_all mm_memzero_supply_context_block >> strip_tac >>
  simp[ssa_form_def, fn_insts_def, block_outputs_projection,
       passSharedListTheory.lupdate_take_drop, MAP_APPEND, FLAT_APPEND]
QED

Triviality mm_zero_window_add_ids:
  PERM (mm_local_group_ids (mz.mz_flushed ++
          add_copy mz.mz_copies (copy_memzero dst len [id])))
       (id :: mm_local_group_ids (mz.mz_flushed ++ mz.mz_copies))
Proof
  simp[mm_local_group_ids_append] >>
  irule PERM_TRANS >>
  qexists `mm_local_group_ids mz.mz_flushed ++ id :: mm_local_group_ids mz.mz_copies` >>
  conj_tac
  >- (simp[PERM_APPEND_IFF] >>
      mp_tac (Q.INST [`cs` |-> `mz.mz_copies`,
        `cg` |-> `copy_memzero dst len [id]`] mm_local_add_ids_perm) >>
      simp[mm_local_group_ids_def, copy_memzero_def]) >>
  once_rewrite_tac[PERM_SYM] >>
  simp[PERM_CONS_EQ_APPEND] >>
  qexistsl [`mm_local_group_ids mz.mz_flushed`,
    `mm_local_group_ids mz.mz_copies`] >> simp[]
QED

Triviality mm_zero_window_step_ids:
  next = scan_inst_memzero dfg mz i ==>
  PERM (mm_local_group_ids (next.mz_flushed ++ next.mz_copies))
       ((if is_zero_store i \/ is_calldatasize_copy dfg i then [i.inst_id]
         else []) ++ mm_local_group_ids (mz.mz_flushed ++ mz.mz_copies))
Proof
  strip_tac >> simp[scan_inst_memzero_def] >>
  Cases_on `is_zero_store i`
  >- (drule mm_zero_window_store_operands >> strip_tac >>
      simp[operand_lit_val_def, mm_zero_window_add_ids]) >>
  Cases_on `is_calldatasize_copy dfg i`
  >- (drule mm_zero_window_copy_operands >> strip_tac >>
      simp[operand_lit_val_def, mm_zero_window_add_ids]) >>
  simp[memzero_barrier_def] >> IF_CASES_TAC >> simp[]
QED

Triviality mm_zero_window_fold_ids:
  !xs mz.
  PERM
    (mm_local_group_ids ((FOLDL (scan_inst_memzero dfg) mz xs).mz_flushed ++
                         (FOLDL (scan_inst_memzero dfg) mz xs).mz_copies))
    (MAP (\i. i.inst_id)
       (FILTER (\i. is_zero_store i \/ is_calldatasize_copy dfg i) xs) ++
     mm_local_group_ids (mz.mz_flushed ++ mz.mz_copies))
Proof
  Induct >- simp[] >> map_every qx_gen_tac [`i`,`mz`] >> simp[FOLDL] >>
  irule PERM_TRANS >>
  qexists `MAP (\i. i.inst_id)
      (FILTER (\i. is_zero_store i \/ is_calldatasize_copy dfg i) xs) ++
    mm_local_group_ids
      ((scan_inst_memzero dfg mz i).mz_flushed ++
       (scan_inst_memzero dfg mz i).mz_copies)` >>
  conj_tac >- simp[] >>
  mp_tac (Q.INST [`i` |-> `i`, `mz` |-> `mz`,
    `next` |-> `scan_inst_memzero dfg mz i`] mm_zero_window_step_ids) >>
  Cases_on `is_zero_store i \/ is_calldatasize_copy dfg i` >> simp[] >> strip_tac
  >- (simp[] >> irule PERM_TRANS >>
      qexists `MAP (\i. i.inst_id)
        (FILTER (\i. is_zero_store i \/ is_calldatasize_copy dfg i) xs) ++
        i.inst_id :: mm_local_group_ids (mz.mz_flushed ++ mz.mz_copies)` >>
      conj_tac >- simp[PERM_APPEND_IFF] >>
      once_rewrite_tac[PERM_SYM] >>
      simp[PERM_CONS_EQ_APPEND] >>
      qexistsl [`MAP (\i. i.inst_id)
         (FILTER (\i. is_zero_store i \/ is_calldatasize_copy dfg i) xs)`,
        `mm_local_group_ids (mz.mz_flushed ++ mz.mz_copies)`] >> simp[]) >>
  simp[PERM_APPEND_IFF]
QED

Theorem mm_zero_scan_group_ids:
  PERM (mm_local_group_ids (scan_block_memzero dfg bb).mz_flushed)
       (MAP (\i. i.inst_id)
         (FILTER (\i. is_zero_store i \/ is_calldatasize_copy dfg i)
           bb.bb_instructions))
Proof
  mp_tac (Q.SPECL [`bb.bb_instructions`,`empty_memzero_state`]
    mm_zero_window_fold_ids) >>
  simp[scan_block_memzero_def, memzero_barrier_def, empty_memzero_state_def,
       mm_local_group_ids_def]
QED

Theorem mm_zero_group_edits_selected:
  !groups ns rs.
  ALL_DISTINCT (mm_local_group_ids groups) /\ MEM g groups /\
  MEM id g.cg_inst_ids /\ REVERSE g.cg_inst_ids = rep :: earlier /\
  memzero_group_edits groups = (ns,rs) ==>
  (MEM id ns <=> id <> rep) /\
  ALOOKUP rs id = if id = rep then SOME g else NONE
Proof
  Induct using SNOC_INDUCT >- simp[] >>
  map_every qx_gen_tac [`x`,`ns`,`rs`] >>
  rename1 `memzero_group_edits (SNOC x l) = _` >>
  simp[SNOC_APPEND, mm_local_group_ids_append, ALL_DISTINCT_APPEND] >>
  simp[mm_local_group_ids_def, MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM] >>
  strip_tac >>
  Cases_on `memzero_group_edits l` >>
  rename1 `memzero_group_edits l = (left_ns,left_rs)` >>
  `memzero_group_edits (l ++ [x]) =
    (case REVERSE x.cg_inst_ids of [] => (left_ns,left_rs)
     | r :: rest => (REVERSE rest ++ left_ns,(r,x)::left_rs))` by
    (gvs[memzero_group_edits_def, FOLDL_APPEND]) >>
  Cases_on `g = x`
  >- (`!other. MEM other l ==> ~MEM id other.cg_inst_ids` by
        (rpt strip_tac >>
         `MEM id (FLAT (MAP (\cg. cg.cg_inst_ids) l))` by
           (simp[MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
         metis_tac[]) >>
      drule_all mm_memzero_group_edits_avoids >> strip_tac >>
      `REVERSE x.cg_inst_ids = rep :: earlier /\
       MEM id x.cg_inst_ids` by metis_tac[] >>
      `~MEM rep earlier /\ (id = rep \/ MEM id earlier)` by
        (qpat_x_assum `REVERSE x.cg_inst_ids = rep :: earlier`
           (fn th => mp_tac (AP_TERM ``ALL_DISTINCT:num list -> bool`` th) >>
                     mp_tac (AP_TERM ``MEM (id:num)`` th)) >>
         simp[]) >>
      gvs[MEM_APPEND, MEM_REVERSE, alistTheory.ALOOKUP_def] >>
      metis_tac[]) >>
  `MEM g l` by metis_tac[] >>
  `(MEM id left_ns <=> id <> rep) /\
   ALOOKUP left_rs id = if id = rep then SOME g else NONE` by
    (first_x_assum (qspecl_then [`left_ns`,`left_rs`] mp_tac) >>
     simp[mm_local_group_ids_def]) >>
  `MEM id (FLAT (MAP (\cg. cg.cg_inst_ids) l))` by
    (simp[MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  `~MEM id (REVERSE x.cg_inst_ids)` by simp[] >>
  Cases_on `REVERSE x.cg_inst_ids` >>
  gvs[MEM_APPEND, MEM_REVERSE, alistTheory.ALOOKUP_def]
QED

Overload mm_zero_candidate[local] =
  ``\dfg i. is_zero_store i \/ is_calldatasize_copy dfg i``

Overload mm_zero_source_write[local] =
  ``\addr width dfg i. if mm_zero_candidate dfg i then
    SOME (addr i.inst_id, REPLICATE (width i.inst_id) (0w:word8)) else NONE``

Overload mm_zero_target_write[local] =
  ``\rs i. OPTION_MAP (\g.
    (w2n (n2w g.cg_dst : 256 word),
     REPLICATE (w2n (n2w g.cg_length : 256 word)) (0w:word8)))
    (ALOOKUP rs i.inst_id)``

Triviality mm_zero_window_barrier_cut:
  bb.bb_instructions = pre ++ [b] ++ post /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM cg (scan_block_memzero dfg bb).mz_flushed /\
  is_volatile_memory b /\ ~mm_zero_candidate dfg b /\
  MEM id cg.cg_inst_ids ==>
  (~MEM id (MAP (\i. i.inst_id) pre) /\
   !j. MEM j cg.cg_inst_ids ==> MEM j (MAP (\i. i.inst_id) post)) \/
  (~MEM id (MAP (\i. i.inst_id) post) /\
   !j. MEM j cg.cg_inst_ids ==> MEM j (MAP (\i. i.inst_id) pre))
Proof
  strip_tac >> fs[] >>
  drule_all mm_local_memzero_barrier_localization >>
  `ALL_DISTINCT
     (MAP (\i. i.inst_id) pre ++ [b.inst_id] ++ MAP (\i. i.inst_id) post)` by
    (qpat_x_assum `ALL_DISTINCT (MAP _ bb.bb_instructions)` mp_tac >>
     simp[MAP_APPEND]) >>
  fs[EVERY_MEM, MAP_APPEND, ALL_DISTINCT_APPEND, MEM_APPEND] >>
  metis_tac[]
QED

Triviality mm_zero_window_partition:
  bb.bb_instructions = left ++ middle ++ right /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM cg (scan_block_memzero dfg bb).mz_flushed /\
  MEM i middle /\ MEM i.inst_id cg.cg_inst_ids /\
  ((!j. MEM j left ==> ~mm_zero_candidate dfg j) \/
   ?pre b. left = pre ++ [b] /\
    is_volatile_memory b /\ ~mm_zero_candidate dfg b) /\
  ((!j. MEM j right ==> ~mm_zero_candidate dfg j) \/ ?b post. right = b::post /\
    is_volatile_memory b /\ ~mm_zero_candidate dfg b) ==>
  !id. MEM id cg.cg_inst_ids ==> MEM id (MAP (\i. i.inst_id) middle)
Proof
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  `!j. MEM j bb.bb_instructions /\ MEM j.inst_id cg.cg_inst_ids ==>
     mm_zero_candidate dfg j` by
    (rpt strip_tac >> drule_all mm_local_memzero_group_roles >>
     strip_tac >> metis_tac[all_distinct_map_inv]) >>
  `!j. MEM j left ==> ~MEM j.inst_id cg.cg_inst_ids` by
    (qpat_x_assum `(!j. MEM j left ==> _) \/ _` strip_assume_tac
     >- (rpt strip_tac >>
         `MEM j bb.bb_instructions` by simp[MEM_APPEND] >>
         metis_tac[]) >>
     `bb.bb_instructions = pre ++ [b] ++ (middle ++ right)` by
       fs[APPEND_ASSOC] >>
     drule_all mm_zero_window_barrier_cut >>
     simp[MEM_APPEND, MAP_APPEND, MEM_MAP] >> strip_tac >>
     rpt strip_tac >> res_tac >> fs[MEM_APPEND, MAP_APPEND, ALL_DISTINCT_APPEND] >>
     metis_tac[MEM_MAP]) >>
  `!j. MEM j right ==> ~MEM j.inst_id cg.cg_inst_ids` by
    (qpat_x_assum `(!j. MEM j right ==> _) \/ _` strip_assume_tac
     >- (rpt strip_tac >>
         `MEM j bb.bb_instructions` by simp[MEM_APPEND] >>
         metis_tac[]) >>
     `bb.bb_instructions = (left ++ middle) ++ [b] ++ post` by
       fs[APPEND_ASSOC] >>
     drule_all mm_zero_window_barrier_cut >>
     simp[MEM_APPEND, MAP_APPEND, MEM_MAP] >> strip_tac >>
     rpt strip_tac >> res_tac >> fs[MEM_APPEND, MAP_APPEND, ALL_DISTINCT_APPEND] >>
     metis_tac[MEM_MAP]) >>
  rpt strip_tac >> drule_all mm_local_memzero_group_roles >>
  disch_then (qx_choose_then `j` strip_assume_tac) >>
  `MEM j left \/ MEM j middle \/ MEM j right` by
    (qpat_x_assum `MEM j bb.bb_instructions` mp_tac >> simp[MEM_APPEND, DISJ_ASSOC]) >>
  `MEM j middle` by (res_tac >> gvs[]) >>
  simp[MEM_MAP] >> metis_tac[]
QED

Triviality mm_zero_window_capture_mem:
  MEM (d,bs) (MAP (THE o cap) (FILTER (\i. IS_SOME (cap i)) xs)) <=>
  ?i. MEM i xs /\ cap i = SOME (d,bs)
Proof
  simp[MEM_MAP, MEM_FILTER] >> metis_tac[optionTheory.IS_SOME_EXISTS, optionTheory.THE_DEF]
QED

Triviality mm_zero_scan_candidate:
  MEM i bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) ==>
  (mm_zero_candidate dfg i <=>
   ?g. MEM g (scan_block_memzero dfg bb).mz_flushed /\ MEM i.inst_id g.cg_inst_ids)
Proof
  strip_tac >> eq_tac
  >- (strip_tac >>
      `MEM i.inst_id
         (MAP (\i. i.inst_id) (FILTER (mm_zero_candidate dfg) bb.bb_instructions))` by
        (simp[MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
      mp_tac (Q.INST [`bb` |-> `bb`,`dfg` |-> `dfg`] mm_zero_scan_group_ids) >>
      disch_then (mp_tac o MATCH_MP PERM_MEM_EQ) >>
      disch_then (qspec_then `i.inst_id` mp_tac) >>
      simp[mm_local_group_ids_def, MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  strip_tac >> drule_all mm_local_memzero_group_roles >> strip_tac >>
  metis_tac[all_distinct_map_inv]
QED

Triviality mm_zero_group_lookup:
  ALL_DISTINCT (mm_local_group_ids groups) /\
  memzero_group_edits groups = (ns,rs) ==>
  (ALOOKUP rs id = SOME g <=>
    MEM g groups /\ ?earlier. REVERSE g.cg_inst_ids = id :: earlier)
Proof
  strip_tac >> eq_tac
  >- (strip_tac >>
      `?g'. MEM g' groups /\ MEM id g'.cg_inst_ids` by
        (Cases_on `?g'. MEM g' groups /\ MEM id g'.cg_inst_ids` >- simp[] >>
         `!g'. MEM g' groups ==> ~MEM id g'.cg_inst_ids` by metis_tac[] >>
         drule_all mm_memzero_group_edits_avoids >> simp[]) >>
      `MEM id (REVERSE g'.cg_inst_ids)` by simp[] >>
      Cases_on `REVERSE g'.cg_inst_ids` >> gvs[] >>
      drule_all mm_zero_group_edits_selected >> strip_tac >>
      gvs[AllCaseEqs()]) >>
  strip_tac >>
  `MEM id g.cg_inst_ids` by
    (qpat_x_assum `REVERSE g.cg_inst_ids = _`
       (mp_tac o AP_TERM ``MEM (id:num)``) >> simp[]) >>
  drule_all mm_zero_group_edits_selected >> simp[]
QED

Triviality mm_zero_window_write_logs:
  bb.bb_instructions = left ++ middle ++ right /\
  gs = (scan_block_memzero dfg bb).mz_flushed /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  ALL_DISTINCT (mm_local_group_ids gs) /\
  memzero_group_edits gs = (ns,rs) /\
  EVERY (mm_zero_group_geometry addr width) gs /\
  ((!j. MEM j left ==> ~mm_zero_candidate dfg j) \/
   ?pre b. left = pre ++ [b] /\ is_volatile_memory b /\ ~mm_zero_candidate dfg b) /\
  ((!j. MEM j right ==> ~mm_zero_candidate dfg j) \/
   ?b post. right = b::post /\ is_volatile_memory b /\ ~mm_zero_candidate dfg b) /\
  s.vs_memory = t.vs_memory ==>
  (FOLDL (\st i. case mm_zero_source_write addr width dfg i of
     NONE => st | SOME (d,bs) => write_memory_with_expansion d bs st) s middle).vs_memory =
  (FOLDL (\st i. case mm_zero_target_write rs i of
     NONE => st | SOME (d,bs) => write_memory_with_expansion d bs st) t middle).vs_memory
Proof
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  qabbrev_tac `groups = FILTER (\g. ?i. MEM i middle /\ MEM i.inst_id g.cg_inst_ids) gs` >>
  `!i. MEM i middle ==> MEM i bb.bb_instructions` by simp[MEM_APPEND] >>
  `!g. MEM g groups ==> MEM g gs /\
     (!id. MEM id g.cg_inst_ids ==> MEM id (MAP (\i. i.inst_id) middle))` by
    (simp[Abbr `groups`, MEM_FILTER, PULL_EXISTS] >> rpt strip_tac >>
     `MEM g (scan_block_memzero dfg bb).mz_flushed` by metis_tac[] >>
     drule_all mm_zero_window_partition >> simp[]) >>
  `!g. MEM g groups ==> g.cg_dst < dimword (:256) /\ g.cg_length < dimword (:256)` by
    (rpt strip_tac >>
     `MEM g (scan_block_memzero dfg bb).mz_flushed` by metis_tac[] >>
     drule mm_local_zero_group_word_fields >> simp[]) >>
  pure_rewrite_tac[
    BETA_RULE (Q.INST [`cap` |-> `mm_zero_source_write addr width dfg`]
      (INST_TYPE [alpha |-> ``:instruction``] capture_fold)),
    BETA_RULE (Q.INST [`cap` |-> `mm_zero_target_write rs`]
      (INST_TYPE [alpha |-> ``:instruction``] capture_fold))] >>
  irule mm_zero_window_same_write_geometry >> asm_simp_tac std_ss [] >>
  qexistsl [`addr`,`groups`,`width`] >>
  pure_rewrite_tac[
    BETA_RULE (ISPEC ``mm_zero_source_write addr width dfg``
      (Q.GEN `cap` mm_zero_window_capture_mem)),
    BETA_RULE (ISPEC ``mm_zero_target_write rs``
      (Q.GEN `cap` mm_zero_window_capture_mem))] >>
  `EVERY (mm_zero_group_geometry addr width) groups` by
    (simp[EVERY_MEM] >> fs[EVERY_MEM] >> metis_tac[]) >>
  asm_rewrite_tac[] >> conj_tac
  >- (rpt gen_tac >> simp[] >>
      eq_tac
      >- (strip_tac >> `MEM i bb.bb_instructions` by metis_tac[] >>
          `?g. MEM g gs /\ MEM i.inst_id g.cg_inst_ids` by
            (mp_tac (Q.INST [`dfg` |-> `dfg`,`bb` |-> `bb`,`i` |-> `i`]
               mm_zero_scan_candidate) >> simp[]) >>
          qexistsl [`g`,`i.inst_id`] >> simp[Abbr `groups`, MEM_FILTER] >>
          metis_tac[]) >>
      strip_tac >> `MEM id (MAP (\i. i.inst_id) middle)` by metis_tac[] >>
      pop_assum (qx_choose_then `i` strip_assume_tac o REWRITE_RULE [MEM_MAP]) >>
      `MEM i bb.bb_instructions` by metis_tac[] >>
      `MEM g (scan_block_memzero dfg bb).mz_flushed` by metis_tac[] >>
      mp_tac (Q.INST [`dfg` |-> `dfg`,`bb` |-> `bb`,`i` |-> `i`]
        mm_zero_scan_candidate) >> simp[] >> metis_tac[]) >>
  rpt gen_tac >>
  `!id g. ALOOKUP rs id = SOME g <=>
           MEM g gs /\ ?earlier. REVERSE g.cg_inst_ids = id :: earlier` by
    metis_tac[mm_zero_group_lookup] >>
  simp[optionTheory.OPTION_MAP_EQ_SOME, pairTheory.PAIR_EQ] >>
  eq_tac >> strip_tac
  >- (`MEM i.inst_id g.cg_inst_ids` by
        (qpat_x_assum `REVERSE g.cg_inst_ids = _`
           (mp_tac o AP_TERM ``MEM (i.inst_id:num)``) >> simp[]) >>
      `MEM g groups` by (simp[Abbr `groups`, MEM_FILTER] >> metis_tac[]) >>
      qpat_assum `!g. MEM g groups ==> g.cg_dst < _ /\ _` drule >> strip_tac >>
      qexists `g` >> fs[w2n_n2w, LESS_MOD]) >>
  `?rep earlier. REVERSE g.cg_inst_ids = rep :: earlier` by
    (`?i. MEM i middle /\ MEM i.inst_id g.cg_inst_ids` by
       (qpat_x_assum `MEM g groups` mp_tac >> simp[Abbr `groups`, MEM_FILTER]) >>
     Cases_on `REVERSE g.cg_inst_ids` >> gvs[]) >>
  `MEM rep g.cg_inst_ids` by
    (qpat_x_assum `REVERSE g.cg_inst_ids = _`
       (mp_tac o AP_TERM ``MEM (rep:num)``) >> simp[]) >>
  `MEM rep (MAP (\i. i.inst_id) middle)` by metis_tac[] >>
  pop_assum (qx_choose_then `i` strip_assume_tac o REWRITE_RULE [MEM_MAP]) >>
  qpat_assum `!g. MEM g groups ==> g.cg_dst < _ /\ _` drule >> strip_tac >>
  qexists `i` >> simp[] >> qexists `g` >> fs[w2n_n2w, LESS_MOD] >>
  metis_tac[]
QED

Overload mm_zero_masked[local] =
  ``\excluded s t. state_equiv excluded
      (s with <|vs_memory := t.vs_memory; vs_inst_idx := t.vs_inst_idx|>) t``

Overload mm_zero_apply_write[local] =
  ``\s cap. case cap of NONE => s | SOME (d,bs) => write_memory_with_expansion d bs s``

Triviality mm_zero_window_source_write_step:
  mm_zero_candidate dfg i /\
  step_inst fuel ctx i s = OK u /\
  (!dst. i.inst_operands = [Lit dst; Lit 0w] /\ is_zero_store i ==>
    addr i.inst_id = w2n dst /\ width i.inst_id = 32) /\
  (!dst v len. i.inst_operands = [Lit dst; Var v; Lit len] /\ is_calldatasize_copy dfg i ==>
    addr i.inst_id = w2n dst /\ width i.inst_id = w2n len /\
    lookup_var v s = SOME (n2w (LENGTH s.vs_call_ctx.cc_calldata)) /\
    LENGTH s.vs_call_ctx.cc_calldata < dimword (:256)) ==>
  u = mm_zero_apply_write s (mm_zero_source_write addr width dfg i)
Proof
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  Cases_on `is_zero_store i`
  >- (drule_all mm_zero_window_source_store >> strip_tac >> res_tac >> simp[]) >>
  `is_calldatasize_copy dfg i` by fs[] >>
  drule mm_zero_window_copy_operands >> strip_tac >> res_tac >>
  drule_all mm_zero_window_source_copy >> simp[]
QED

Triviality mm_zero_window_target_write_step:
  apply_memzero_inst_supply ns rs es i = (out,es') /\
  ((MEM i.inst_id ns /\ ALOOKUP rs i.inst_id = NONE) \/
   (~MEM i.inst_id ns /\ IS_SOME (ALOOKUP rs i.inst_id))) /\
  (!v. v NOTIN excluded ==> MEM v es.irs_used_vars) /\
  mm_zero_masked excluded s t /\
  LENGTH t.vs_call_ctx.cc_calldata < dimword (:256) /\
  ssa_form fn' /\ MEM bb' fn'.fn_blocks /\
  (!j. MEM j out ==> MEM j bb'.bb_instructions) /\
  t.vs_current_bb IN L ==>
  ?t'. mm_local_safe_exec_prefix (mm_mem_ok L eom ctx fn') fuel ctx out t t' /\
    mm_zero_masked excluded s t' /\
    t'.vs_memory = (mm_zero_apply_write t (mm_zero_target_write rs i)).vs_memory
Proof
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  qpat_x_assum `(_ /\ ALOOKUP rs i.inst_id = NONE) \/ _` strip_assume_tac
  >- (gvs[apply_memzero_inst_supply_def] >>
      qexists `t with vs_inst_idx := SUC t.vs_inst_idx` >>
      simp[mm_local_safe_exec_prefix_def, mk_nop_from_def,
           is_terminator_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
           mm_mem_ok_def, mm_static_mem_ok_def, unitMemInvTheory.inst_mem_ranges_def,
           contextCodegenRelTheory.source_memory_read_ranges_def,
           codegenRelTheory.source_memory_write_ranges_def] >>
      fs[state_equiv_def, execution_equiv_def, lookup_var_def]) >>
  qpat_x_assum `IS_SOME _` (strip_assume_tac o REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
  rename1 `ALOOKUP rs i.inst_id = SOME g` >>
  Cases_on `g.cg_length = 32`
  >- (`mm_mem_ok L eom ctx fn' (mk_zero_store_inst i g.cg_dst) t` by
        simp[mm_mem_ok_def, mm_zero_write_def, is_zero_store_def,
             mk_zero_store_inst_def, operand_lit_val_def] >>
      qexists `(write_memory_with_expansion (w2n (n2w g.cg_dst : 256 word))
        (REPLICATE 32 0w) t) with vs_inst_idx := SUC t.vs_inst_idx` >>
      gvs[apply_memzero_inst_supply_def] >>
      conj_tac
      >- (mp_tac (Q.INST [`d` |-> `g.cg_dst`,`P` |-> `mm_mem_ok L eom ctx fn'`,
                          `s` |-> `t`,`i` |-> `i`,`fuel` |-> `fuel`,`ctx` |-> `ctx`]
                    mm_zero_window_emit_store) >> simp[]) >>
      simp[write_as_replace] >>
      irule mm_zero_window_state_after_writes >> qexists `t` >> simp[]) >>
  Cases_on `fresh_inst_id es` >>
  rename1 `fresh_inst_id es = (cds_id,es1)` >>
  Cases_on `fresh_ir_var es1` >>
  rename1 `fresh_ir_var es1 = (v,es2)` >>
  `v IN excluded` by
    (drule irSupplyTheory.fresh_ir_var_contract >> strip_tac >>
     gvs[irSupplyTheory.fresh_inst_id_def] >> metis_tac[]) >>
  qabbrev_tac `c = <| inst_id := cds_id; inst_opcode := CALLDATASIZE;
                         inst_operands := []; inst_outputs := [v];
                         inst_error_msg := NONE; inst_alloc_pin := NONE |>` >>
  qabbrev_tac `j = mk_memzero_calldatacopy i g v` >>
  qabbrev_tac `u = update_var v (n2w (LENGTH t.vs_call_ctx.cc_calldata)) t` >>
  `out = [c;j]` by fs[apply_memzero_inst_supply_def, Abbr `c`, Abbr `j`] >>
  `mm_mem_ok L eom ctx fn' c t` by
    simp[Abbr `c`, mm_mem_ok_def, mm_static_mem_ok_def, unitMemInvTheory.inst_mem_ranges_def,
         contextCodegenRelTheory.source_memory_read_ranges_def,
         codegenRelTheory.source_memory_write_ranges_def] >>
  `mm_mem_ok L eom ctx fn' j (u with vs_inst_idx := SUC t.vs_inst_idx)` by
    (simp[Abbr `j`] >> irule mm_zero_window_emitted_copy_ceiling >>
     simp[Abbr `u`, update_var_def] >>
     qexistsl [`bb'`,`c`] >>
     `MEM c bb'.bb_instructions` by metis_tac[MEM] >>
     simp[Abbr `c`]) >>
  `mm_local_safe_exec_prefix (mm_mem_ok L eom ctx fn') fuel ctx [c;j] t
    ((write_memory_with_expansion (w2n (n2w g.cg_dst : 256 word))
      (REPLICATE (w2n (n2w g.cg_length : 256 word)) 0w) u)
      with vs_inst_idx := SUC (SUC t.vs_inst_idx))` by
    (irule mm_zero_window_emit_copy >> simp[] >> qexistsl [`i`,`cds_id`,`v`] >>
     simp[Abbr `c`, Abbr `j`, Abbr `u`]) >>
  qexists `(write_memory_with_expansion (w2n (n2w g.cg_dst : 256 word))
    (REPLICATE (w2n (n2w g.cg_length : 256 word)) 0w) u)
     with vs_inst_idx := SUC (SUC t.vs_inst_idx)` >>
  fs[] >>
  simp[write_as_replace] >>
  conj_tac
  >- (irule mm_zero_window_state_after_writes >> qexists `t` >>
      simp[Abbr `u`] >> metis_tac[]) >>
  simp[Abbr `u`, update_var_def]
QED

Overload mm_zero_hard[local] =
  ``\dfg i. is_volatile_memory i /\ ~mm_zero_candidate dfg i``

Triviality mm_zero_window_mask_update:
  mm_zero_masked excluded ((mm_zero_apply_write s cap) with vs_inst_idx := pc) t <=>
  mm_zero_masked excluded s t
Proof
  Cases_on `cap` >> simp[] >> PairCases_on `x` >> simp[write_as_replace]
QED

Triviality mm_zero_window_candidate_dispatch:
  ALL_DISTINCT (mm_local_group_ids gs) /\
  memzero_group_edits gs = (ns,rs) /\
  MEM g gs /\ MEM id g.cg_inst_ids ==>
  (MEM id ns /\ ALOOKUP rs id = NONE) \/
  (~MEM id ns /\ IS_SOME (ALOOKUP rs id))
Proof
  strip_tac >>
  `MEM id (REVERSE g.cg_inst_ids)` by simp[] >>
  Cases_on `REVERSE g.cg_inst_ids` >> gvs[] >>
  drule_all mm_zero_group_edits_selected >> simp[] >>
  IF_CASES_TAC >> simp[]
QED

Triviality mm_zero_window_step:
  MEM i bb.bb_instructions /\
  gs = (scan_block_memzero dfg bb).mz_flushed /\
  ALL_DISTINCT (MAP (\j. j.inst_id) bb.bb_instructions) /\
  ALL_DISTINCT (mm_local_group_ids gs) /\
  memzero_group_edits gs = (ns,rs) /\
  apply_memzero_inst_supply ns rs es i = (out,es') /\
  (!v. v NOTIN excluded ==> MEM v es.irs_used_vars) /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  mm_zero_masked excluded s t /\
  (mm_zero_hard dfg i ==> s.vs_memory = t.vs_memory) /\
  (~mm_zero_candidate dfg i ==> mm_mem_ok L eom ctx fn' i t) /\
  (mm_zero_candidate dfg i ==>
    u = mm_zero_apply_write s (mm_zero_source_write addr width dfg i)) /\
  LENGTH t.vs_call_ctx.cc_calldata < dimword (:256) /\
  ssa_form fn' /\ MEM bb' fn'.fn_blocks /\
  (!j. MEM j out ==> MEM j bb'.bb_instructions) /\
  t.vs_current_bb IN L /\
  ~is_terminator i.inst_opcode /\
  step_inst fuel ctx i s = OK u ==>
  ?t'. mm_local_safe_exec_prefix (mm_mem_ok L eom ctx fn') fuel ctx out t t' /\
    mm_zero_masked excluded (u with vs_inst_idx := SUC s.vs_inst_idx) t' /\
    (mm_zero_hard dfg i ==> u.vs_memory = t'.vs_memory) /\
    (~mm_zero_hard dfg i ==>
      u.vs_memory = (mm_zero_apply_write s (mm_zero_source_write addr width dfg i)).vs_memory /\
      t'.vs_memory = (mm_zero_apply_write t (mm_zero_target_write rs i)).vs_memory)
Proof
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  Cases_on `mm_zero_candidate dfg i`
  >- (`?g. MEM g gs /\ MEM i.inst_id g.cg_inst_ids` by
        (mp_tac (Q.INST [`dfg` |-> `dfg`,`bb` |-> `bb`,`i` |-> `i`]
          mm_zero_scan_candidate) >> simp[]) >>
      drule_all mm_zero_window_candidate_dispatch >>
      disch_then (ASSUME_TAC) >>
      drule_all mm_zero_window_target_write_step >>
      disch_then (qspecl_then [`fuel`,`eom`,`ctx`] (qx_choose_then `t'` strip_assume_tac)) >>
      `u = mm_zero_apply_write s (mm_zero_source_write addr width dfg i)` by metis_tac[] >>
      qexists `t'` >>
      asm_rewrite_tac[mm_zero_window_mask_update] >>
      gvs[write_as_replace]) >>
  `!es. apply_memzero_inst_supply ns rs es i = ([i],es)` by
    (rpt strip_tac >> fs[] >> irule mm_zero_window_retains >> metis_tac[]) >>
  `out = [i]` by metis_tac[pairTheory.PAIR_EQ] >>
  `ALOOKUP rs i.inst_id = NONE` by
    (`!g. MEM g gs ==> ~MEM i.inst_id g.cg_inst_ids` by
       (mp_tac (Q.INST [`dfg` |-> `dfg`,`bb` |-> `bb`,`i` |-> `i`]
          mm_zero_scan_candidate) >> simp[] >> metis_tac[]) >>
     drule_all mm_memzero_group_edits_avoids >> simp[]) >>
  Cases_on `is_volatile_memory i`
  >- (`s.vs_memory = t.vs_memory` by fs[] >>
      `state_equiv excluded (s with vs_inst_idx := t.vs_inst_idx) t` by
        fs[state_equiv_def, execution_equiv_def, lookup_var_def] >>
      drule_all mm_zero_window_barrier_step >> strip_tac >>
      rename1 `step_inst fuel ctx i t = OK v` >>
      qexists `v with vs_inst_idx := SUC t.vs_inst_idx` >>
      fs[mm_local_safe_exec_prefix_def, state_equiv_def, execution_equiv_def, lookup_var_def] >>
      metis_tac[]) >>
  drule_all mm_zero_window_nonvolatile_step >> strip_tac >>
  rename1 `step_inst fuel ctx i t = OK v` >>
  qexists `v with vs_inst_idx := SUC t.vs_inst_idx` >>
  fs[mm_local_safe_exec_prefix_def, state_equiv_def, execution_equiv_def, lookup_var_def] >>
  metis_tac[]
QED

Triviality mm_zero_window_extend_log:
  u.vs_memory = (mm_zero_apply_write s (cap i)).vs_memory /\
  s.vs_memory =
    (FOLDL (\st j. mm_zero_apply_write st (cap j)) start middle).vs_memory ==>
  u.vs_memory =
    (FOLDL (\st j. mm_zero_apply_write st (cap j)) start (middle ++ [i])).vs_memory
Proof
  Cases_on `cap i` >> gvs[FOLDL_APPEND] >>
  PairCases_on `x` >> gvs[write_as_replace]
QED

Triviality mm_zero_window_emit_prefix:
  k < LENGTH is /\
  f es (EL k is) = (chunk,es') /\
  mm_flat_map_supply f initial (TAKE k is) = (pre ++ out,es) /\
  mm_flat_map_supply f initial is = (all,fin) ==>
  mm_flat_map_supply f initial (TAKE (SUC k) is) = (pre ++ out ++ chunk,es') /\
  (!j. MEM j chunk ==> MEM j all)
Proof
  strip_tac >>
  `TAKE (SUC k) is = TAKE k is ++ [EL k is]` by
    simp[rich_listTheory.TAKE_SUC, rich_listTheory.DROP_EL_CONS] >>
  `mm_flat_map_supply f es [EL k is] = (chunk,es')` by
    simp[mm_flat_map_supply_def] >>
  drule_all mm_local_flat_map_supply_append >> simp[] >> strip_tac >>
  `mm_flat_map_supply f initial (TAKE (SUC k) is) = (pre ++ out ++ chunk,es')` by simp[] >>
  qpat_x_assum `TAKE (SUC k) is = _` kall_tac >>
  Cases_on `mm_flat_map_supply f es' (DROP (SUC k) is)` >>
  drule_all mm_local_flat_map_supply_append >> simp[TAKE_DROP] >>
  strip_tac >> gvs[MEM_APPEND] >> metis_tac[MEM_APPEND]
QED

Triviality mm_zero_window_same_after_assigns:
  !xs es out es' p q.
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  memzero_group_edits (scan_block_memzero dfg bb).mz_flushed = (ns,rs) /\
  EVERY (\i. MEM i bb.bb_instructions /\ inst_wf i /\
    !v. MEM (Var v) i.inst_operands ==> v IN P) xs /\
  (!v. v IN P ==> MEM v es.irs_used_vars) /\
  (!v. p = Var v ==> v IN P) /\ (!v. q = Var v ==> v IN P) /\
  mm_flat_map_supply (apply_memzero_inst_supply ns rs) es xs = (out,es') /\
  same_after_assigns (REVERSE xs) p q ==>
  same_after_assigns (REVERSE out) p q
Proof
  Induct using SNOC_INDUCT >- simp[mm_flat_map_supply_def] >>
  rpt gen_tac >> strip_tac >> Cases_on `p = q`
  >- simp[contextCodegenRelPropsTheory.same_after_assigns_refl] >>
  fs[SNOC_APPEND, EVERY_APPEND] >>
  rename1 `mm_flat_map_supply _ es (xs ++ [i]) = _` >>
  Cases_on `mm_flat_map_supply (apply_memzero_inst_supply ns rs) es xs` >>
  rename1 `mm_flat_map_supply _ es xs = (pre,sm)` >>
  Cases_on `apply_memzero_inst_supply ns rs sm i` >>
  rename1 `apply_memzero_inst_supply ns rs sm i = (chunk,se)` >>
  `out = pre ++ chunk /\ es' = se` by
    (`mm_flat_map_supply (apply_memzero_inst_supply ns rs) sm [i] = (chunk,se)` by
       simp[mm_flat_map_supply_def] >>
     drule_all mm_local_flat_map_supply_append >> simp[]) >>
  `!v. v IN P ==> MEM v sm.irs_used_vars` by
    (drule_at (Pat `mm_flat_map_supply _ es xs = _`)
       (Q.ISPEC `venomInst$inst_uses` mm_local_list_old_vars) >>
     simp[] >>
     (impl_tac >- metis_tac[mm_local_memzero_old_use]) >>
     strip_tac >> metis_tac[]) >>
  Cases_on `i.inst_outputs = []`
  >- (`same_after_assigns (REVERSE chunk ++ REVERSE pre) p q =
       same_after_assigns (REVERSE pre) p q` by
        (irule mm_local_zero_no_output_recognition >> metis_tac[]) >>
      `same_after_assigns (REVERSE xs) p q` by
        (Cases_on `p` >> Cases_on `q` >>
         gvs[REVERSE_APPEND, contextCodegenRelTheory.same_after_assigns_def,
             contextCodegenRelTheory.step_back_assign_def]) >>
      gvs[REVERSE_APPEND] >> first_x_assum irule >> metis_tac[]) >>
  `~is_zero_store i /\ ~is_calldatasize_copy dfg i` by
    (Cases_on `is_zero_store i`
     >- (drule mm_zero_window_store_operands >> strip_tac >>
         fs[inst_wf_def]) >>
     Cases_on `is_calldatasize_copy dfg i` >> fs[] >>
     drule mm_zero_window_copy_operands >> strip_tac >>
     fs[inst_wf_def]) >>
  `chunk = [i] /\ se = sm` by
    (drule_all mm_zero_window_retains >>
     disch_then (qspec_then `sm` mp_tac) >> gvs[]) >>
  gvs[REVERSE_APPEND, contextCodegenRelTheory.same_after_assigns_def] >>
  Cases_on `step_back_assign i p` >- gvs[] >>
  Cases_on `step_back_assign i q` >- gvs[] >> gvs[] >>
  rename1 `step_back_assign i p = SOME p1` >>
  rename1 `step_back_assign i q = SOME q1` >>
  `(!v. p1 = Var v ==> v IN P) /\
   (!v. q1 = Var v ==> v IN P)` by
    (qpat_x_assum `!es out es' p q. _` kall_tac >>
     metis_tac[contextCodegenRelPropsTheory.step_back_assign_preserves_vars]) >>
  first_x_assum irule >> metis_tac[]
QED

Theorem mm_zero_window_threaded_chunks:
  (!r. R r r) /\ (!r s t. R r s /\ R s t ==> R r t) /\ (!r i. R r (SND (f r i))) ==>
  !xs supply. ALL_DISTINCT xs ==>
  ?chunk.
    (!i. MEM i xs ==> ?es. R supply es /\ chunk i = FST (f es i)) /\
    (!k. FST (mm_flat_map_supply f supply (TAKE k xs)) =
         FLAT (MAP chunk (TAKE k xs)))
Proof
  strip_tac >> Induct_on `xs` >- simp[mm_flat_map_supply_def] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `f supply h` >>
  rename1 `f supply h = (head,next)` >>
  qpat_assum `!supply. ALL_DISTINCT xs ==> _` (qspec_then `next` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `tail` strip_assume_tac) >>
  qexists `\i. if i = h then head else tail i` >>
  conj_tac
  >- (gen_tac >> Cases_on `i = h` >> simp[]
      >- (qexists `supply` >> simp[]) >>
      `R supply next` by metis_tac[pairTheory.SND] >> metis_tac[]) >>
  Cases >> simp[mm_flat_map_supply_def, TAKE_def] >>
  rename1 `TAKE k xs` >>
  `MAP (\i. if i = h then head else tail i) (TAKE k xs) = MAP tail (TAKE k xs)` by
    (irule MAP_CONG >> simp[] >> metis_tac[MEM_TAKE]) >>
  Cases_on `mm_flat_map_supply f next (TAKE k xs)` >>
  qpat_assum `!k. FST _ = _` (qspec_then `k` mp_tac) >>
  qpat_assum `mm_flat_map_supply f next (TAKE k xs) = _`
    (fn fold => qpat_assum `MAP _ (TAKE k xs) = MAP tail _`
       (fn chunks => simp[NoAsms, fold, chunks]))
QED

Theorem mm_zero_window_revert_forward:
  ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  index < LENGTH fn.fn_blocks /\ bb = EL index fn.fn_blocks /\
  bb'.bb_label = bb.bb_label /\
  EVERY (\i. inst_wf i /\ !v. MEM (Var v) i.inst_operands ==>
            MEM v supply.irs_used_vars) bb.bb_instructions /\
  memzero_group_edits (scan_block_memzero dfg bb).mz_flushed = (ns,rs) /\
  f = apply_memzero_inst_supply ns rs /\
  mm_flat_map_supply f supply bb.bb_instructions = (bb'.bb_instructions,supply') /\
  mm_flat_map_supply f supply (TAKE k bb.bb_instructions) = (pre,es) /\
  s.vs_current_bb = bb.bb_label /\ s.vs_inst_idx = k /\
  t.vs_current_bb = bb.bb_label /\ t.vs_inst_idx = LENGTH pre /\
  in_revert_forward fn s ==>
  in_revert_forward (fn with fn_blocks := LUPDATE bb' index fn.fn_blocks) t
Proof
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  `ALL_DISTINCT bb.bb_instructions` by metis_tac[ALL_DISTINCT_MAP] >>
  mp_tac (Q.INST [`R` |-> `\a b. T`,`f` |-> `f`] (INST_TYPE [alpha |-> ``:ir_supply``, beta |-> ``:instruction``,
        gamma |-> ``:instruction``] mm_zero_window_threaded_chunks)) >> simp[NoAsms] >>
  disch_then (qspecl_then [`bb.bb_instructions`,`supply`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `chunk` (EVERY o map ASSUME_TAC o CONJUNCTS)) >>
  `bb'.bb_instructions = FLAT (MAP chunk bb.bb_instructions) /\
   pre = FLAT (MAP chunk (TAKE k bb.bb_instructions))` by
    (conj_tac >| [qpat_assum `!k. FST _ = _` (qspec_then `LENGTH bb.bb_instructions` mp_tac),
                qpat_assum `!k. FST _ = _` (qspec_then `k` mp_tac)] >>
     simp[NoAsms] >> metis_tac[pairTheory.FST]) >>
  MATCH_MP_TAC (BETA_RULE (Q.INST [`P` |-> `\v. MEM v supply.irs_used_vars`,
    `bb` |-> `bb`,`bb'` |-> `bb'`,`chunk` |-> `chunk`,`fn` |-> `fn`,`index` |-> `index`,
    `n` |-> `k`,`pre` |-> `pre`,`s` |-> `s`,`t` |-> `t`]
    mm_local_in_revert_forward_transport)) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (qpat_assum `EVERY _ bb.bb_instructions` mp_tac >> simp[NoAsms]) >>
  conj_tac
  >- (qx_gen_tac `i` >> strip_tac >>
      qpat_assum `!i. MEM i bb.bb_instructions ==> ?es. _` (qspec_then `i` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qx_choose_then `cursor` SUBST1_TAC) >>
      `apply_memzero_inst_supply ns rs cursor i = ([i],cursor)` by
        (irule (Q.INST [`supply` |-> `cursor`] mm_zero_window_retains) >>
         fs[is_zero_store_def, is_calldatasize_copy_def] >> metis_tac[]) >>
      asm_rewrite_tac[] >> simp[NoAsms]) >>
  conj_tac
  >- (map_every qx_gen_tac [`j`,`p`,`q`] >> strip_tac >>
      Cases_on `mm_flat_map_supply f supply (TAKE j bb.bb_instructions)` >>
      rename1 `mm_flat_map_supply f supply (TAKE j bb.bb_instructions) = (pr,sj)` >>
      `FLAT (MAP chunk (TAKE j bb.bb_instructions)) = pr` by
        (qpat_assum `!k. FST _ = _` (qspec_then `j` mp_tac) >>
         qpat_assum `mm_flat_map_supply f supply (TAKE j bb.bb_instructions) = _`
           (fn th => simp[NoAsms, th])) >>
      pop_assum SUBST1_TAC >>
      mp_tac (Q.SPECL [`TAKE j bb.bb_instructions`,`supply`,`pr`,`sj`,`p`,`q`]
        (Q.INST [`P` |-> `\v. MEM v supply.irs_used_vars`,`bb` |-> `bb`,
          `dfg` |-> `dfg`,`ns` |-> `ns`,`rs` |-> `rs`] mm_zero_window_same_after_assigns)) >>
      simp[EVERY_MEM] >> fs[EVERY_MEM] >> metis_tac[MEM_TAKE]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality mm_zero_window_stop_retains:
  (is_terminator i.inst_opcode \/ ~(?u. step_inst fuel ctx i s = OK u)) /\
  (~(?err. dft_exec_suffix fuel ctx [i] s = Error err) \/
   (inst_wf i /\ EVERY (\op. IS_SOME (eval_operand op s)) i.inst_operands)) ==>
  ~mm_zero_candidate dfg i
Proof
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  strip_tac
  >- (drule mm_zero_window_store_operands >> strip_tac >>
      gvs[is_terminator_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
          exec_write2_def, eval_operand_def]) >>
  drule mm_zero_window_copy_operands >> strip_tac >>
  gvs[is_terminator_def, step_inst_non_invoke, step_inst_base_opcode_eqs,
      eval_operand_def, dft_exec_suffix_def] >>
  Cases_on `lookup_var v s` >> gvs[venomStateTheory.eval_operand_def]
QED

Triviality mm_zero_window_stop:
  mm_zero_masked excluded s t /\
  (is_terminator i.inst_opcode \/ i.inst_opcode = INVOKE ==> s.vs_memory = t.vs_memory) /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  (is_terminator i.inst_opcode \/ ~(?u. step_inst fuel ctx i s = OK u)) ==>
  (is_terminator i.inst_opcode \/ ~(?u. step_inst fuel ctx i t = OK u)) /\
  lift_result
    (\u v. state_equiv excluded (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (execution_equiv excluded) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
    (dft_exec_suffix fuel ctx [i] s) (dft_exec_suffix fuel ctx [i] t)
Proof
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  Cases_on `is_terminator i.inst_opcode`
  >- (`s.vs_memory = t.vs_memory` by fs[] >>
      `i.inst_opcode <> INVOKE` by metis_tac[is_terminator_def] >>
      `state_equiv excluded (s with vs_inst_idx := t.vs_inst_idx) t` by
        fs[state_equiv_def, execution_equiv_def, lookup_var_def] >>
      drule_all (BETA_RULE (Q.INST [`H` |-> `\_. s`,`pc` |-> `t.vs_inst_idx`]
        state_terminator_result)) >> strip_tac >>
      Cases_on `step_inst fuel ctx i s` >>
      Cases_on `step_inst fuel ctx i t` >>
      gvs[lift_result_def,dft_exec_suffix_def,revert_equiv_def] >>
      rpt (IF_CASES_TAC >> gvs[lift_result_def]) >>
      gvs[step_inst_non_invoke, lift_result_def, revert_equiv_def, state_equiv_def, execution_equiv_def,
        stateFrameTheory.execution_frame_def] >>
      metis_tac[passSharedFrameTheory.step_inst_base_abort_requests]) >>
  `~(?u. step_inst fuel ctx i s = OK u)` by fs[] >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (`s.vs_memory = t.vs_memory` by fs[] >>
      `state_equiv excluded (s with vs_inst_idx := t.vs_inst_idx) t` by
        fs[state_equiv_def, execution_equiv_def, lookup_var_def] >>
      `result_equiv excluded (step_inst fuel ctx i (s with vs_inst_idx := t.vs_inst_idx))
        (step_inst fuel ctx i t)` by
        (irule execEquivProofsTheory.step_inst_result_equiv_full >> simp[]) >>
      Cases_on `step_inst fuel ctx i s` >>
      Cases_on `step_inst fuel ctx i t` >>
      gvs[analysisSimProofsBaseTheory.invoke_step_inst_idx_OK_only,
        result_equiv_def, lift_result_def, dft_exec_suffix_def, execution_equiv_def,
        stateFrameTheory.execution_frame_def]) >>
  Cases_on `step_inst fuel ctx i s` >> gvs[]
  >- (drule opcodeClassTheory.step_inst_halt_opcodes >> strip_tac >>
      gvs[is_terminator_def])
  >- (drule_all (BETA_RULE (Q.INST [`H` |-> `\_. s`] state_noninvoke_abort)) >> strip_tac >>
      gvs[step_inst_non_invoke,dft_exec_suffix_def,lift_result_def,revert_equiv_def] >>
      fs[state_equiv_def,execution_equiv_def,stateFrameTheory.execution_frame_def] >>
      metis_tac[passSharedFrameTheory.step_inst_base_abort_requests])
  >- (gvs[step_inst_non_invoke] >>
      drule opcodeClassTheory.step_inst_base_intret_opcodes >> strip_tac >>
      gvs[is_terminator_def]) >>
  `?err. step_inst fuel ctx i (s with vs_memory := t.vs_memory) = Error err` by
    (Cases_on `~is_alloca_op i.inst_opcode /\ ~is_ext_call_op i.inst_opcode /\
                Eff_MEMORY NOTIN read_effects i.inst_opcode /\
                Eff_MEMORY NOTIN write_effects i.inst_opcode`
     >- metis_tac[passSharedFieldTheory.step_inst_mem_error_frame] >>
     gvs[step_inst_non_invoke] >>
     rename1 `step_inst_base i s = Error err` >> qexists_tac `err` >>
     `!ops. eval_operands ops (s with vs_memory := t.vs_memory) = eval_operands ops s` by
       (Induct >> simp[venomStateTheory.eval_operands_def,venomMemPropsTheory.eval_operand_with_memory]) >>
     Cases_on `i.inst_opcode` >>
     gvs[is_terminator_def,is_alloca_op_def,is_ext_call_op_def,
         read_effects_def,write_effects_def,all_effects_def,empty_effects_def] >>
     stepInstBaseLib.with_opcode_clause gvs >>
     gvs[exec_pure1_def,exec_pure2_def,exec_pure3_def,exec_read0_def,exec_gas_def,
       exec_read1_def,exec_write2_def,exec_alloca_def,exec_ext_call_def,exec_delegatecall_def,
       exec_create_def,venomMemPropsTheory.eval_operand_with_memory] >>
     qpat_x_assum `_ = Error _` mp_tac
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]) >>
  `result_equiv excluded
    (step_inst fuel ctx i (s with <|vs_memory := t.vs_memory; vs_inst_idx := t.vs_inst_idx|>))
    (step_inst fuel ctx i t)` by
    (irule execEquivProofsTheory.step_inst_result_equiv_full >> simp[]) >>
  `step_inst fuel ctx i (s with <|vs_memory := t.vs_memory; vs_inst_idx := t.vs_inst_idx|>) = Error err` by
    (`s with <|vs_memory := t.vs_memory; vs_inst_idx := t.vs_inst_idx|> =
      (s with vs_memory := t.vs_memory) with vs_inst_idx := t.vs_inst_idx` by
       simp[venomStateTheory.venom_state_component_equality] >>
     pop_assum (fn th => pure_rewrite_tac[th]) >>
     simp[analysisSimProofsBaseTheory.step_inst_idx_indep,instIdxIndepTheory.exec_result_map_def]) >>
  Cases_on `step_inst fuel ctx i t` >> gvs[result_equiv_def,lift_result_def,dft_exec_suffix_def]
QED

Overload mm_zero_left_cut[local] =
  ``\dfg xs. (!j. MEM j xs ==> ~mm_zero_candidate dfg j) \/
     ?pre b. xs = pre ++ [b] /\ mm_zero_hard dfg b``

Overload mm_zero_right_cut[local] =
  ``\dfg xs. (!j. MEM j xs ==> ~mm_zero_candidate dfg j) \/
     ?b post. xs = b::post /\ mm_zero_hard dfg b``

Overload mm_zero_window_memory[local] =
  ``\cap st xs. (FOLDL (\u i. mm_zero_apply_write u (cap i)) st xs).vs_memory``

Triviality mm_zero_window_close_at:
  k <= LENGTH bb.bb_instructions /\
  TAKE k bb.bb_instructions = left ++ middle /\
  mm_zero_left_cut dfg left /\
  mm_zero_right_cut dfg (DROP k bb.bb_instructions) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  ALL_DISTINCT (mm_local_group_ids (scan_block_memzero dfg bb).mz_flushed) /\
  memzero_group_edits (scan_block_memzero dfg bb).mz_flushed = (ns,rs) /\
  EVERY (mm_zero_group_geometry addr width) (scan_block_memzero dfg bb).mz_flushed /\
  sl.vs_memory = tl.vs_memory /\
  s.vs_memory = mm_zero_window_memory (mm_zero_source_write addr width dfg) sl middle /\
  t.vs_memory = mm_zero_window_memory (mm_zero_target_write rs) tl middle ==>
  s.vs_memory = t.vs_memory
Proof
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  `bb.bb_instructions = left ++ middle ++ DROP k bb.bb_instructions` by
    metis_tac[TAKE_DROP, APPEND_ASSOC] >>
  qpat_x_assum `s.vs_memory = _` SUBST1_TAC >>
  qpat_x_assum `t.vs_memory = _` SUBST1_TAC >>
  mp_tac (Q.INST [`bb` |-> `bb`,`left` |-> `left`,`middle` |-> `middle`,
    `right` |-> `DROP k bb.bb_instructions`,
    `gs` |-> `(scan_block_memzero dfg bb).mz_flushed`,`ns` |-> `ns`,`rs` |-> `rs`,
    `dfg` |-> `dfg`,`addr` |-> `addr`,`width` |-> `width`,`s` |-> `sl`,`t` |-> `tl`]
    mm_zero_window_write_logs) >> simp[]
QED

Triviality mm_zero_window_prefix:
  is = bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) is) /\
  gs = (scan_block_memzero dfg bb).mz_flushed /\
  ALL_DISTINCT (mm_local_group_ids gs) /\
  memzero_group_edits gs = (ns,rs) /\
  EVERY (mm_zero_group_geometry addr width) gs /\
  f = apply_memzero_inst_supply ns rs /\
  mm_flat_map_supply f supply is = (bb'.bb_instructions,fin) /\
  mm_flat_map_supply f supply (TAKE h is) = (pre,supply) /\
  mm_zero_left_cut dfg (TAKE h is) /\
  h <= n /\ n < LENGTH is /\
  t0.vs_inst_idx = LENGTH pre /\ state_equiv excluded (H h) t0 /\
  ssa_form fn' /\ MEM bb' fn'.fn_blocks /\
  (!v. v NOTIN excluded ==> MEM v supply.irs_used_vars) /\
  (!k. h <= k /\ k <= n ==> (H k).vs_inst_idx = k /\
      (H k).vs_current_bb IN L /\
      LENGTH (H k).vs_call_ctx.cc_calldata < dimword (:256)) /\
  (!i v. MEM i is /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  (!k. h <= k /\ k < n ==> ~is_terminator (EL k is).inst_opcode /\
    ?u. step_inst fuel ctx (EL k is) (H k) = OK u /\
        H (SUC k) = u with vs_inst_idx := SUC k /\
        (mm_zero_candidate dfg (EL k is) ==>
          u = mm_zero_apply_write (H k) (mm_zero_source_write addr width dfg (EL k is)))) /\
  (!k out es t. h <= k /\ k <= n /\
    mm_flat_map_supply f supply (TAKE k is) = (pre ++ out,es) /\
    mm_zero_masked excluded (H k) t /\ t.vs_inst_idx = LENGTH (pre ++ out) /\
    ~mm_zero_candidate dfg (EL k is) ==>
    mm_mem_ok L eom ctx fn' (EL k is) t) ==>
  ?out es t.
    mm_flat_map_supply f supply (TAKE n is) = (pre ++ out,es) /\
    mm_local_safe_exec_prefix (mm_mem_ok L eom ctx fn') fuel ctx out t0 t /\
    t.vs_inst_idx = LENGTH (pre ++ out) /\
    mm_zero_masked excluded (H n) t /\
    (mm_zero_right_cut dfg (DROP n is) ==> (H n).vs_memory = t.vs_memory)
Proof
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  `!m. h + m <= n ==>
     ?out es t left middle sl tl.
       mm_flat_map_supply f supply (TAKE (h + m) is) = (pre ++ out,es) /\
       mm_local_safe_exec_prefix (mm_mem_ok L eom ctx fn') fuel ctx out t0 t /\
       t.vs_inst_idx = LENGTH (pre ++ out) /\
       mm_zero_masked excluded (H (h + m)) t /\
       TAKE (h + m) is = left ++ middle /\ mm_zero_left_cut dfg left /\
       sl.vs_memory = tl.vs_memory /\
       (H (h + m)).vs_memory =
         mm_zero_window_memory (mm_zero_source_write addr width dfg) sl middle /\
       t.vs_memory = mm_zero_window_memory (mm_zero_target_write rs) tl middle` by
    (Induct
     >- (strip_tac >>
         qexistsl [`[]`,`supply`,`t0`,`TAKE h is`,`[]`,`H h`,`t0`] >>
         simp[NoAsms, mm_local_safe_exec_prefix_def] >>
         asm_rewrite_tac[] >>
         qpat_x_assum `state_equiv excluded (H h) t0` mp_tac >>
         simp[NoAsms, state_equiv_def, execution_equiv_def, lookup_var_def] >>
         metis_tac[]) >>
     strip_tac >>
     qabbrev_tac `k = h + m` >>
     `h <= k /\ k < n /\ k < LENGTH is /\ h + SUC m = SUC k` by
       (qpat_assum `Abbrev (k = _)`
          (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >> decide_tac) >>
     `k <= n` by decide_tac >>
     qpat_x_assum `((k:num) <= n ==> ?out es t left middle sl tl. _)`
       (qx_choosel_then [`out`,`es`,`t`,`left`,`middle`,`sl`,`tl`]
          (EVERY o map ASSUME_TAC o CONJUNCTS) o (fn th => MP th (ASSUME ``(k:num) <= n``))) >>
     qabbrev_tac `i = EL k is` >>
     `MEM i is` by simp[Abbr `i`, EL_MEM] >>
     qpat_x_assum `!k. h <= k /\ k < n ==> _`
       (qspec_then `k` mp_tac) >>
     simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev (i = EL k is)``))] >>
     strip_tac >>
     `(H k).vs_inst_idx = k /\ (H k).vs_current_bb IN L /\
       LENGTH (H k).vs_call_ctx.cc_calldata < dimword (:256)` by metis_tac[LESS_IMP_LESS_OR_EQ] >>
     `t.vs_current_bb IN L /\ LENGTH t.vs_call_ctx.cc_calldata < dimword (:256)` by
       (qpat_assum `mm_zero_masked excluded (H k) t`
          (strip_assume_tac o SIMP_RULE (srw_ss()) [state_equiv_def, execution_equiv_def]) >>
        metis_tac[]) >>
     `!v. v NOTIN excluded ==> MEM v es.irs_used_vars` by
       (mp_tac (Q.SPECL [`apply_memzero_inst_supply ns rs`,`TAKE k is`,
           `supply`,`pre ++ out`,`es`] (Q.ISPEC `venomInst$inst_uses` mm_local_list_old_vars)) >>
        `mm_flat_map_supply (apply_memzero_inst_supply ns rs) supply (TAKE k is) =
            (pre ++ out,es)` by metis_tac[] >>
        asm_rewrite_tac[] >>
        (impl_tac >- metis_tac[mm_local_memzero_old_use]) >>
        strip_tac >> metis_tac[]) >>
     Cases_on `f es i` >>
     rename1 `f es i = (chunk,es')` >>
     `mm_flat_map_supply f supply (TAKE (SUC k) is) = (pre ++ out ++ chunk,es') /\
      (!j. MEM j chunk ==> MEM j bb'.bb_instructions)` by
       (irule mm_zero_window_emit_prefix >> simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
          (ASSUME ``Abbrev (i = EL k is)``))] >> metis_tac[]) >>
     `TAKE (SUC k) is = TAKE k is ++ [i] /\ DROP k is = i :: DROP (SUC k) is` by
       (qpat_assum `Abbrev (i = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        qpat_assum `k < LENGTH is` mp_tac >>
        simp[NoAsms, arithmeticTheory.ADD1, rich_listTheory.TAKE_EL_SNOC,
             SNOC_APPEND, rich_listTheory.DROP_EL_CONS]) >>
     `mm_zero_hard dfg i ==> (H k).vs_memory = t.vs_memory` by
       (disch_tac >>
        `k <= LENGTH is` by decide_tac >>
        irule mm_zero_window_close_at >>
        qexistsl [`addr`,`bb`,`dfg`,`k`,`left`,`middle`,`ns`,`rs`,`sl`,`tl`,`width`] >>
        qpat_x_assum `is = _` SUBST_ALL_TAC >>
        qpat_x_assum `gs = _` SUBST_ALL_TAC >>
        asm_rewrite_tac[] >>
        disj2_tac >> qexistsl [`i`,`DROP (SUC k) bb.bb_instructions`] >>
        qpat_assum `mm_zero_hard dfg i` mp_tac >> simp[NoAsms]) >>
     `~mm_zero_candidate dfg i ==> mm_mem_ok L eom ctx fn' i t` by
       (strip_tac >> qpat_x_assum `!k out es t. _` (qspecl_then [`k`,`out`,`es`,`t`] mp_tac) >>
        simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev (i = EL k is)``))] >>
        metis_tac[]) >>
     `apply_memzero_inst_supply ns rs es i = (chunk,es')` by metis_tac[] >>
     `!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded` by metis_tac[] >>
     `MEM i bb.bb_instructions /\ ALL_DISTINCT (MAP (\j. j.inst_id) bb.bb_instructions)` by
       metis_tac[] >>
     `mm_zero_candidate dfg i ==>
        u = mm_zero_apply_write (H k) (mm_zero_source_write addr width dfg i)` by
       (qpat_assum `mm_zero_candidate dfg i ==> u = _` mp_tac >> simp[NoAsms]) >>
     drule_all mm_zero_window_step >>
     disch_then (qx_choose_then `t'` (EVERY o map ASSUME_TAC o CONJUNCTS)) >>
     `mm_local_safe_exec_prefix (mm_mem_ok L eom ctx fn') fuel ctx (out ++ chunk) t0 t'` by
       (simp[mm_local_safe_exec_prefix_append] >> metis_tac[]) >>
     `t'.vs_inst_idx = LENGTH (pre ++ out ++ chunk)` by
       (drule mm_local_safe_exec_prefix_erase >>
        disch_then (mp_tac o MATCH_MP mm_local_exec_prefix_cursor) >> simp[]) >>
     `mm_zero_masked excluded (H (SUC k)) t'` by
       (qpat_assum `H (SUC k) = _` SUBST1_TAC >>
        qpat_assum `mm_zero_masked excluded (u with vs_inst_idx := _) t'` mp_tac >>
        simp[NoAsms]) >>
     qpat_x_assum `h + SUC m = SUC k` SUBST1_TAC >>
     `mm_flat_map_supply f supply (TAKE (SUC k) is) =
        (pre ++ (out ++ chunk),es') /\
      t'.vs_inst_idx = LENGTH (pre ++ (out ++ chunk))` by
       (rewrite_tac[APPEND_ASSOC] >> asm_rewrite_tac[]) >>
     qpat_x_assum `f = apply_memzero_inst_supply ns rs` SUBST_ALL_TAC >>
     qexistsl [`out ++ chunk`,`es'`,`t'`] >>
     qpat_x_assum `is = _` (fn th => pure_rewrite_tac [GSYM th]) >>
     Cases_on `mm_zero_hard dfg i`
     >- (qexistsl [`TAKE k is ++ [i]`,`[]`,`H (SUC k)`,`t'`] >>
         `(H (SUC k)).vs_memory = t'.vs_memory` by
           (qpat_assum `H (SUC k) = _` SUBST1_TAC >>
            simp[NoAsms] >> metis_tac[]) >>
         qpat_x_assum `H (SUC k) = _` kall_tac >>
         simp[NoAsms] >>
         asm_rewrite_tac[APPEND_ASSOC] >>
         `LENGTH (pre ++ out ++ chunk) = LENGTH chunk + (LENGTH out + LENGTH pre)` by
           (simp[NoAsms] >> decide_tac) >>
         asm_rewrite_tac[] >>
         qpat_assum `mm_zero_hard dfg i` mp_tac >> metis_tac[]) >>
     qexistsl [`left`,`middle ++ [i]`,`sl`,`tl`] >>
     `u.vs_memory =
       mm_zero_window_memory (mm_zero_source_write addr width dfg) sl (middle ++ [i])` by
       (irule mm_zero_window_extend_log >>
        qexists `H k` >> fs[]) >>
     `t'.vs_memory =
       mm_zero_window_memory (mm_zero_target_write rs) tl (middle ++ [i])` by
       (qpat_assum `~mm_zero_hard dfg i ==> _ /\ _`
          (strip_assume_tac o C MATCH_MP (ASSUME ``~mm_zero_hard dfg i``)) >>
        irule mm_zero_window_extend_log >> qexists `t` >>
        qpat_x_assum `t.vs_memory = _` (assume_tac o BETA_RULE) >>
        BETA_TAC >> asm_rewrite_tac[]) >>
     asm_rewrite_tac[APPEND_ASSOC] >>
     qpat_assum `u.vs_memory = mm_zero_window_memory _ sl _` mp_tac >>
     qpat_assum `mm_zero_left_cut dfg left` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[NoAsms] >> metis_tac[]) >>
  `h + (n - h) = n` by decide_tac >>
  `n <= LENGTH is` by decide_tac >>
  qpat_x_assum `!m. h + m <= n ==> _` (qspec_then `n - h` mp_tac) >>
  pure_rewrite_tac [ASSUME ``h + (n - h) = (n:num)``, arithmeticTheory.LESS_EQ_REFL,
    boolTheory.IMP_CLAUSES] >>
  disch_then (qx_choosel_then [`out`,`es`,`t`,`left`,`middle`,`sl`,`tl`]
    (EVERY o map ASSUME_TAC o CONJUNCTS)) >>
  qexistsl [`out`,`es`,`t`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  disch_tac >>
  irule mm_zero_window_close_at >>
  qexistsl [`addr`,`bb`,`dfg`,`n`,`left`,`middle`,`ns`,`rs`,`sl`,`tl`,`width`] >>
  qpat_x_assum `is = _` SUBST_ALL_TAC >>
  qpat_x_assum `gs = _` SUBST_ALL_TAC >>
  asm_rewrite_tac[]
QED

Triviality mm_zero_window_addresses:
  ALL_DISTINCT (MAP (\i. i.inst_id) is) ==>
  ?addr width.
    (!i dst. MEM i is /\ is_zero_store i /\
      i.inst_operands = [Lit dst; Lit 0w] ==>
      addr i.inst_id = w2n dst /\ width i.inst_id = 32) /\
    (!i dst v len. MEM i is /\ is_calldatasize_copy dfg i /\
      i.inst_operands = [Lit dst; Var v; Lit len] ==>
      addr i.inst_id = w2n dst /\ width i.inst_id = w2n len)
Proof
  strip_tac >>
  qabbrev_tac `at = \id. @i. MEM i is /\ i.inst_id = id` >>
  `!i. MEM i is ==> at i.inst_id = i` by
    (rpt strip_tac >> simp[Abbr `at`] >>
     SELECT_ELIM_TAC >> metis_tac[all_distinct_map_inv]) >>
  qexistsl [`\id. case HD (at id).inst_operands of Lit w => w2n w | _ => 0`,
    `\id. if (at id).inst_opcode = MSTORE then 32 else
          case EL 2 (at id).inst_operands of Lit w => w2n w | _ => 0`] >>
  conj_tac >> rpt strip_tac >> res_tac >>
  fs[is_zero_store_def, is_calldatasize_copy_def]
QED

Theorem mm_zero_window_phi_prefix:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  is = bb.bb_instructions /\ h = phi_prefix_length is /\
  memzero_group_edits (scan_block_memzero dfg bb).mz_flushed = (ns,rs) /\
  f = apply_memzero_inst_supply ns rs ==>
  mm_zero_left_cut dfg (TAKE h is) /\
  mm_flat_map_supply f supply (TAKE h is) = (TAKE h is,supply)
Proof
  strip_tac >>
  `!i. MEM i (TAKE h is) ==> i.inst_opcode = PHI` by
    (qspec_then `is` mp_tac analysisSimProofsBaseTheory.phi_prefix_all_phi >>
     qpat_assum `h = _` (fn th => pure_rewrite_tac[GSYM th, EVERY_MEM]) >>
     simp[NoAsms]) >>
  `!i. MEM i (TAKE h is) ==> ~mm_zero_candidate dfg i` by
    (rpt strip_tac >> res_tac >> fs[is_zero_store_def, is_calldatasize_copy_def]) >>
  conj_tac
  >- (disj1_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `mm_flat_map_supply f supply (TAKE h is)` >>
  rename1 `mm_flat_map_supply f supply (TAKE h is) = (out,es)` >>
  mp_tac (Q.SPECL [`TAKE h is`,`supply`,`out`,`es`]
    (Q.INST [`f` |-> `f`] (INST_TYPE [alpha |-> ``:instruction``, beta |-> ``:ir_supply``]
      mm_local_flat_map_supply_identity))) >>
  (impl_tac >- (conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
     qx_gen_tac `i` >> qx_gen_tac `cursor` >> strip_tac >>
     qpat_assum `f = _` SUBST1_TAC >>
     mp_tac (Q.INST [`supply` |-> `cursor`,`bb` |-> `bb`,`dfg` |-> `dfg`,
        `i` |-> `i`,`ns` |-> `ns`,`rs` |-> `rs`] mm_zero_window_retains) >>
     `MEM i bb.bb_instructions` by metis_tac[MEM_TAKE] >>
     qpat_assum `!i. MEM i (TAKE h is) ==> ~mm_zero_candidate dfg i` (qspec_then `i` mp_tac) >>
     asm_rewrite_tac[] >> metis_tac[])) >>
  simp[]
QED

Triviality mm_zero_masked_retained_events:
  mm_zero_masked excluded u v /\
  (!x. MEM (Var x) i.inst_operands ==> x NOTIN excluded) /\
  (i.inst_opcode = INVOKE ==> u.vs_memory = v.vs_memory) ==>
  gas_events_step fuel ctx owner i u =
    gas_events_step fuel ctx owner i v
Proof
  strip_tac >>
  Cases_on `i.inst_opcode = INVOKE` >> simp[gasEventsTheory.gas_events_step_def] >>
  `state_equiv excluded (u with vs_inst_idx := v.vs_inst_idx) v` by
    fs[state_equiv_def, execution_equiv_def, lookup_var_def] >>
  Cases_on `decode_invoke i` >> simp[] >> PairCases_on `x` >>
  `eval_operands x1 (u with vs_inst_idx := v.vs_inst_idx) = eval_operands x1 v` by
    (irule stateEquivProofsTheory.eval_operands_state_equiv >>
     qexists_tac `excluded` >> gvs[venomExecSemanticsTheory.decode_invoke_def, AllCaseEqs()]) >>
  `!f args. setup_callee f args (u with vs_inst_idx := v.vs_inst_idx) = setup_callee f args v` by
    metis_tac[stateEquivProofsTheory.setup_callee_state_equiv] >>
  fs[instIdxIndepTheory.eval_ops_inst_idx, venomExecSemanticsTheory.setup_callee_def] >>
  simp[venomExecSemanticsTheory.setup_callee_def, AllCaseEqs()]
QED

Triviality mm_zero_window_prefix_events:
  is = bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) is) /\
  memzero_group_edits (scan_block_memzero dfg bb).mz_flushed = (ns,rs) /\
  f = apply_memzero_inst_supply ns rs /\
  pre = TAKE h is /\ h <= n /\ n < LENGTH is /\
  H h = s /\ t0.vs_inst_idx = h /\
  (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q) /\
  (!q. h <= q /\ q < n ==>
    ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
      H (SUC q) = u with vs_inst_idx := SUC q) /\
  (!i v. MEM i is /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  mm_flat_map_supply f supply (TAKE h is) = (pre,supply) /\
  (!k. h <= k /\ k <= n ==> ?out es t.
    mm_flat_map_supply f supply (TAKE k is) = (pre ++ out,es) /\
    mm_local_safe_exec_prefix P fuel ctx out t0 t /\
    t.vs_inst_idx = LENGTH (pre ++ out) /\
    mm_zero_masked excluded (H k) t /\
    (mm_zero_right_cut dfg (DROP k is) ==> (H k).vs_memory = t.vs_memory)) /\
  mm_flat_map_supply f supply (TAKE n is) = (pre ++ out,es) /\
  mm_local_exec_prefix fuel ctx out t0 t /\
  bb'.bb_instructions = pre ++ out ++ EL n is :: tail /\
  gas_events_block fuel ctx owner bb (H n) =
    gas_events_block fuel ctx owner bb' t ==>
  gas_events_block fuel ctx owner bb' t0 =
    gas_events_block fuel ctx owner bb s
Proof
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  `ALL_DISTINCT is` by metis_tac[ALL_DISTINCT_MAP] >>
  mp_tac (Q.INST [`R` |-> `\a b. T`,`f` |-> `f`] (INST_TYPE [alpha |-> ``:ir_supply``, beta |-> ``:instruction``,
        gamma |-> ``:instruction``] mm_zero_window_threaded_chunks)) >> simp[NoAsms] >>
  disch_then (qspecl_then [`is`,`supply`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `chunk` strip_assume_tac) >>
  `FLAT (MAP chunk (TAKE h is)) = pre` by
    (qpat_assum `!k. FST _ = _` (qspec_then `h` mp_tac) >>
     qpat_assum `mm_flat_map_supply f supply (TAKE h is) = _` (fn th => simp[NoAsms,th])) >>
  `!k ys es. h <= k /\ mm_flat_map_supply f supply (TAKE k is) = (pre ++ ys,es) ==>
     FLAT (MAP chunk (TAKE (k-h) (DROP h is))) = ys` by
    (rpt strip_tac >>
     `TAKE k is = TAKE h is ++ TAKE (k-h) (DROP h is)` by
       (`h+(k-h) = k` by decide_tac >> metis_tac[TAKE_SUM]) >>
     qpat_assum `!k. FST _ = _` (qspec_then `k` mp_tac) >>
     qpat_assum `mm_flat_map_supply f supply (TAKE k is) = _` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `TAKE k is = _` (fn th => pure_rewrite_tac[th,MAP_APPEND,FLAT_APPEND]) >>
     simp[]) >>
  `!i. MEM i is ==> if i.inst_opcode = GAS \/ i.inst_opcode = INVOKE then chunk i = [i]
      else EVERY (\j. j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE) (chunk i)` by
    (rpt strip_tac >> qpat_assum `!i. MEM i is ==> ?es. _` (qspec_then `i` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> disch_then (qx_choose_then `cursor` ASSUME_TAC) >>
     Cases_on `i.inst_opcode = GAS \/ i.inst_opcode = INVOKE` >> simp[]
     >- (`apply_memzero_inst_supply ns rs cursor i = ([i],cursor)` by
           (irule mm_zero_window_retains >> fs[is_zero_store_def,is_calldatasize_copy_def] >> metis_tac[]) >>
         metis_tac[pairTheory.FST]) >>
     Cases_on `f cursor i` >> rename1 `f cursor i = (ys,es')` >>
     `MAP (\j. j.inst_opcode) (chunk i) = MAP (\j. j.inst_opcode) (apply_memzero_inst ns rs i)` by
       metis_tac[apply_memzero_inst_supply_opcodes,pairTheory.FST] >>
     `EVERY (\op. op <> GAS /\ op <> INVOKE) (MAP (\j. j.inst_opcode) (apply_memzero_inst ns rs i))` by
       (simp[apply_memzero_inst_def,COND_RAND] >> Cases_on `ALOOKUP rs i.inst_id` >>
        simp[COND_RAND,mk_nop_from_def,mk_zero_store_inst_def,mk_calldatasize_inst_def,mk_memzero_calldatacopy_def] >> metis_tac[]) >>
     pop_assum mp_tac >> qpat_assum `MAP _ (chunk i) = _` (fn th => pure_rewrite_tac[GSYM th]) >>
     simp[NoAsms,EVERY_MAP] >> metis_tac[pairTheory.FST]) >>
  `h <= LENGTH is /\ n-h <= LENGTH is-h` by decide_tac >>
  `LENGTH pre = h /\ LENGTH (TAKE (n-h) (DROP h is)) = n-h` by
    (qpat_assum `h <= LENGTH is` (fn th => qpat_assum `n-h <= LENGTH is-h` (fn th2 =>
      qpat_assum `pre = _` (fn th3 => simp[NoAsms,th,th2,th3,LENGTH_TAKE,LENGTH_DROP])))) >>
  `FLAT (MAP chunk (TAKE (n-h) (DROP h is))) = out` by metis_tac[] >>
  mp_tac (Q.SPECL [`TAKE (n-h) (DROP h is)`,`\j. H (h+j)`,`bb`,`bb'`,`t0`,`t`]
    (Q.INST [`rest` |-> `DROP n is`,`rest'` |-> `EL n is :: tail`,`owner` |-> `owner`]
      venomExecutionReplayPropsTheory.mm_local_chunk_prefix_events)) >>
  simp[NoAsms] >> impl_tac
  >- (rpt conj_tac
      >- (qpat_assum `is = _` (fn th => pure_rewrite_tac[GSYM th]) >>
          `(H h).vs_inst_idx = h` by metis_tac[arithmeticTheory.LESS_EQ_REFL] >>
          `n-h+h = n` by decide_tac >>
          metis_tac[DROP_DROP_T,TAKE_DROP])
      >- (qpat_assum `bb'.bb_instructions = _` (fn th => pure_rewrite_tac[th,GSYM APPEND_ASSOC]) >>
          qpat_assum `t0.vs_inst_idx = h` (fn th => pure_rewrite_tac[th]) >>
          qpat_assum `LENGTH pre = h` (fn th => pure_rewrite_tac[GSYM th]) >>
          qpat_assum `FLAT (MAP chunk (TAKE (n-h) (DROP h is))) = out` (fn th => simp[NoAsms,th,DROP_APPEND1]) >> metis_tac[DROP_LENGTH_APPEND])
      >- (gen_tac >> strip_tac >>
          qpat_assum `!q. h <= q /\ q < n ==> _` (qspec_then `h+j` mp_tac) >>
          impl_tac >- decide_tac >> strip_tac >>
          `h <= h+j /\ h+j <= n /\ h+j < LENGTH is` by decide_tac >>
          `(H (h+j)).vs_inst_idx = h+j` by metis_tac[] >>
          `j < n-h /\ j+h < LENGTH is` by decide_tac >>
          `EL j (TAKE (n-h) (DROP h is)) = EL (h+j) is` by metis_tac[EL_TAKE,EL_DROP,arithmeticTheory.ADD_COMM] >>
          metis_tac[arithmeticTheory.ADD_SUC,arithmeticTheory.ADD_CLAUSES])
      >- metis_tac[]
      >- (gen_tac >> strip_tac >> `h <= h+j /\ h+j <= n /\ h+j < LENGTH is` by decide_tac >>
          qpat_assum `!k. h <= k /\ k <= n ==> ?out es t. _` (qspec_then `h+j` mp_tac) >>
          impl_tac >- asm_rewrite_tac[] >> disch_then (qx_choosel_then [`ys`,`ey`,`w`] strip_assume_tac) >>
          `FLAT (MAP chunk (TAKE j (DROP h is))) = ys` by
            (first_x_assum (qspecl_then [`h+j`,`ys`,`ey`] mp_tac) >> simp[]) >>
          `MEM (EL (h+j) is) is` by metis_tac[EL_MEM] >>
          `j < n-h /\ j+h < LENGTH is` by decide_tac >>
          `EL j (TAKE (n-h) (DROP h is)) = EL (h+j) is` by metis_tac[EL_TAKE,EL_DROP,arithmeticTheory.ADD_COMM] >>
          `MIN j (n-h) = j` by simp[arithmeticTheory.MIN_DEF] >>
          qexists_tac `w` >> asm_rewrite_tac[TAKE_TAKE_MIN] >>
          conj_tac >- metis_tac[mm_local_safe_exec_prefix_erase] >>
          Cases_on `(EL (h+j) is).inst_opcode = GAS \/ (EL (h+j) is).inst_opcode = INVOKE`
          >- (disj2_tac >> conj_tac >- metis_tac[] >> irule mm_zero_masked_retained_events >>
              rpt conj_tac
              >- (qpat_assum `is = _` (fn th => pure_rewrite_tac[GSYM th]) >>
              strip_tac >> qpat_assum `mm_zero_right_cut dfg (DROP (h+j) is) ==> _` irule >> disj2_tac >>
              qexistsl [`EL (h+j) is`,`DROP (SUC (h+j)) is`] >>
              simp[rich_listTheory.DROP_EL_CONS,GSYM arithmeticTheory.ADD1,is_volatile_memory_def,
                  read_effects_def,all_effects_def,is_zero_store_def,is_calldatasize_copy_def])
              >> metis_tac[])
          >> metis_tac[])
      >> `h + LENGTH (TAKE (n-h) (DROP h is)) = n` by decide_tac >> metis_tac[]) >>
  metis_tac[]
QED

Theorem mm_local_zero_cut_certificate:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  bb = EL index fn0.fn_blocks /\ dfg = dfg_build_function fn0 /\
  is = bb.bb_instructions /\ gs = (scan_block_memzero dfg bb).mz_flushed /\
  h = phi_prefix_length is /\
  transform_block_memzero_supply dfg supply bb = (bb',supply') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  lookup_block bb.bb_label fn0.fn_blocks = SOME bb /\
  s.vs_inst_idx = h /\ s.vs_current_bb = bb.bb_label /\
  t0.vs_inst_idx = h /\ state_equiv excluded s t0 /\
  (!v. v NOTIN excluded ==> MEM v supply.irs_used_vars) /\
  (!i v. MEM i is /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  EVERY (\((p,d',id),fn,i,t). p = [] ==> static_mem_ok eom ctx fn i t)
    (trace_block [] d fuel ctx fn0 bb s) /\
  (~(?err. exec_block fuel ctx bb s = Error err) \/
   (?entry es. fn_entry_state fn0 entry /\
      le_occ_prefix ctx fn0 entry es (EL h is) s)) /\
  (!n H. h <= n /\ n < LENGTH is /\ H h = s /\
    (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q) /\
    (!q. h <= q /\ q < n ==>
      ~is_terminator (EL q is).inst_opcode /\
      ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
        H (SUC q) = u with vs_inst_idx := SUC q) /\
    (!q. h <= q /\ q <= n ==> static_mem_ok eom ctx fn0 (EL q is) (H q)) /\
    (is_terminator (EL n is).inst_opcode \/
      ~(?u. step_inst fuel ctx (EL n is) (H n) = OK u)) /\
    exec_block fuel ctx bb s = dft_exec_suffix fuel ctx [EL n is] (H n) ==>
    (!j. h <= j /\ j <= n ==>
      LENGTH (H j).vs_call_ctx.cc_calldata < dimword (:256)) /\
    (!j dst v len. h <= j /\ (j < n \/ (j = n /\ (?err. exec_block fuel ctx bb s = Error err))) /\
      is_calldatasize_copy dfg (EL j is) /\
      (EL j is).inst_operands = [Lit dst; Var v; Lit len] ==>
      lookup_var v (H j) = SOME (n2w (LENGTH (H j).vs_call_ctx.cc_calldata)) /\
      LENGTH (H j).vs_call_ctx.cc_calldata < dimword (:256))) ==>
  ?n H ns rs f pre out es t.
    ALL_DISTINCT (MAP (\i. i.inst_id) is) /\
    h <= n /\ n < LENGTH is /\ H h = s /\
    (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q /\
      (H q).vs_current_bb = bb.bb_label /\ static_mem_ok eom ctx fn0 (EL q is) (H q)) /\
    (!q. h <= q /\ q < n ==> ~is_terminator (EL q is).inst_opcode /\
      ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\ H (SUC q) = u with vs_inst_idx := SUC q) /\
    (is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) (H n) = OK u)) /\
    exec_block fuel ctx bb s = dft_exec_suffix fuel ctx [EL n is] (H n) /\
    memzero_group_edits gs = (ns,rs) /\ f = apply_memzero_inst_supply ns rs /\
    pre = TAKE h is /\ mm_flat_map_supply f supply (TAKE h is) = (pre,supply) /\
    mm_flat_map_supply f supply is = (bb'.bb_instructions,supply') /\
    (!j. h <= j /\ j <= n ==> ?out es tj.
      mm_flat_map_supply f supply (TAKE j is) = (pre ++ out,es) /\
      mm_local_safe_exec_prefix (mm_mem_ok {bb.bb_label} eom ctx fn') fuel ctx out t0 tj /\
      tj.vs_inst_idx = LENGTH (pre ++ out) /\ mm_zero_masked excluded (H j) tj /\
      (mm_zero_right_cut dfg (DROP j is) ==> (H j).vs_memory = tj.vs_memory)) /\
    mm_flat_map_supply f supply (TAKE n is) = (pre ++ out,es) /\
    mm_local_safe_exec_prefix (mm_mem_ok {bb.bb_label} eom ctx fn') fuel ctx out t0 t /\
    t.vs_inst_idx = LENGTH (pre ++ out) /\ mm_zero_masked excluded (H n) t /\
    (is_terminator (EL n is).inst_opcode \/ (EL n is).inst_opcode = INVOKE ==>
      (H n).vs_memory = t.vs_memory) /\
    (!es. f es (EL n is) = ([EL n is],es)) /\
    mm_mem_ok {bb.bb_label} eom ctx fn' (EL n is) t /\
    (is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) t = OK u)) /\
    lift_result
      (\u v. state_equiv excluded (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
      (execution_equiv excluded) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
      (dft_exec_suffix fuel ctx [EL n is] (H n)) (dft_exec_suffix fuel ctx [EL n is] t)
Proof
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  `MEM bb fn0.fn_blocks` by metis_tac[EL_MEM] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) is) /\ bb_well_formed bb /\
   ALL_DISTINCT (MAP (\b. b.bb_label) fn0.fn_blocks)` by
    metis_tac[wf_function_def, fn_labels_def, venomFnInstsProofsTheory.fn_inst_ids_block_distinct] >>
  `ssa_form fn'` by metis_tac[wf_ssa_def, mm_zero_window_output_ssa] >>
  `MEM bb' fn'.fn_blocks` by simp[MEM_LUPDATE] >>
  `EVERY (\i. inst_wf i /\ !v. MEM (Var v) i.inst_operands ==>
        MEM v supply.irs_used_vars) bb.bb_instructions` by
    (simp[EVERY_MEM] >> metis_tac[fn_inst_wf_def]) >>
  Cases_on `memzero_group_edits gs` >>
  rename1 `memzero_group_edits gs = (ns,rs)` >>
  qabbrev_tac `f = apply_memzero_inst_supply ns rs` >>
  `mm_flat_map_supply f supply is = (bb'.bb_instructions,supply') /\
   bb'.bb_label = bb.bb_label` by
    (qpat_assum `transform_block_memzero_supply _ _ _ = _` mp_tac >>
     `memzero_group_edits (scan_block_memzero dfg bb).mz_flushed = (ns,rs)` by metis_tac[] >>
     Cases_on `mm_flat_map_supply f supply is` >>
     qpat_assum `Abbrev (f = _)`
       (fn th => pure_rewrite_tac[transform_block_memzero_supply_def,
         GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qpat_assum `is = bb.bb_instructions` (fn th => pure_rewrite_tac[GSYM th]) >>
     asm_rewrite_tac[] >> simp[NoAsms] >>
     strip_tac >> gvs[]) >>
  `ALL_DISTINCT (mm_local_group_ids gs)` by
    (qpat_assum `gs = _` SUBST1_TAC >>
     ONCE_REWRITE_TAC [MATCH_MP ALL_DISTINCT_PERM mm_zero_scan_group_ids] >>
     irule ALL_DISTINCT_MAP_INJ >> simp[MEM_FILTER] >>
     metis_tac[FILTER_ALL_DISTINCT, ALL_DISTINCT_MAP, all_distinct_map_inv]) >>
  qabbrev_tac `pre = TAKE h is` >>
  `h <= LENGTH is /\ LENGTH pre = h` by
    simp[Abbr `pre`, venomExecProofsTheory.phi_prefix_length_le] >>
  `mm_flat_map_supply f supply (TAKE h is) = (pre,supply)` by
    (simp[Abbr `pre`] >> metis_tac[mm_zero_window_phi_prefix]) >>
  qpat_assum `h = phi_prefix_length is` (fn _ =>
    mp_tac (Q.INST [`bb` |-> `bb`,`dfg` |-> `dfg`,`is` |-> `is`,`h` |-> `h`,
      `ns` |-> `ns`,`rs` |-> `rs`,`f` |-> `f`,`supply` |-> `supply`]
      mm_zero_window_phi_prefix)) >>
  impl_tac >- metis_tac[markerTheory.Abbrev_def] >>
  disch_then (assume_tac o CONJUNCT1) >>
  `?j. h <= j /\ j < LENGTH is /\ is_terminator (EL j is).inst_opcode` by
    (qexists_tac `PRE (LENGTH is)` >>
     `h < LENGTH is` by metis_tac[venomExecProofsTheory.phi_prefix_length_lt_wf] >>
     qpat_assum `bb_well_formed bb` mp_tac >>
     qpat_assum `is = bb.bb_instructions` (fn th =>
        pure_rewrite_tac[bb_well_formed_def, GSYM th]) >>
     strip_tac >> rpt conj_tac
     >- decide_tac
     >- decide_tac >>
     qpat_assum `is_terminator (LAST is).inst_opcode` mp_tac >>
     qpat_assum `is <> []` (fn th => simp[NoAsms, LAST_EL, th, arithmeticTheory.PRE_SUB1])) >>
  mp_tac (Q.SPECL [`DROP h is`,`bb`,`s`,`h`,`exec_block fuel ctx bb s`]
    (Q.INST [`L` |-> `{}`,`ctx` |-> `ctx`,`fuel` |-> `fuel`,
             `d` |-> `d`,`eom` |-> `eom`,`fn` |-> `fn0`] source_stopping_history)) >>
  REWRITE_TAC[mm_mem_ok_empty] >>
  qpat_assum `is = bb.bb_instructions` (fn th => pure_rewrite_tac[GSYM th]) >>
  impl_tac >- metis_tac[] >>
  disch_then (qx_choosel_then [`n`,`H`] (EVERY o map ASSUME_TAC o CONJUNCTS)) >>
  `!q. h <= q /\ q <= n ==> (H q).vs_current_bb = bb.bb_label` by
    (drule source_history_label >>
     qpat_assum `H h = s` (fn th => pure_rewrite_tac [th]) >>
     qpat_assum `s.vs_current_bb = _` (fn th => pure_rewrite_tac [th]) >>
     simp[NoAsms]) >>
  qpat_x_assum `!n H. _ ==> _`
    (qspecl_then [`n`,`H`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  drule mm_zero_window_addresses >>
  disch_then (qspec_then `dfg`
    (qx_choosel_then [`addr`,`width`] (EVERY o map ASSUME_TAC o CONJUNCTS))) >>
  `EVERY (mm_zero_group_geometry addr width) gs` by
    metis_tac[mm_zero_scan_group_geometry] >>
  `!k. h <= k /\ k <= n ==>
    (H k).vs_inst_idx = k /\ (H k).vs_current_bb IN {bb.bb_label} /\
    LENGTH (H k).vs_call_ctx.cc_calldata < dimword (:256)` by
    (simp[NoAsms] >> rpt strip_tac >> res_tac >> fs[]) >>
  `!k. h <= k /\ k < n ==>
    ~is_terminator (EL k is).inst_opcode /\
    ?u. step_inst fuel ctx (EL k is) (H k) = OK u /\
      H (SUC k) = u with vs_inst_idx := SUC k /\
      (mm_zero_candidate dfg (EL k is) ==>
       u = mm_zero_apply_write (H k) (mm_zero_source_write addr width dfg (EL k is)))` by
    (qx_gen_tac `k` >> strip_tac >>
     qpat_assum `!q. h <= q /\ q < n ==> _` (qspec_then `k` mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (CONJUNCTS_THEN2 ASSUME_TAC (qx_choose_then `u` strip_assume_tac)) >>
     asm_rewrite_tac[] >> qexists `u` >> asm_rewrite_tac[] >>
     qpat_assum `bb = EL index fn0.fn_blocks` (fn th => pure_rewrite_tac [GSYM th]) >>
     qpat_assum `is = bb.bb_instructions` (fn th => pure_rewrite_tac [GSYM th]) >>
     qpat_assum `dfg = dfg_build_function fn0` (fn th => pure_rewrite_tac [GSYM th]) >>
     disch_tac >>
     `k < LENGTH is /\ k <= n` by decide_tac >>
     `MEM (EL k is) is` by metis_tac[EL_MEM] >>
     `!dst v len. (EL k is).inst_operands = [Lit dst; Var v; Lit len] /\
        is_calldatasize_copy dfg (EL k is) ==>
        addr (EL k is).inst_id = w2n dst /\ width (EL k is).inst_id = w2n len /\
        lookup_var v (H k) = SOME (n2w (LENGTH (H k).vs_call_ctx.cc_calldata)) /\
        LENGTH (H k).vs_call_ctx.cc_calldata < dimword (:256)` by
       (rpt strip_tac >> res_tac >> fs[]) >>
     irule mm_zero_window_source_write_step >> asm_rewrite_tac[] >> metis_tac[]) >>
  `!k out es t. h <= k /\ k <= n /\
    mm_flat_map_supply f supply (TAKE k is) = (pre ++ out,es) /\
    mm_zero_masked excluded (H k) t /\ t.vs_inst_idx = LENGTH (pre ++ out) /\
    ~mm_zero_candidate dfg (EL k is) ==>
    mm_mem_ok {bb.bb_label} eom ctx fn' (EL k is) t` by
    (rpt gen_tac >> disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
     `k < LENGTH is` by decide_tac >>
     `MEM (EL k is) is` by metis_tac[EL_MEM] >>
     `t.vs_current_bb = bb.bb_label` by
       (qpat_assum `mm_zero_masked excluded (H k) t` mp_tac >>
        simp[NoAsms, state_equiv_def, execution_equiv_def] >> metis_tac[]) >>
     mp_tac (Q.INST [`L` |-> `{bb.bb_label}`,`ctx` |-> `ctx`,`eom` |-> `eom`,
       `excluded` |-> `excluded`,`fn` |-> `fn0`,`fn'` |-> `fn'`,`i` |-> `EL k is`,
       `s` |-> `H (k:num)`,`t` |-> `t`] mm_zero_window_retained_ceiling) >>
     impl_tac
     >- (rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- metis_tac[]
     >- metis_tac[] >>
     disch_tac >>
     `(H k).vs_current_bb = bb.bb_label /\ (H k).vs_inst_idx = k` by metis_tac[] >>
     mp_tac (Q.INST [`bb` |-> `bb`,`bb'` |-> `bb'`,`dfg` |-> `dfg`,`es` |-> `es`,
       `f` |-> `f`,`fn` |-> `fn0`,`index` |-> `index`,`k` |-> `k`,
       `ns` |-> `ns`,`pre` |-> `pre ++ out`,`rs` |-> `rs`,`s` |-> `H (k:num)`,
       `supply` |-> `supply`,`supply'` |-> `supply'`,`t` |-> `t`]
       mm_zero_window_revert_forward) >>
     impl_tac
     >- (qpat_assum `Abbrev (f = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
         rpt conj_tac >> metis_tac[]) >>
     asm_rewrite_tac[]) >>
     simp[NoAsms]) >>
  `!k. h <= k /\ k <= n ==> ?out es t.
    mm_flat_map_supply f supply (TAKE k is) = (pre ++ out,es) /\
    mm_local_safe_exec_prefix (mm_mem_ok {bb.bb_label} eom ctx fn') fuel ctx out t0 t /\
    t.vs_inst_idx = LENGTH (pre ++ out) /\ mm_zero_masked excluded (H k) t /\
    (mm_zero_right_cut dfg (DROP k is) ==> (H k).vs_memory = t.vs_memory)` by
    (rpt strip_tac >>
     `k < LENGTH is` by decide_tac >>
     `state_equiv excluded (H h) t0` by (qpat_assum `H h = s` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
     `t0.vs_inst_idx = LENGTH pre` by decide_tac >>
     MATCH_MP_TAC (Q.INST [`H` |-> `H`,`L` |-> `{bb.bb_label}`,`addr` |-> `addr`,
       `bb` |-> `bb`,`bb'` |-> `bb'`,`ctx` |-> `ctx`,`dfg` |-> `dfg`,`eom` |-> `eom`,
       `excluded` |-> `excluded`,`f` |-> `f`,`fin` |-> `supply'`,`fn'` |-> `fn'`,
       `fuel` |-> `fuel`,`gs` |-> `gs`,`h` |-> `h`,`is` |-> `is`,`n` |-> `k`,
       `ns` |-> `ns`,`pre` |-> `pre`,`rs` |-> `rs`,`supply` |-> `supply`,
       `t0` |-> `t0`,`width` |-> `width`] mm_zero_window_prefix) >>
     qpat_assum `Abbrev (f = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >- (qx_gen_tac `q` >> strip_tac >>
         qpat_assum `!q. h <= q /\ q <= n ==> _ /\ _ /\ _`
           (qspec_then `q` mp_tac) >> impl_tac >- decide_tac >> simp[NoAsms])
     >- (qx_gen_tac `q` >> strip_tac >>
         qpat_assum `!q. h <= q /\ q < n ==> ~is_terminator _ /\ ?u. _ /\ _ /\ _`
           (qspec_then `q` mp_tac) >> impl_tac >- decide_tac >> simp[NoAsms])
     >- (map_every qx_gen_tac [`q`,`o2`,`es2`,`t2`] >> strip_tac >>
         qpat_assum `!k out es t. _ ==> mm_mem_ok _ _ _ _ _ _`
           (qspecl_then [`q`,`o2`,`es2`,`t2`] MATCH_MP_TAC) >>
         asm_rewrite_tac[] >> decide_tac)) >>
  qpat_assum `!k. h <= k /\ k <= n ==> ?out es t. _` (qspec_then `n` mp_tac) >>
  impl_tac >- decide_tac >> strip_tac >>
  rename1 `mm_flat_map_supply f supply (TAKE n is) = (pre ++ out,es)` >>
  rename1 `mm_local_safe_exec_prefix _ fuel ctx out t0 t` >>
  `MEM (EL n is) is` by metis_tac[EL_MEM] >>
  `~mm_zero_candidate dfg (EL n is)` by
    (strip_tac >>
     `inst_wf (EL n is)` by metis_tac[fn_inst_wf_def, EVERY_MEM] >>
     `~(?err. dft_exec_suffix fuel ctx [EL n is] (H n) = Error err) \/
       EVERY (\op. IS_SOME (eval_operand op (H n))) (EL n is).inst_operands` by
       (Cases_on `?err. exec_block fuel ctx bb s = Error err`
        >- (disj2_tac >> Cases_on `is_zero_store (EL n is)`
        >- (drule mm_zero_window_store_operands >> strip_tac >>
            asm_rewrite_tac[] >> simp[venomStateTheory.eval_operand_def]) >>
        `is_calldatasize_copy dfg (EL n is)` by metis_tac[] >>
        drule mm_zero_window_copy_operands >> strip_tac >>
        `lookup_var v (H n) = SOME (n2w (LENGTH (H n).vs_call_ctx.cc_calldata))` by
          (qpat_assum `!j dst v len. _ ==> _`
             (qspecl_then [`n`,`dst`,`v`,`len`] mp_tac) >>
           impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> simp[]) >>
        asm_rewrite_tac[] >> simp[venomStateTheory.eval_operand_def]) >>
        disj1_tac >> metis_tac[]) >>
     metis_tac[mm_zero_window_stop_retains]) >>
  `!es. f es (EL n is) = ([EL n is],es)` by
    (strip_tac >> simp[Abbr `f`] >>
     irule mm_zero_window_retains >> metis_tac[]) >>
  `DROP n is = EL n is :: DROP (SUC n) is` by
    (qspecl_then [`is`,`n`] mp_tac rich_listTheory.DROP_EL_CONS >>
     pure_rewrite_tac [GSYM arithmeticTheory.ADD1] >>
     disch_then irule >> first_assum ACCEPT_TAC) >>
  `is_terminator (EL n is).inst_opcode \/ (EL n is).inst_opcode = INVOKE ==>
    (H n).vs_memory = t.vs_memory` by
    (strip_tac >> first_x_assum irule
     >- (`SUC n = LENGTH is` by
           (qpat_assum `bb_well_formed bb` mp_tac >>
            qpat_assum `is = bb.bb_instructions` (fn th => pure_rewrite_tac
              [GSYM th, bb_well_formed_def, GSYM th]) >>
            strip_tac >>
            `n = PRE (LENGTH is)` by metis_tac[] >> decide_tac) >>
         `DROP n is = [EL n is]` by
           metis_tac[DROP_LENGTH_NIL] >>
         disj1_tac >> asm_rewrite_tac[] >> simp[NoAsms] >> metis_tac[])
     >- (disj2_tac >> qexistsl [`EL n is`,`DROP (SUC n) is`] >>
         qpat_assum `DROP n is = _` SUBST1_TAC >>
         qpat_assum `~mm_zero_candidate dfg (EL n is)` mp_tac >>
         qpat_assum `(EL n is).inst_opcode = INVOKE`
           (fn th => simp[NoAsms, th, is_volatile_memory_def, read_effects_def, all_effects_def]))) >>
  `!v. MEM (Var v) (EL n is).inst_operands ==> v NOTIN excluded` by metis_tac[] >>
  `mm_mem_ok {bb.bb_label} eom ctx fn' (EL n is) t` by
    (qpat_assum `!k out es t. _ ==> mm_mem_ok _ _ _ _ _ _`
       (qspecl_then [`n`,`out`,`es`,`t`] MATCH_MP_TAC) >>
     rpt conj_tac >> metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  drule_all mm_zero_window_stop >>
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  qexistsl_tac [`n`,`H`,`ns`,`rs`,`f`,`pre`,`out`,`es`,`t`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (simp[Abbr `f`,Abbr `pre`]) >> metis_tac[]
QED

Theorem mm_local_zero_early_post_phi:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  bb = EL index fn0.fn_blocks /\ dfg = dfg_build_function fn0 /\
  is = bb.bb_instructions /\ gs = (scan_block_memzero dfg bb).mz_flushed /\
  h = phi_prefix_length is /\
  transform_block_memzero_supply dfg supply bb = (bb',supply') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  lookup_block bb.bb_label fn0.fn_blocks = SOME bb /\
  s.vs_inst_idx = h /\ s.vs_current_bb = bb.bb_label /\
  t0.vs_inst_idx = h /\ state_equiv excluded s t0 /\
  (!v. v NOTIN excluded ==> MEM v supply.irs_used_vars) /\
  (!i v. MEM i is /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  EVERY (\((p,d',id),fn,i,t). p = [] ==> static_mem_ok eom ctx fn i t)
    (trace_block [] d fuel ctx fn0 bb s) /\
  (~(?err. exec_block fuel ctx bb s = Error err) \/
   (?entry es. fn_entry_state fn0 entry /\
      le_occ_prefix ctx fn0 entry es (EL h is) s)) /\
  (!n H. h <= n /\ n < LENGTH is /\ H h = s /\
    (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q) /\
    (!q. h <= q /\ q < n ==>
      ~is_terminator (EL q is).inst_opcode /\
      ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
        H (SUC q) = u with vs_inst_idx := SUC q) /\
    (!q. h <= q /\ q <= n ==> static_mem_ok eom ctx fn0 (EL q is) (H q)) /\
    (is_terminator (EL n is).inst_opcode \/
      ~(?u. step_inst fuel ctx (EL n is) (H n) = OK u)) /\
    exec_block fuel ctx bb s = dft_exec_suffix fuel ctx [EL n is] (H n) ==>
    (!j. h <= j /\ j <= n ==>
      LENGTH (H j).vs_call_ctx.cc_calldata < dimword (:256)) /\
    (!j dst v len. h <= j /\ (j < n \/ (j = n /\ (?err. exec_block fuel ctx bb s = Error err))) /\
      is_calldatasize_copy dfg (EL j is) /\
      (EL j is).inst_operands = [Lit dst; Var v; Lit len] ==>
      lookup_var v (H j) = SOME (n2w (LENGTH (H j).vs_call_ctx.cc_calldata)) /\
      LENGTH (H j).vs_call_ctx.cc_calldata < dimword (:256))) ==>
  lift_result
    (\u v. state_equiv excluded (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (execution_equiv excluded) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
    (exec_block fuel ctx bb s) (exec_block fuel ctx bb' t0) /\
  EVERY (\((p,d',id),fn,i,t). p = [] ==> mm_mem_ok {bb.bb_label} eom ctx fn i t)
    (trace_block [] d fuel ctx fn' bb' t0) /\
  gas_events_block fuel ctx fn0.fn_name bb' t0 =
    gas_events_block fuel ctx fn0.fn_name bb s
Proof
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  mp_tac mm_local_zero_cut_certificate >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`n`,`H`,`ns`,`rs`,`f`,`pre`,`out`,`es`,`t`]
    (EVERY o map ASSUME_TAC o CONJUNCTS)) >>
  `!v. MEM (Var v) (EL n is).inst_operands ==> v NOTIN excluded` by metis_tac[EL_MEM] >>
  `LENGTH pre = h` by (qpat_assum `pre = TAKE h is` SUBST1_TAC >> match_mp_tac LENGTH_TAKE >> decide_tac) >>
  `DROP n is = EL n is :: DROP (SUC n) is` by
    (qspecl_then [`is`,`n`] mp_tac rich_listTheory.DROP_EL_CONS >>
     pure_rewrite_tac [GSYM arithmeticTheory.ADD1] >>
     disch_then irule >> first_assum ACCEPT_TAC) >>
  Cases_on `mm_flat_map_supply f es (DROP (SUC n) is)` >>
  rename1 `mm_flat_map_supply f es (DROP (SUC n) is) = (tail,es')` >>
  `mm_flat_map_supply f es (DROP n is) = (EL n is :: tail,es')` by
    (qpat_assum `DROP n is = _` SUBST1_TAC >>
     pure_rewrite_tac[mm_flat_map_supply_def] >>
     qpat_assum `!es. f es (EL n is) = _` (qspec_then `es` SUBST1_TAC) >>
     qpat_assum `mm_flat_map_supply f es (DROP (SUC n) is) = _`
       (fn th => simp[NoAsms, th])) >>
  `bb'.bb_instructions = pre ++ out ++ EL n is :: tail` by
    (drule_all mm_local_flat_map_supply_append >>
     pure_rewrite_tac[TAKE_DROP] >> asm_rewrite_tac[] >> simp[NoAsms, APPEND_ASSOC]) >>
  `exec_block fuel ctx bb' t0 = dft_exec_suffix fuel ctx (out ++ EL n is :: tail) t0` by
    (irule dft_exec_suffix_boundary >>
     qpat_assum `bb'.bb_instructions = _` SUBST1_TAC >>
     `t0.vs_inst_idx = LENGTH pre` by metis_tac[] >>
     qpat_assum `t0.vs_inst_idx = LENGTH pre` (fn th => pure_rewrite_tac[th, GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >> REFL_TAC)) >>
  `mm_local_exec_prefix fuel ctx out t0 t` by metis_tac[mm_local_safe_exec_prefix_erase] >>
  `exec_block fuel ctx bb' t0 = dft_exec_suffix fuel ctx [EL n is] t` by
    (drule mm_local_exec_prefix_suffix >>
     disch_then (qspec_then `EL n is :: tail` assume_tac) >>
     qpat_assum `exec_block fuel ctx bb' t0 = _` SUBST1_TAC >>
     qpat_assum `dft_exec_suffix fuel ctx (out ++ EL n is :: tail) t0 = _` SUBST1_TAC >>
     Cases_on `is_terminator (EL n is).inst_opcode`
     >- (Cases_on `step_inst fuel ctx (EL n is) t` >> asm_rewrite_tac[dft_exec_suffix_def] >> simp[]) >>
     `~(?u. step_inst fuel ctx (EL n is) t = OK u)` by metis_tac[] >>
     Cases_on `step_inst fuel ctx (EL n is) t` >> asm_rewrite_tac[dft_exec_suffix_def] >> simp[] >>
     metis_tac[]) >>
  conj_tac >- metis_tac[] >>
  conj_tac
  >- (  MATCH_MP_TAC (BETA_RULE (Q.INST [`P` |-> `mm_mem_ok {bb.bb_label} eom ctx`,
    `Inv` |-> `\c fn i s. T`,`bb'` |-> `bb'`,`ctx` |-> `ctx`,`d` |-> `d`,`esn` |-> `es`,
    `f` |-> `f`,`fin` |-> `supply'`,`fn'` |-> `fn'`,`fuel` |-> `fuel`,`is` |-> `is`,
    `n` |-> `n`,`out` |-> `out`,`pre` |-> `pre`,`supply` |-> `supply`,`t` |-> `t`,`t0` |-> `t0`]
    (INST_TYPE [alpha |-> ``:ir_supply``] mm_local_emitted_stopping_trace))) >>
  rpt conj_tac >>
  simp[contextCodegenRelTheory.reachability_closed_def, contextCodegenRelTheory.fn_entry_inv_def] >>
  metis_tac[]
  ) >>
  `get_instruction bb (H n).vs_inst_idx = SOME (EL n is) /\
    get_instruction bb' t.vs_inst_idx = SOME (EL n is)` by
    (`(H n).vs_inst_idx = n` by metis_tac[arithmeticTheory.LESS_EQ_REFL] >>
     conj_tac >- (qpat_assum `is = bb.bb_instructions`
       (fn th => pure_rewrite_tac[venomInstTheory.get_instruction_def, GSYM th]) >>
       qpat_assum `(H n).vs_inst_idx = n` SUBST1_TAC >>
       qpat_assum `n < LENGTH is` (fn th => simp[NoAsms, th])) >>
     qpat_assum `bb'.bb_instructions = _` (fn bth =>
       qpat_assum `t.vs_inst_idx = _` (fn th =>
         pure_rewrite_tac[venomInstTheory.get_instruction_def,bth,th,GSYM APPEND_ASSOC])) >>
     simp[NoAsms, EL_APPEND_EQN]) >>
  `gas_events_block fuel ctx fn0.fn_name bb (H n) =
    gas_events_block fuel ctx fn0.fn_name bb' t` by
    (`gas_events_step fuel ctx fn0.fn_name (EL n is) (H n) =
       gas_events_step fuel ctx fn0.fn_name (EL n is) t` by metis_tac[mm_zero_masked_retained_events] >>
     qpat_assum `get_instruction bb (H n).vs_inst_idx = _` (fn th => once_rewrite_tac[MATCH_MP gasEventsTheory.gas_events_block_at th]) >>
     qpat_assum `get_instruction bb' t.vs_inst_idx = _` (fn th => once_rewrite_tac[MATCH_MP gasEventsTheory.gas_events_block_at th]) >>
     qpat_assum `gas_events_step fuel ctx fn0.fn_name (EL n is) (H n) = _` SUBST1_TAC >>
     Cases_on `step_inst fuel ctx (EL n is) (H n)` >> Cases_on `step_inst fuel ctx (EL n is) t` >>
     simp[NoAsms] >> metis_tac[]) >>
  MATCH_MP_TAC (BETA_RULE (Q.INST [`P` |-> `mm_mem_ok {bb.bb_label} eom ctx fn'`,
    `H` |-> `H`,`f` |-> `f`,`dfg` |-> `dfg`,`ns` |-> `ns`,`rs` |-> `rs`,`h` |-> `h`,`n` |-> `n`,
    `is` |-> `is`,`pre` |-> `pre`,`out` |-> `out`,`es` |-> `es`,`t` |-> `t`,`tail` |-> `tail`,
    `supply` |-> `supply`,`excluded` |-> `excluded`,`owner` |-> `fn0.fn_name`] mm_zero_window_prefix_events)) >>
  rpt (conj_tac >- TRY (first_assum ACCEPT_TAC) >> TRY (simp[Abbr `f`,Abbr `pre`])) >>
  asm_rewrite_tac[markerTheory.Abbrev_def] >> rpt conj_tac >> metis_tac[]
QED

Theorem mm_local_zero_run_block_pair:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  bb = EL index fn0.fn_blocks /\ dfg = dfg_build_function fn0 /\
  is = bb.bb_instructions /\ gs = (scan_block_memzero dfg bb).mz_flushed /\
  h = phi_prefix_length is /\
  transform_block_memzero_supply dfg supply bb = (bb',supply') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  state_equiv excluded (s with vs_inst_idx := 0) (t0 with vs_inst_idx := 0) /\
  s.vs_current_bb = bb.bb_label /\
  lookup_block s.vs_current_bb fn0.fn_blocks = SOME bb /\
  (!v. v NOTIN excluded ==> MEM v supply.irs_used_vars) /\
  (!i v. MEM i is /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  (!sp. eval_phis s is = OK sp ==> EVERY (\((p,d',id),fn,i,t). p = [] ==> static_mem_ok eom ctx fn i t) (trace_block [] (SUC d) fuel ctx fn0 bb (sp with vs_inst_idx := h))) /\
  (~(?err. run_block fuel ctx bb s = Error err) \/
   (!sp. eval_phis s is = OK sp ==>
      (?entry es. fn_entry_state fn0 entry /\
      le_occ_prefix ctx fn0 entry es (EL h is) (sp with vs_inst_idx := h)))) /\
  (!sp n H. eval_phis s is = OK sp /\
    h <= n /\ n < LENGTH is /\ H h = sp with vs_inst_idx := h /\
    (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q) /\
    (!q. h <= q /\ q < n ==>
      ~is_terminator (EL q is).inst_opcode /\
      ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
        H (SUC q) = u with vs_inst_idx := SUC q) /\
    (!q. h <= q /\ q <= n ==> static_mem_ok eom ctx fn0 (EL q is) (H q)) /\
    (is_terminator (EL n is).inst_opcode \/
      ~(?u. step_inst fuel ctx (EL n is) (H n) = OK u)) /\
    exec_block fuel ctx bb (sp with vs_inst_idx := h) =
      dft_exec_suffix fuel ctx [EL n is] (H n) ==>
    (!j. h <= j /\ j <= n ==>
      LENGTH (H j).vs_call_ctx.cc_calldata < dimword (:256)) /\
    (!j dst v len. h <= j /\ (j < n \/ (j = n /\ (?err. run_block fuel ctx bb s = Error err))) /\
      is_calldatasize_copy dfg (EL j is) /\
      (EL j is).inst_operands = [Lit dst; Var v; Lit len] ==>
      lookup_var v (H j) = SOME (n2w (LENGTH (H j).vs_call_ctx.cc_calldata)) /\
      LENGTH (H j).vs_call_ctx.cc_calldata < dimword (:256))) ==>
  lift_result
    (\u v. state_equiv excluded (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (execution_equiv excluded) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
    (run_block fuel ctx bb s) (run_block fuel ctx bb' t0) /\
  EVERY (\((p,d',id),fn,i,t). p = [] ==> mm_mem_ok (bb.bb_label INSERT L) eom ctx fn i t)
    (case eval_phis t0 bb'.bb_instructions of
       OK sp' => trace_block [] (SUC d) fuel ctx fn' bb'
         (sp' with vs_inst_idx := phi_prefix_length bb'.bb_instructions)
     | _ => []) /\
  (case eval_phis t0 bb'.bb_instructions of
     OK tp => gas_events_block fuel ctx fn0.fn_name bb'
                (tp with vs_inst_idx := phi_prefix_length bb'.bb_instructions)
   | _ => []) =
    (case eval_phis s is of
     OK sp => gas_events_block fuel ctx fn0.fn_name bb (sp with vs_inst_idx := h)
   | _ => [])
Proof
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  `MEM bb fn0.fn_blocks` by metis_tac[EL_MEM] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\ bb_well_formed bb` by
    metis_tac[wf_function_def, venomFnInstsProofsTheory.fn_inst_ids_block_distinct] >>
  `EVERY (\i. i.inst_opcode <> PHI) (DROP h is)` by
    (qpat_assum `bb_well_formed bb` mp_tac >>
     qpat_assum `is = _` (fn th => pure_rewrite_tac[bb_well_formed_def, GSYM th]) >>
     strip_tac >>
     qpat_assum `h = _` SUBST1_TAC >>
     irule simplifyCfgFixupStaticTheory.scfg_phi_suffix_nonphi >>
     first_assum ACCEPT_TAC) >>
  Cases_on `memzero_group_edits gs` >>
  rename1 `memzero_group_edits gs = (ns,rs)` >>
  `memzero_group_edits (scan_block_memzero dfg bb).mz_flushed = (ns,rs)` by metis_tac[] >>
  qabbrev_tac `f = apply_memzero_inst_supply ns rs` >>
  `f = apply_memzero_inst_supply ns rs` by simp[Abbr `f`] >>
  `mm_flat_map_supply f supply (TAKE h is) = (TAKE h is,supply)` by
    metis_tac[mm_zero_window_phi_prefix] >>
  Cases_on `mm_flat_map_supply f supply (DROP h is)` >>
  rename1 `mm_flat_map_supply f supply (DROP h is) = (out,es)` >>
  `EVERY (\i. i.inst_opcode <> PHI) out` by
    (simp[NoAsms, EVERY_MEM] >> rpt strip_tac >>
     `MEM i (DROP h is)` by
       (irule (Q.ISPECL [`f:ir_supply -> instruction -> instruction list # ir_supply`,
         `\i:instruction. i.inst_opcode = PHI`] mm_flat_map_supply_origin) >>
        metis_tac[apply_memzero_inst_supply_phi_origin]) >>
     qpat_assum `EVERY _ (DROP h is)` (mp_tac o REWRITE_RULE[EVERY_MEM]) >>
     disch_then (qspec_then `i` mp_tac) >> BETA_TAC >>
     asm_rewrite_tac[]) >>
  `bb'.bb_instructions = TAKE h is ++ out` by
    (`mm_flat_map_supply f supply is = (TAKE h is ++ out,es)` by
       (drule_all mm_local_flat_map_supply_append >> pure_rewrite_tac[TAKE_DROP] >>
        simp[NoAsms]) >>
     qpat_assum `transform_block_memzero_supply _ _ _ = _` mp_tac >>
     qpat_assum `is = bb.bb_instructions` (fn th => pure_rewrite_tac
       [transform_block_memzero_supply_def, GSYM th]) >>
     qpat_assum `memzero_group_edits (scan_block_memzero dfg bb).mz_flushed = _`
       (fn th => pure_rewrite_tac [th]) >>
     simp[NoAsms] >>
     qpat_assum `f = _` (fn th => pure_rewrite_tac[GSYM th]) >>
     qpat_assum `mm_flat_map_supply f supply is = _` (fn th => simp[NoAsms, th]) >>
     strip_tac >>
     qpat_assum `_ = bb'` (fn th => simp[NoAsms, GSYM th])) >>
  `phi_prefix_length bb'.bb_instructions = h /\
    (!u. eval_phis u bb'.bb_instructions = eval_phis u is)` by
    (qpat_assum `bb'.bb_instructions = _` SUBST1_TAC >>
     conj_tac
     >- (`phi_prefix_length (TAKE h is ++ out) = phi_prefix_length (TAKE h is)` by
           (irule dftIndexedExecTheory.dft_phi_prefix_append >> first_assum ACCEPT_TAC) >>
         qpat_assum `phi_prefix_length (TAKE h is ++ out) = _` SUBST1_TAC >>
         qspecl_then [`TAKE h is`,`DROP h is`] mp_tac dftIndexedExecTheory.dft_phi_prefix_append >>
         pure_rewrite_tac[TAKE_DROP] >>
         qpat_assum `EVERY _ (DROP h is)` (fn th => simp[NoAsms, th]) >>
         qpat_assum `h = phi_prefix_length is` (fn th => metis_tac[th])) >>
     qx_gen_tac `u` >>
     `eval_phis u (TAKE h is ++ out) = eval_phis u (TAKE h is)` by
       (irule dftIndexedExecTheory.dft_eval_phis_append >> first_assum ACCEPT_TAC) >>
     qpat_assum `eval_phis u (TAKE h is ++ out) = _` SUBST1_TAC >>
     qspecl_then [`TAKE h is`,`DROP h is`,`u`] mp_tac dftIndexedExecTheory.dft_eval_phis_append >>
     pure_rewrite_tac[TAKE_DROP] >>
     qpat_assum `EVERY _ (DROP h is)` (fn th => simp[NoAsms, th]) >>
     metis_tac[]) >>
  reverse (qspecl_then [`s`,`is`] strip_assume_tac venomExecSemanticsTheory.eval_phis_ok_or_error_defs)
  >- (qspecl_then [`t0`,`is`] strip_assume_tac venomExecSemanticsTheory.eval_phis_ok_or_error_defs
      >- (rename1 `eval_phis t0 is = OK tp` >>
          mp_tac (Q.INST [`s` |-> `t0`,`t` |-> `s`,`sp` |-> `tp`,`insts` |-> `is`] phi_entry_pair) >>
          impl_tac >- (rpt conj_tac >- metis_tac[stateEquivProofsTheory.state_equiv_sym] >- (simp[NoAsms,EVERY_MEM] >> metis_tac[]) >> first_assum ACCEPT_TAC) >>
          qpat_assum `eval_phis s is = Error e` (fn th => simp[NoAsms,th]))
      >> gvs[run_block_def,lift_result_def]) >>
  rename1 `eval_phis s is = OK sp` >>
  `?tp. eval_phis t0 is = OK tp /\
    state_equiv excluded (sp with vs_inst_idx := h) (tp with vs_inst_idx := h)` by
    (irule phi_entry_pair >> conj_tac
     >- (simp[NoAsms, EVERY_MEM] >> metis_tac[]) >>
     qexists `s` >> asm_rewrite_tac[]) >>
  rename1 `eval_phis t0 is = OK tp` >>
  `(sp with vs_inst_idx := h).vs_current_bb = bb.bb_label` by
    (simp[NoAsms] >> metis_tac[venomExecProofsTheory.eval_phis_preserves_current_bb]) >>
  `lookup_block bb.bb_label fn0.fn_blocks = SOME bb` by metis_tac[] >>
  `EVERY (\((p,d',id),fn,i,t). p = [] ==> static_mem_ok eom ctx fn i t)
       (trace_block [] (SUC d) fuel ctx fn0 bb (sp with vs_inst_idx := h))` by
    (qpat_assum `!sp. eval_phis s is = OK sp ==> EVERY _ _`
       (qspec_then `sp` MATCH_MP_TAC) >>
     first_assum ACCEPT_TAC) >>
  `run_block fuel ctx bb s = exec_block fuel ctx bb (sp with vs_inst_idx := h)` by
    (qpat_assum `is = bb.bb_instructions` (fn th => pure_rewrite_tac[run_block_def,GSYM th]) >>
     qpat_assum `eval_phis s is = OK sp` (fn th => simp[NoAsms,th]) >>
     metis_tac[]) >>
  SUBGOAL_THEN ``~(?err. exec_block fuel ctx bb (sp with vs_inst_idx := h) = Error err) \/
     ?entry es. fn_entry_state fn0 entry /\ le_occ_prefix ctx fn0 entry es (EL h is) (sp with vs_inst_idx := h)`` ASSUME_TAC
  >- (qpat_assum `_ \/ (!sp. eval_phis s is = OK sp ==> _)` mp_tac >>
      qpat_assum `run_block fuel ctx bb s = _` (fn th => pure_rewrite_tac[th]) >>
      qpat_assum `eval_phis s is = OK sp` (fn th => simp[NoAsms,th])) >>
  `(sp with vs_inst_idx := h).vs_inst_idx = h /\
   (tp with vs_inst_idx := h).vs_inst_idx = h` by simp[NoAsms] >>
  mp_tac (Q.INST [`s` |-> `sp with vs_inst_idx := h`,
    `t0` |-> `tp with vs_inst_idx := h`,`d` |-> `SUC d`] mm_local_zero_early_post_phi) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      qpat_assum `!sp n H. _` (qspec_then `sp` mp_tac) >>
      qpat_assum `run_block fuel ctx bb s = _` (fn th => pure_rewrite_tac[th]) >>
      qpat_assum `eval_phis s is = OK sp` (fn th => simp[NoAsms,th])) >>
  disch_then (EVERY o map ASSUME_TAC o CONJUNCTS) >>
  `run_block fuel ctx bb' t0 = exec_block fuel ctx bb' (tp with vs_inst_idx := h)` by
    (pure_rewrite_tac[run_block_def] >> asm_rewrite_tac[] >> simp[NoAsms]) >>
  qpat_assum `run_block fuel ctx bb s = _` (fn th => pure_rewrite_tac[th]) >>
  qpat_assum `run_block fuel ctx bb' t0 = _` (fn th => pure_rewrite_tac[th]) >>
  qpat_assum `!u. eval_phis u bb'.bb_instructions = _` (fn th => pure_rewrite_tac[th]) >>
  qpat_assum `phi_prefix_length bb'.bb_instructions = h` (fn th => pure_rewrite_tac[th]) >>
  qpat_assum `eval_phis s is = OK sp` (fn th => pure_rewrite_tac[th]) >>
  qpat_assum `eval_phis t0 is = OK tp` (fn th => simp[NoAsms,th]) >>
  conj_tac >- first_assum ACCEPT_TAC >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  `{bb.bb_label} SUBSET bb.bb_label INSERT L` by simp[] >>
  simp[NoAsms, EVERY_MEM, pairTheory.FORALL_PROD] >>
  rpt gen_tac >>
  disch_then (fn member =>
    qpat_assum `EVERY _ (trace_block [] (SUC d) fuel ctx fn' bb' _)`
      (assume_tac o SIMP_RULE (srw_ss()) [] o
       C MATCH_MP member o REWRITE_RULE [EVERY_MEM])) >>
  irule mm_mem_ok_mono >>
  qexists `{bb.bb_label}` >>
  conj_tac >> first_assum ACCEPT_TAC
QED
