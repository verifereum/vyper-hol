(* Replay the zero phase between memory-observing instructions. *)
Theory mmLocalZeroWindowProofs
Ancestors
  mmLocalStructureProofs mmSupplyWfProofs mmSupplySsaProofs mmTraceProofs
  venomExecutionReplayProps venomWriteReplayProps mmWfProofs mmCopyEquiv
  mmCopy mmScan mmTransform mmTransformSupply
  venomInst venomState venomExecSemantics venomEffects venomWf stateEquiv execEquivProofs
  list rich_list pair words arithmetic sorting
Libs
  wordsLib

Overload static_mem_ok[local] = ``mmTraceProofs$mm_static_mem_ok``

Triviality mm_zero_window_retains:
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

Triviality mm_zero_window_source_endpoint:
  get_instruction bb s.vs_inst_idx = SOME i /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  static_mem_ok eom ctx fn i s /\ eom < dimword (:256) /\
  (i.inst_opcode = MSTORE /\ i.inst_operands = [Lit dst; Lit 0w] /\ len = 32 \/
   i.inst_opcode = CALLDATACOPY /\
   ?v w. i.inst_operands = [Lit dst; Var v; Lit w] /\
         IS_SOME (lookup_var v s) /\ len = w2n w) ==>
  w2n dst + len < dimword (:256)
Proof
  strip_tac >>
  `i.inst_opcode IN {MSTORE; CALLDATACOPY}` by fs[] >>
  `~in_revert_forward fn s` by
    (simp[contextCodegenRelTheory.in_revert_forward_def] >> strip_tac >>
     drule_all memSafeRunTheory.revert_forward_at_opcode >> gvs[]) >>
  qpat_x_assum `static_mem_ok _ _ _ _ _` mp_tac >>
  simp[mm_static_mem_ok_def, unitMemInvTheory.inst_mem_ranges_def, EVERY_APPEND] >>
  Cases_on `i.inst_opcode = MSTORE` >>
  gvs[codegenRelTheory.source_memory_write_ranges_def,
    codegenRelTheory.fixed_source_write_range_def,
    codegenRelTheory.sized_source_write_range_def, eval_operand_def] >>
  rpt (CASE_TAC >> gvs[]) >> rw[] >>
  mp_tac (Q.ISPEC `dst:256 word` w2n_lt) >> simp[] >> decide_tac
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
         inst_operands := []; inst_outputs := [v] |> /\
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
