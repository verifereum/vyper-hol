Theory o2LoweringNamesUsersScratch
Ancestors
  loweringShapeProps loweringShapeDefs loweringStateRelDefs compileUnit
  functionInlinerRestoreContract pointerClosure pointerConfinedDefs extendRestoreGeometry
  linkedStructFields linkedEntryStructAcyclic functionInlinerRestoreDiscipline
  lowerDloadPtrClosure
  loweringCallBudgetHistory venomExecProofs venomWf bodyFullExtendCodeCuts
  runtimePeakMemoryCode runtimePeakMemoryPackage loweringOutputFreshness linkedDeployDallocaWindows cfgTransform slotLoopFirstRepeat wordCopyFirstRepeat
  exprLoweringProps stmtLoweringMono
  venomInstructionPositionProps stmtLowering fragExec
  compileEnv context emitHelper emitHelperProps venomInst typedCopyDomain vyperTypeContract
  typedArrayLoopCode typedArrayLoopStructure abiStaticLoopCode typedCopyAgreement
  typedWordStoreProps abiEncoderLeafRaw typedBytesStoreProps bytesCopyCode typedDynLoopCode
  memoryStoreCode dynCopyCode
  aggregateCodeTrace aggregateTypedCopyRawShape bodyFullStoreSlotsStaticLayout
  runtimePeakScopedSuppliersScratch compileUnitPackageShape loweringShapeSource vyperCompiler
  deployUnitProducers
  list rich_list pred_set relation arithmetic

val flat_bytestring_copy_len = SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def,
  comp_bind_assoc, fragFuelTheory.comp_bind_return] compile_bytestring_copy_len_def;

Theorem restore_loop_counter_excluded:
  root NOTIN counters /\
  (!i v. MEM i (fn_insts fn) /\ MEM v i.inst_outputs /\ v IN counters ==>
    !w. MEM (Var w) i.inst_operands ==> w IN counters) ==>
  DISJOINT (pointer_derived_vars fn {root}) counters
Proof
  strip_tac >>
  `pointer_derived_vars fn {root} SUBSET COMPL counters` suffices_by
    (simp[SUBSET_DEF, DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  irule ptr_derived_least >> simp[] >> metis_tac[]
QED

Theorem slot_loop_latch_counter_writers:
  end_slot_loop (counter,header,exit) st = ((),st') /\
  not_fresh_at st counter ==>
  !i v. MEM i (added_insts st st') /\ MEM v i.inst_outputs /\
    (v = counter \/ v = STRING #"%" (toString st.cs_next_var)) ==>
    !w. MEM (Var w) i.inst_operands ==>
      w = counter \/ w = STRING #"%" (toString st.cs_next_var)
Proof
  simp[end_slot_loop_def, emit_op_def, emit_inst_def, fresh_var_def, fresh_id_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def,
       emit_def, new_block_def, added_insts_def, state_insts_def,
       all_blocks_def, mk_inst_def, DROP_LENGTH_APPEND] >>
  strip_tac >> gvs[DROP_APPEND, DROP_LENGTH_TOO_LONG] >>
  `!m n k:num. m + n - (m + (n + k)) = 0` by decide_tac >>
  pop_assum (fn th => simp[th]) >> rpt strip_tac >> gvs[]
QED

Triviality restore_counter_name_inj:
  (toString m = toString n) <=> m = n
Proof
  metis_tac[fresh_var_distinct]
QED

Theorem word_copy_loop_counter_writers:
  compile_word_copy_loop_base src dst count_op LocMemory LocCode ctor imm st = (out,st') ==>
  !next. next = STRING #"%" (toString
      (st.cs_next_var + (if ctor /\ IS_SOME imm then 8 else 7))) ==>
    next <> STRING #"%" (toString st.cs_next_var) /\
    MEM next (FLAT (MAP (\i. i.inst_outputs) (added_insts st st'))) /\
    !i v. MEM i (added_insts st st') /\ MEM v i.inst_outputs /\
      (v = STRING #"%" (toString st.cs_next_var) \/ v = next) ==>
      !w. MEM (Var w) i.inst_operands ==>
        w = STRING #"%" (toString st.cs_next_var) \/ w = next
Proof
  Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_word_copy_loop_base_def, word_scale_def,
       compile_ptr_load_def, compile_ptr_store_def, compile_imm_store_word_def,
       emit_op_def, emit_inst_def, emit_void_def, fresh_label_def,
       fresh_var_def, fresh_id_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_def, new_block_def, added_insts_def,
       state_insts_def, all_blocks_def, mk_inst_def, DROP_LENGTH_APPEND] >>
  strip_tac >> gvs[DROP_APPEND, DROP_LENGTH_TOO_LONG] >>
  `!m n k:num. m + n - (m + (n + k)) = 0` by decide_tac >>
  pop_assum (fn th => simp[th]) >>
  rpt strip_tac >> gvs[restore_counter_name_inj]
QED

Theorem slot_loop_init_counter_writer:
  begin_slot_loop prefix count_op st = ((counter,header,exit),st') ==>
  counter = STRING #"%" (toString st.cs_next_var) /\
  (!i. MEM i (added_insts st st') /\ MEM counter i.inst_outputs ==>
    i.inst_operands = [Lit 0w])
Proof
  simp[begin_slot_loop_def, emit_op_def, emit_inst_def, fresh_label_def,
       fresh_var_def, fresh_id_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_def, new_block_def, added_insts_def,
       state_insts_def, all_blocks_def, mk_inst_def, DROP_LENGTH_APPEND] >>
  strip_tac >> gvs[DROP_APPEND, DROP_LENGTH_TOO_LONG] >>
  `!m n k:num. m + n - (m + (n + k)) = 0` by decide_tac >>
  pop_assum (fn th => simp[th]) >>
  rpt strip_tac >> gvs[restore_counter_name_inj]
QED


Theorem restore_redefined_from_live_positions:
  (!v. v IN roots ==> ?live.
    (closing.bb_label,SUC r) NOTIN live /\
    (!p q. inl_restore_unwritten_edge fn v p q /\ q IN live ==> p IN live) /\
    (!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\
      get_instruction bb k = SOME i /\ MEM (Var v) i.inst_operands ==>
      (lbl,k) IN live)) ==>
  inl_restore_redefined_before_use fn closing r roots
Proof
  rw[inl_restore_redefined_before_use_def] >>
  first_x_assum drule >> strip_tac >>
  `!p q. p NOTIN live /\ RTC (inl_restore_unwritten_edge fn v) p q ==> q NOTIN live` by
    (ho_match_mp_tac RTC_lifts_invariants >> metis_tac[]) >>
  res_tac >> metis_tac[]
QED

Theorem restore_redefined_in_single_entry_regions:
  (!v. v IN roots ==> ?region entry write_idx entry_bb writer.
    lookup_block entry fn.fn_blocks = SOME entry_bb /\
    get_instruction entry_bb write_idx = SOME writer /\
    MEM v writer.inst_outputs /\
    (!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\
      get_instruction bb k = SOME i /\ MEM (Var v) i.inst_operands ==>
      lbl IN region /\ (lbl = entry ==> write_idx < k) /\
      (lbl = closing.bb_label ==> k <= r)) /\
    (!lbl k bb i dst. lookup_block lbl fn.fn_blocks = SOME bb /\
      get_instruction bb k = SOME i /\ is_terminator i.inst_opcode /\
      MEM dst (extend_window_targets i) /\ dst IN region /\ dst <> entry ==>
      lbl IN region /\ (lbl = entry ==> write_idx < k) /\
      (lbl = closing.bb_label ==> k <= r))) ==>
  inl_restore_redefined_before_use fn closing r roots
Proof
  strip_tac >> irule restore_redefined_from_live_positions >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  qexists_tac `\(lbl,k). lbl IN region /\ (lbl = entry ==> write_idx < k) /\
                        (lbl = closing.bb_label ==> k <= r)` >>
  simp[IN_DEF, pairTheory.FORALL_PROD] >> reverse conj_tac
  >- metis_tac[IN_DEF] >>
  simp[inl_restore_unwritten_edge_def, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >> rename1 `get_instruction bb k = SOME inst` >>
  Cases_on `is_terminator inst.inst_opcode` >> gvs[]
  >- metis_tac[IN_DEF] >>
  rename1 `lookup_block lbl fn.fn_blocks = SOME bb` >>
  Cases_on `lbl = entry` >> gvs[]
  >- (Cases_on `entry = closing.bb_label` >> gvs[] >>
      `write_idx <> k` by metis_tac[optionTheory.SOME_11] >> decide_tac) >>
  Cases_on `lbl = closing.bb_label` >> gvs[] >> decide_tac
QED

Theorem word_copy_loop_body_defines_local_operands:
  compile_word_copy_loop_base src dst count_op LocMemory LocCode ctor imm st = (out,st') ==>
  ?loop_bb head entry. st'.cs_blocks = loop_bb::head::entry::st.cs_blocks /\
    !j v i. get_instruction loop_bb j = SOME i /\ MEM (Var v) i.inst_operands /\
      Var v <> src /\ Var v <> dst /\ imm <> SOME (Var v) /\
      v <> STRING #"%" (toString st.cs_next_var) ==>
      ?k writer. k < j /\ get_instruction loop_bb k = SOME writer /\
        MEM v writer.inst_outputs
Proof
  Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_word_copy_loop_base_def, word_scale_def, compile_ptr_load_def,
       compile_ptr_store_def, compile_imm_store_word_def, emit_op_def,
       emit_inst_def, emit_void_def, fresh_label_def, fresh_var_def, fresh_id_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, emit_def, new_block_def] >>
  strip_tac >> gvs[get_instruction_def, mk_inst_def] >>
  rpt strip_tac >> rename1 `j < _` >>
  `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/
   j = 6 \/ j = 7 \/ j = 8 \/ j = 9` by decide_tac >>
  gvs[] >> CONV_TAC (REDEPTH_CONV (numLib.BOUNDED_EXISTS_CONV ALL_CONV)) >> simp[]
QED

Theorem restore_redefined_for_block_local_operands:
  (!v. v IN roots ==> ?loop_bb.
    lookup_block loop_bb.bb_label fn.fn_blocks = SOME loop_bb /\
    loop_bb.bb_label <> closing.bb_label /\
    (!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\
      get_instruction bb k = SOME i /\ MEM (Var v) i.inst_operands ==>
      lbl = loop_bb.bb_label /\ ?j writer. j < k /\
        get_instruction loop_bb j = SOME writer /\ MEM v writer.inst_outputs)) ==>
  inl_restore_redefined_before_use fn closing r roots
Proof
  strip_tac >> irule restore_redefined_from_live_positions >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  qexists_tac `\(lbl,k). lbl = loop_bb.bb_label /\
    ?j writer. j < k /\ get_instruction loop_bb j = SOME writer /\
      MEM v writer.inst_outputs` >>
  gvs[IN_DEF, pairTheory.FORALL_PROD] >> reverse conj_tac
  >- metis_tac[] >>
  simp[inl_restore_unwritten_edge_def, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `get_instruction bb k = SOME i` >>
  Cases_on `is_terminator i.inst_opcode` >> gvs[IN_DEF] >>
  `j <> k` by metis_tac[optionTheory.SOME_11] >>
  goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> decide_tac
QED

Theorem restore_redefined_for_word_copy_body:
  compile_word_copy_loop_base src dst count_op LocMemory LocCode ctor imm st = (out,st') /\
  st'.cs_blocks = loop_bb::blocks /\
  lookup_block loop_bb.bb_label fn.fn_blocks = SOME loop_bb /\
  loop_bb.bb_label <> closing.bb_label /\
  (!v. v IN roots ==> Var v <> src /\ Var v <> dst /\ imm <> SOME (Var v) /\
      v <> STRING #"%" (toString st.cs_next_var)) /\
  (!lbl k bb i v. lookup_block lbl fn.fn_blocks = SOME bb /\
    get_instruction bb k = SOME i /\ v IN roots /\ MEM (Var v) i.inst_operands ==>
    lbl = loop_bb.bb_label) ==>
  inl_restore_redefined_before_use fn closing r roots
Proof
  strip_tac >> drule word_copy_loop_body_defines_local_operands >> strip_tac >> gvs[] >>
  irule restore_redefined_for_block_local_operands >> rpt strip_tac >>
  qexists_tac `loop_bb` >> simp[] >> rpt strip_tac >>
  `lbl = loop_bb.bb_label` by metis_tac[] >> gvs[] >>
  metis_tac[]
QED

Triviality restore_window_prefix_targets:
  EVERY (\i. EVERY (\l. l NOTIN targets) (extend_window_targets i)) (TAKE a code) /\
  k < a /\ k < LENGTH code ==>
  !dst. MEM dst (extend_window_targets (EL k code)) ==> dst NOTIN targets
Proof
  simp[EVERY_EL, LENGTH_TAKE_EQ, EL_TAKE] >> rpt strip_tac >>
  first_x_assum (qspec_then `k` mp_tac) >>
  impl_tac >- (IF_CASES_TAC >> decide_tac) >>
  metis_tac[MEM_EL]
QED

Triviality restore_window_incoming:
  extend_restore_ok bbs opening a mids closing r /\ opening <> closing /\
 MEM bb bbs /\ k < LENGTH bb.bb_instructions /\
 MEM dst (extend_window_targets (EL k bb.bb_instructions)) /\
 dst IN closing.bb_label INSERT set (MAP (\b. b.bb_label) mids) ==>
  (bb = opening /\ a < k) \/ (MEM bb mids /\ bb <> closing /\ bb <> opening)
Proof
  strip_tac >>
  qpat_x_assum `extend_restore_ok _ _ _ _ _ _` mp_tac >>
  simp[extend_restore_ok_def, LET_THM] >> strip_tac >>
  Cases_on `bb = opening`
  >- (`a < k` suffices_by simp[] >> spose_not_then assume_tac >>
      `extend_window_targets (EL a bb.bb_instructions) = []` by
        (qpat_x_assum `bb = opening` SUBST1_TAC >> simp[extend_window_targets_def]) >>
      `k <> a` by metis_tac[MEM] >>
      `k < a` by decide_tac >>
      qpat_x_assum `bb = opening` SUBST_ALL_TAC >>
      mp_tac (Q.INST [`targets` |-> `closing.bb_label INSERT
        set (MAP (\bb. bb.bb_label) mids)`, `code` |-> `opening.bb_instructions`,
        `a` |-> `a`, `k` |-> `k`] restore_window_prefix_targets) >>
      gvs[] >> metis_tac[]) >>
  `~MEM closing mids` by
    (fs[EVERY_MEM, MEM_FLAT, MEM_MAP] >> metis_tac[EL_MEM]) >>
  `MEM bb mids` suffices_by metis_tac[] >>
  spose_not_then assume_tac >>
  qpat_x_assum `!blk. _ ==> EVERY _ blk.bb_instructions`
    (qspec_then `bb` mp_tac) >>
  qpat_x_assum `dst IN _` mp_tac >>
  simp[EVERY_MEM, EXISTS_MEM] >> metis_tac[EL_MEM]
QED

Theorem restore_window_root_redefined:
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
 (EL a opening.bb_instructions).inst_outputs = [root] /\
 (!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\
   get_instruction bb k = SOME i /\ MEM (Var root) i.inst_operands ==>
    (bb = closing /\ k = r) \/ inl_restore_inside opening a mids closing r bb k) ==>
  inl_restore_redefined_before_use fn closing r {root}
Proof
  strip_tac >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\bb. MEM bb fn.fn_blocks) mids /\ a < LENGTH opening.bb_instructions /\
  (opening = closing ==> mids = [] /\ a < r) /\
  (opening <> closing ==> opening.bb_label <> closing.bb_label /\ ~MEM opening mids)` by
    (fs[extend_restore_ok_def, LET_THM, MEM_MAP] >> metis_tac[]) >>
  irule restore_redefined_in_single_entry_regions >> simp[] >>
  qexistsl_tac [`opening.bb_label INSERT closing.bb_label INSERT
                  set (MAP (\b. b.bb_label) mids)`,
                `opening.bb_label`, `a`, `opening`, `EL a opening.bb_instructions`] >>
  simp[venomExecProofsTheory.wf_lookup_block, get_instruction_def] >>
  `!lbl bb. lookup_block lbl fn.fn_blocks = SOME bb ==>
     MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM, venomExecProofsTheory.lookup_block_label] >>
  `!bb. MEM bb fn.fn_blocks ==>
      (bb.bb_label = opening.bb_label <=> bb = opening) /\
     (bb.bb_label = closing.bb_label <=> bb = closing)` by
    metis_tac[venomExecProofsTheory.same_label_same_block] >>
  `opening <> closing ==> ~MEM closing mids` by
    (strip_tac >> fs[extend_restore_ok_def, LET_THM, EVERY_MEM, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM]) >>
  conj_tac
  >- (rpt strip_tac >>
      `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by metis_tac[] >>
      `bb = closing /\ k = r \/ inl_restore_inside opening a mids closing r bb k` by
        (first_x_assum irule >>
         simp[get_instruction_def] >> metis_tac[]) >>
      Cases_on `opening = closing` >> gvs[inl_restore_inside_def, MEM_MAP]
      >- (disj2_tac >> disj2_tac >> qexists_tac `bb` >> metis_tac[]) >>
      metis_tac[LESS_IMP_LESS_OR_EQ]) >>
  Cases_on `opening = closing` >> gvs[] >>
  rpt gen_tac >> strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by metis_tac[] >>
  `dst IN closing.bb_label INSERT set (MAP (\b. b.bb_label) mids)` by simp[] >>
  drule_all restore_window_incoming >> strip_tac >> gvs[MEM_MAP] >> metis_tac[]
QED

Theorem typed_staging_loop_body_prefix:
  src_ty <> elem /\
  stage_extend_source cenv src src_ty elem st = (scratch,st') /\
  fn_has_code st st' fn ==>
  ?loop loop_start copy_start copy_end src_data dst_data src_elem dst_elem.
    src_elem = Var (STRING #"%" (toString (loop_start.cs_next_var + 2))) /\
    dst_elem = Var (STRING #"%" (toString (loop_start.cs_next_var + 3))) /\
    copy_start.cs_current_bb = loop_start.cs_current_bb /\
    copy_start.cs_blocks = loop_start.cs_blocks /\
    MAP (\i. (i.inst_opcode,i.inst_operands,i.inst_outputs))
      copy_start.cs_current_insts =
      [(MUL,[Var (FST loop); Lit (n2w (type_memory_bytes cenv src_ty))],
        [STRING #"%" (toString loop_start.cs_next_var)]);
       (MUL,[Var (FST loop); Lit (n2w (type_memory_bytes cenv elem))],
        [STRING #"%" (toString (loop_start.cs_next_var + 1))]);
       (ADD,[src_data; Var (STRING #"%" (toString loop_start.cs_next_var))],
        [STRING #"%" (toString (loop_start.cs_next_var + 2))]);
       (ADD,[dst_data; Var (STRING #"%" (toString (loop_start.cs_next_var + 1)))],
        [STRING #"%" (toString (loop_start.cs_next_var + 3))])] /\
    compile_store_memory_typed cenv dst_elem elem src_elem src_ty copy_start =
      ((),copy_end) /\ end_slot_loop loop copy_end = ((),st')
Proof
  strip_tac >> drule_all extend_stage_widened_cuts >> strip_tac >>
  rename1 `begin_slot_loop "typed_elem_copy" loop_count before_loop = (slot_loop,loop_start)` >>
  rename1 `compile_store_memory_typed cenv dst_elem elem src_elem src_ty copy_start = ((),copy_end)` >>
  qexistsl_tac [`slot_loop`, `loop_start`, `copy_start`, `copy_end`,
                `src_data`, `dst_data`, `src_elem`, `dst_elem`] >>
  simp[] >>
  `loop_start.cs_current_insts = []` by
    (PairCases_on `slot_loop` >>
     qpat_x_assum `begin_slot_loop _ _ _ = _` mp_tac >>
     simp[begin_slot_loop_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
          emit_op_def, emit_inst_def, emit_def, new_block_def, fresh_label_def,
          fresh_var_def, fresh_id_def] >>
     strip_tac >> gvs[]) >>
  gvs[emit_op_def, emit_def, fresh_var_def, fresh_id_def, comp_bind_def, comp_return_def,
      comp_ignore_bind_def, mk_inst_def]
QED

Theorem slot_loop_counters_excluded_from_pointer_closure:
  begin_slot_loop prefix count_op st = ((counter,header,exit),work_start) /\
  end_slot_loop (counter,header,exit) latch = ((),st') /\
  not_fresh_at latch counter /\ work_start.cs_next_var <= latch.cs_next_var /\
  shape_base_state work_start /\
  next = STRING #"%" (toString latch.cs_next_var) /\
  root <> counter /\ root <> next /\
  fn_insts fn = pre ++ added_insts st work_start ++ work ++
                added_insts latch st' ++ post /\
  EVERY (shape_inst_names (\v. v <> counter /\ v <> next)) (pre ++ work ++ post) ==>
  DISJOINT (pointer_derived_vars fn {root}) {counter;next}
Proof
  strip_tac >> irule restore_loop_counter_excluded >> simp[] >>
  `!i. MEM i (added_insts st work_start) ==> MEM i (state_insts work_start)` by
    metis_tac[added_insts_def, MEM_DROP_IMP] >>
  `!i. MEM i (added_insts st work_start) ==> ~MEM next i.inst_outputs` by
    (rpt strip_tac >>
     `not_fresh_at work_start next` by metis_tac[shape_base_state_def] >>
     fs[not_fresh_at_def] >> metis_tac[]) >>
  drule slot_loop_init_counter_writer >> strip_tac >>
  mp_tac (Q.INST [`st` |-> `latch`] slot_loop_latch_counter_writers) >>
  impl_tac >- simp[] >> strip_tac >>
  fs[MEM_APPEND, EVERY_MEM, shape_inst_names_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem word_copy_loop_counters_excluded_from_pointer_closure:
  compile_word_copy_loop_base src dst count_op LocMemory LocCode ctor imm st = (out,st') /\
  counter = STRING #"%" (toString st.cs_next_var) /\
  next = STRING #"%" (toString (st.cs_next_var + (if ctor /\ IS_SOME imm then 8 else 7))) /\
  root <> counter /\ root <> next /\
  fn_insts fn = pre ++ added_insts st st' ++ post /\
  EVERY (shape_inst_names (\v. v <> counter /\ v <> next)) (pre ++ post) ==>
  DISJOINT (pointer_derived_vars fn {root}) {counter;next}
Proof
  strip_tac >> irule restore_loop_counter_excluded >>
  mp_tac word_copy_loop_counter_writers >> simp[] >> strip_tac >>
  fs[MEM_APPEND, EVERY_MEM, shape_inst_names_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality restore_window_plain_operand:
  shape_mode_extends VP static internal LP st0 st1 /\ plain_operand VP st0 op ==>
  plain_operand (\x. VP x /\ ~(~not_fresh_at st0 x /\ not_fresh_at st1 x)) st1 op
Proof
  strip_tac >> drule_all plain_operand_mono_mode >> strip_tac >>
  Cases_on `op` >> gvs[plain_operand_def]
QED

Triviality restore_window_retpc_operand:
  shape_mode_extends VP static internal LP st0 st1 /\ retpc_operand VP st0 op ==>
  retpc_operand (\x. VP x /\ ~(~not_fresh_at st0 x /\ not_fresh_at st1 x)) st1 op
Proof
  strip_tac >> drule_all retpc_operand_mono_mode >> strip_tac >>
  Cases_on `op` >> gvs[retpc_operand_def]
QED

Triviality restore_window_loc:
  shape_mode_extends VP static internal LP st0 st1 /\ loc_shape_ok VP st0 loc ==>
  loc_shape_ok (\x. VP x /\ ~(~not_fresh_at st0 x /\ not_fresh_at st1 x)) st1 loc
Proof
  Cases_on `loc` >> simp[loc_shape_ok_def] >> metis_tac[SIMP_RULE (srw_ss()) [] restore_window_plain_operand]
QED

Theorem window_names_excluded:
  shape_mode_extends VP static internal LP st0 st1 /\
  shape_fresh_names VP st1 /\ cenv_shape_mode_ok VP static st0 cenv ==>
  shape_fresh_names
    (\x. VP x /\ ~(~not_fresh_at st0 x /\ not_fresh_at st1 x)) st1 /\
  cenv_shape_mode_ok
    (\x. VP x /\ ~(~not_fresh_at st0 x /\ not_fresh_at st1 x)) static st1 cenv

Proof
  rw[shape_fresh_names_def, cenv_shape_mode_ok_def]
  >- metis_tac[SIMP_RULE (srw_ss()) [] restore_window_loc]
  >- metis_tac[SIMP_RULE (srw_ss()) [] restore_window_loc]
  >- metis_tac[SIMP_RULE (srw_ss()) [] restore_window_loc] >>
  BasicProvers.every_case_tac >> gvs[] >>
  metis_tac (map (SIMP_RULE (srw_ss()) [])
    [restore_window_plain_operand, restore_window_retpc_operand])
QED

Theorem restore_window_confined_from_names:
  fn_insts fn = pre ++ [EL a opening.bb_instructions] ++
    inl_restore_interior opening a mids closing r ++
    [EL r closing.bb_instructions] ++ post /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
  (EL r closing.bb_instructions).inst_opcode = SETFMP /\ root IN names /\
  (!v. v IN names ==> ~MEM (Var v) (EL a opening.bb_instructions).inst_operands) /\
  EVERY (shape_inst_names (\v. v NOTIN names)) (pre ++ post) /\
  (!i u v. MEM i (inl_restore_interior opening a mids closing r) /\
    MEM (Var u) i.inst_operands /\ u IN names /\
    is_pointer_preserving_op i.inst_opcode /\ MEM v i.inst_outputs ==> v IN names) ==>
  inl_restore_confined fn opening a mids closing r
Proof
  strip_tac >>
  `pointer_derived_vars fn {root} SUBSET names` by
    (irule ptr_derived_least >> simp[] >>
     fs[MEM_APPEND, EVERY_MEM, shape_inst_names_def,
        pointerConfinedDefsTheory.is_pointer_preserving_op_def] >>
     rpt strip_tac >> gvs[pointerConfinedDefsTheory.is_pointer_preserving_op_def] >>
     metis_tac[]) >>
  simp[inl_restore_confined_def] >>
  fs[MEM_APPEND, EVERY_MEM, shape_inst_names_def, SUBSET_DEF] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality restore_confined_operand_positions:
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  inl_restore_confined fn opening a mids closing r /\
  v IN pointer_derived_vars fn {root} /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i /\
  MEM (Var v) i.inst_operands ==>
  (bb = closing /\ k = r) \/ inl_restore_inside opening a mids closing r bb k
Proof
  strip_tac >>
  `!(xs:instruction list) n i. MEM i (TAKE n xs) ==>
     ?k. k < LENGTH xs /\ k < n /\ EL k xs = i` by
    (simp[Once MEM_EL, LENGTH_TAKE_EQ] >> rpt strip_tac >>
     qexists_tac `n'` >> Cases_on `n <= LENGTH xs` >> gvs[EL_TAKE] >> decide_tac) >>
  `!i. MEM i (inl_restore_interior opening a mids closing r) ==>
     ?bb k. inl_restore_inside opening a mids closing r bb k /\
            k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i` by
    (Cases_on `opening = closing` >>
     simp[inl_restore_interior_def, inl_restore_inside_def, MEM_FLAT, MEM_MAP, PULL_EXISTS]
     >- (rpt strip_tac >> qpat_x_assum `!xs n i. MEM i (TAKE n xs) ==> _`
           (drule_then strip_assume_tac) >>
         rename1 `offset < r - SUC a` >>
         `offset + SUC a < LENGTH closing.bb_instructions` by (fs[LENGTH_DROP] >> decide_tac) >>
         qexists_tac `offset + SUC a` >> fs[EL_DROP] >> decide_tac) >>
     simp[MEM_DROP, MEM_APPEND] >> rpt strip_tac
     >- (qexistsl_tac [`opening`, `m + SUC a`] >> simp[]) >>
     metis_tac[MEM_EL]) >>
  fs[get_instruction_def] >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `MEM (EL k bb.bb_instructions) (fn_insts fn)` by
    (simp[fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM]) >>
  `EL k bb.bb_instructions = EL r closing.bb_instructions \/
   MEM (EL k bb.bb_instructions) (inl_restore_interior opening a mids closing r)` by
    (gvs[inl_restore_confined_def] >> metis_tac[]) >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
   EVERY (\b. MEM b fn.fn_blocks) mids /\ r < LENGTH closing.bb_instructions` by
    fs[extend_restore_ok_def, LET_THM] >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def]
  >- metis_tac[fn_inst_ids_distinct_position_unique] >>
  qpat_x_assum `!i. MEM i (inl_restore_interior _ _ _ _ _) ==> _`
    (drule_then strip_assume_tac) >>
  `MEM bb' fn.fn_blocks` by
    (Cases_on `opening = closing` >> fs[inl_restore_inside_def, EVERY_MEM] >> metis_tac[]) >>
  metis_tac[fn_inst_ids_distinct_position_unique]
QED

Theorem restore_confined_root_redefined:
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  inl_restore_confined fn opening a mids closing r ==>
  inl_restore_redefined_before_use fn closing r {root}
Proof
  strip_tac >> irule restore_window_root_redefined >> simp[] >>
  qexistsl_tac [`a`, `mids`, `opening`] >> simp[] >>
  `root IN pointer_derived_vars fn {root}` by
    metis_tac[pointer_derived_vars_roots, FINITE_SING, IN_SING, SUBSET_DEF] >>
  rpt strip_tac >> irule restore_confined_operand_positions >>
  rpt (goal_assum (drule_at Any)) >> simp[]
QED

Theorem restore_window_redefined_from_derived:
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  inl_restore_confined fn opening a mids closing r /\
  inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {root} DELETE root) ==>
  inl_restore_redefined_before_use fn closing r (pointer_derived_vars fn {root})
Proof
  strip_tac >>
  drule_all restore_confined_root_redefined >> strip_tac >>
  fs[inl_restore_redefined_before_use_def] >>
  rpt strip_tac >> Cases_on `v = root` >> gvs[] >> metis_tac[]
QED

(* Unit statement to discharge after the loop case.
Theorem lowered_inl_restore_discipline:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bytecode
   else lower_vyper_runtime_unit_mods mods exps rpolicy) = SOME unit ==>
  EVERY inl_restore_discipline unit.cu_context.ctx_functions

*)

(* Inputs to the reader/writer proofs for a single emitted copy fragment. *)
val restore_copy_cut = ``
  \fn closing r v st st'.
    wf_function fn /\ fn_has_code st st' fn /\
    ~not_fresh_at st v /\ not_fresh_at st' v /\
    ~MEM (EL r closing.bb_instructions) (added_insts st st') /\
    (!i. MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands ==>
      MEM i (added_insts st st')) /\
    (!i lbl. MEM i (fn_insts fn) /\ MEM lbl (added_labels st st') /\
       MEM lbl (extend_window_targets i) ==> MEM i (added_insts st st'))
``;

Definition run_blocks_def:
  run_blocks st st' = REVERSE (emitted_blocks st st') ++
    [<|bb_label := st'.cs_current_bb; bb_instructions := st'.cs_current_insts|>]
End

Definition run_position_def:
  run_position st st' lbl k <=>
    (?bb. lookup_block lbl (run_blocks st st') = SOME bb /\
          k < LENGTH bb.bb_instructions) /\
    (lbl = st.cs_current_bb ==> LENGTH st.cs_current_insts <= k)
End

Theorem restore_run_blocks_layout:
  cs_extends st st' ==>
  all_blocks st' = REVERSE st.cs_blocks ++ run_blocks st st' /\
  ?first tail code. run_blocks st st' = first::tail /\
    first.bb_label = st.cs_current_bb /\
    first.bb_instructions = st.cs_current_insts ++ code /\
    added_insts st st' = code ++ FLAT (MAP (\bb. bb.bb_instructions) tail) /\
    added_labels st st' = MAP (\bb. bb.bb_label) tail
Proof
  strip_tac >>
  `?new. st'.cs_blocks = new ++ st.cs_blocks` by fs[cs_extends_def] >>
  `all_blocks st' = REVERSE st.cs_blocks ++ run_blocks st st'` by
    simp[run_blocks_def, all_blocks_def, emitted_blocks_append, REVERSE_APPEND] >> simp[] >>
  drule_then strip_assume_tac cs_extends_block_stream >>
  `run_blocks st st' = <|bb_label := st.cs_current_bb;
    bb_instructions := st.cs_current_insts ++ insts|> :: tail` by fs[] >>
  drule_then mp_tac block_labels_cs_extends >>
  qpat_x_assum `all_blocks st' = REVERSE st.cs_blocks ++ [_] ++ _` SUBST1_TAC >>
  simp_tac bool_ss [all_blocks_def, MAP_APPEND, GSYM APPEND_ASSOC, MAP, APPEND,
                    APPEND_11, basic_block_accessors, CONS_11] >>
  strip_tac >> qexistsl_tac [`<|bb_label := st.cs_current_bb;
    bb_instructions := st.cs_current_insts ++ insts|>`, `tail`, `insts`] >> simp[]
QED

Triviality restore_run_read:
  fn_has_code st st' fn /\ lookup_block lbl (run_blocks st st') = SOME bb /\
  get_instruction bb k = SOME i ==>
  ?b. lookup_block lbl fn.fn_blocks = SOME b /\ get_instruction b k = SOME i
Proof
  strip_tac >>
  `MEM bb (run_blocks st st') /\ bb.bb_label = lbl` by
    metis_tac[venomExecProofsTheory.lookup_block_MEM, venomExecProofsTheory.lookup_block_label] >>
  fs[run_blocks_def, MEM_REVERSE, fn_has_code_def, IS_PREFIX_APPEND] >>
  gvs[get_instruction_def, EL_APPEND_EQN] >> metis_tac[]
QED

Triviality restore_run_inventory:
  cs_extends st st' /\ ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) ==>
  (MEM i (added_insts st st') <=>
   ?lbl k bb. lookup_block lbl (run_blocks st st') = SOME bb /\
     get_instruction bb k = SOME i /\
     (lbl = st.cs_current_bb ==> LENGTH st.cs_current_insts <= k))
Proof
  strip_tac >> drule_then strip_assume_tac restore_run_blocks_layout >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (run_blocks st st'))` by
    fs[MAP_APPEND, ALL_DISTINCT_APPEND] >>
  `!lbl bb. lookup_block lbl (run_blocks st st') = SOME bb <=>
    MEM bb (run_blocks st st') /\ bb.bb_label = lbl` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block, venomExecProofsTheory.lookup_block_MEM,
              venomExecProofsTheory.lookup_block_label] >>
  pop_assum (fn th => simp_tac bool_ss [th]) >>
  simp[get_instruction_def, AllCaseEqs(), PULL_EXISTS] >> eq_tac
  >- (simp[MEM_APPEND, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> strip_tac
      >- (qpat_x_assum `MEM i code` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
          qexistsl_tac [`LENGTH st.cs_current_insts + n`, `first`] >>
          simp[EL_APPEND_EQN]) >>
      qpat_x_assum `MEM i _.bb_instructions`
        (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      qexistsl_tac [`n`, `bb`] >> simp[] >>
      qpat_x_assum `ALL_DISTINCT (MAP _ (run_blocks _ _))` mp_tac >>
      simp[MEM_MAP] >> metis_tac[]) >>
  rpt strip_tac >> gvs[EL_APPEND_EQN, MEM_APPEND, MEM_FLAT, MEM_MAP]
  >- (disj1_tac >> irule EL_MEM >> decide_tac) >> metis_tac[EL_MEM]
QED

Triviality restore_run_position_read:
  cs_extends st st' /\ ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\ wf_function fn /\
  fn_has_code st st' fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  get_instruction bb k = SOME i ==>
  (MEM i (added_insts st st') <=> run_position st st' lbl k) /\
  (run_position st st' lbl k ==>
    ?b. lookup_block lbl (run_blocks st st') = SOME b /\ get_instruction b k = SOME i)
Proof
  strip_tac >>
  `run_position st st' lbl k ==> ?b. lookup_block lbl (run_blocks st st') = SOME b /\
    get_instruction b k = SOME i` by
    (rw[run_position_def] >>
     `get_instruction bb' k = SOME (EL k bb'.bb_instructions)` by simp[get_instruction_def] >>
     drule_all_then strip_assume_tac restore_run_read >> gvs[]) >>
  simp[] >> eq_tac >| [
    strip_tac >> drule_all_then (strip_assume_tac o iffLR) restore_run_inventory >>
    first_x_assum drule >> strip_tac >>
    drule_all_then strip_assume_tac restore_run_read >>
    fs[wf_function_def, get_instruction_def, AllCaseEqs()] >>
    imp_res_tac venomExecProofsTheory.lookup_block_MEM >>
    imp_res_tac venomExecProofsTheory.lookup_block_label >>
    rename1 `lookup_block run_lbl fn.fn_blocks = SOME run_bb` >>
    rename1 `EL run_k run_bb.bb_instructions = i` >>
    `run_bb = bb /\ run_k = k` by metis_tac[fn_inst_ids_distinct_position_unique] >>
    gvs[run_position_def] >> metis_tac[],
    fs[run_position_def] >> metis_tac[restore_run_inventory]]
QED

Triviality restore_copy_block_reads_after_writer:
  ^restore_copy_cut fn closing r v st st' /\ cs_extends st st' /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\ MEM closing fn.fn_blocks /\
  r < LENGTH closing.bb_instructions /\
  lookup_block label fn.fn_blocks = SOME writer_bb /\
  get_instruction writer_bb w = SOME writer /\
  MEM writer (added_insts st st') /\ MEM v writer.inst_outputs /\
  (!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\
    get_instruction bb k = SOME i /\ MEM (Var v) i.inst_operands ==>
    lbl = label /\ w < k) ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  `run_position st st' label w` by metis_tac[restore_run_position_read] >>
  `~(closing.bb_label = label /\ w < SUC r /\
     run_position st st' closing.bb_label (SUC r))` by
    (strip_tac >>
      `lookup_block closing.bb_label fn.fn_blocks = SOME closing` by
        fs[wf_function_def, fn_labels_def, venomExecProofsTheory.MEM_lookup_block] >>
      `get_instruction closing r = SOME (EL r closing.bb_instructions)` by
        simp[get_instruction_def] >>
      `run_position st st' closing.bb_label r` by
        (fs[run_position_def] >> rpt strip_tac >> res_tac >> decide_tac) >>
      metis_tac[restore_run_position_read]) >>
  irule restore_redefined_from_live_positions >> simp[] >>
  qexists_tac `\(lbl,k). lbl = label /\ w < k /\ run_position st st' lbl k` >>
  asm_simp_tac bool_ss [IN_DEF, pairTheory.FORALL_PROD, pairTheory.UNCURRY,
                       pairTheory.FST, pairTheory.SND] >>
  reverse conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `MEM i (fn_insts fn)` by
        (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_fn_insts, EL_MEM]) >>
      `MEM (Var v) i.inst_operands` by fs[IN_DEF] >>
      `MEM i (added_insts st st') /\ lbl = label /\ w < k` by metis_tac[] >>
      drule_all_then strip_assume_tac restore_run_position_read >> gvs[]) >>
  simp[inl_restore_unwritten_edge_def, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >> rename1 `get_instruction bb k = SOME i` >>
  Cases_on `is_terminator i.inst_opcode` >> gvs[] >>
  `k <> w` by metis_tac[optionTheory.SOME_11] >>
  fs[run_position_def] >> rpt strip_tac >> res_tac >> decide_tac
QED

Triviality restore_copy_region_reads_after_writer:
  ^restore_copy_cut fn closing r v st st' /\ cs_extends st st' /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\ MEM closing fn.fn_blocks /\
  r < LENGTH closing.bb_instructions /\
  lookup_block entry fn.fn_blocks = SOME writer_bb /\
  get_instruction writer_bb w = SOME writer /\ MEM v writer.inst_outputs /\
  (region st.cs_current_bb ==> st.cs_current_bb = entry /\ LENGTH st.cs_current_insts <= w) /\
  (!dst. region dst /\ dst <> entry ==> MEM dst (added_labels st st')) /\
  (!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\
    get_instruction bb k = SOME i /\ MEM (Var v) i.inst_operands ==>
    region lbl /\ (lbl = entry ==> w < k)) /\
  (!lbl k bb i dst. lookup_block lbl fn.fn_blocks = SOME bb /\
    get_instruction bb k = SOME i /\ MEM i (added_insts st st') /\
    region dst /\ dst <> entry /\ MEM dst (extend_window_targets i) ==>
    region lbl /\ (lbl = entry ==> w < k)) ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  `!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i ==>
    MEM i (fn_insts fn) /\ (MEM i (added_insts st st') <=> run_position st st' lbl k)` by
    (rpt strip_tac >> drule_all_then strip_assume_tac restore_run_position_read >>
     fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_fn_insts, EL_MEM]) >>
  `!lbl k. region lbl /\ (lbl = entry ==> w < SUC k) /\
    run_position st st' lbl (SUC k) ==> run_position st st' lbl k` by
    (rpt gen_tac >> simp[run_position_def] >> strip_tac >> conj_tac
     >- (goal_assum (drule_at Any) >> decide_tac) >>
     strip_tac >> gvs[] >> res_tac >> decide_tac) >>
  `~(region closing.bb_label /\ (closing.bb_label = entry ==> w < SUC r) /\
     run_position st st' closing.bb_label (SUC r))` by
    (strip_tac >>
     `lookup_block closing.bb_label fn.fn_blocks = SOME closing` by
       fs[wf_function_def, fn_labels_def, venomExecProofsTheory.MEM_lookup_block] >>
     `get_instruction closing r = SOME (EL r closing.bb_instructions)` by
       simp[get_instruction_def] >>
     metis_tac[]) >>
  irule restore_redefined_from_live_positions >> simp[] >>
  qexists_tac `\(lbl,k). region lbl /\ (lbl = entry ==> w < k) /\ run_position st st' lbl k` >>
  conj_tac >- (simp[IN_DEF] >> metis_tac[]) >>
  simp_tac bool_ss [IN_DEF, pairTheory.FORALL_PROD, pairTheory.ELIM_UNCURRY,
                    pairTheory.FST, pairTheory.SND] >>
  reverse conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `MEM (Var v) i.inst_operands` by fs[IN_DEF] >>
      `MEM i (fn_insts fn)` by metis_tac[] >>
      `MEM i (added_insts st st')` by metis_tac[] >> metis_tac[]) >>
  qpat_x_assum `~(region closing.bb_label /\ _)` kall_tac >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `inl_restore_unwritten_edge _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_restore_unwritten_edge_def]) >>
  rename1 `get_instruction bb k = SOME i` >>
  rename1 `lookup_block lbl fn.fn_blocks = SOME bb` >>
  Cases_on `is_terminator i.inst_opcode` >> fs[pairTheory.PAIR_EQ]
  >- (rename1 `MEM dst (extend_window_targets i)` >>
      `region dst /\ dst <> entry` by metis_tac[] >>
      `MEM i (fn_insts fn)` by metis_tac[] >>
      `MEM i (added_insts st st')` by metis_tac[] >>
      metis_tac[]) >>
  `run_position st st' lbl k` by metis_tac[] >>
  `region lbl` by metis_tac[] >>
  simp[] >> strip_tac >>
  `k <> w` by metis_tac[optionTheory.SOME_11] >>
  `w < SUC k` by metis_tac[] >> decide_tac
QED

Theorem restore_copy_run_positions:
  ^restore_copy_cut fn closing r v st st' /\ cs_extends st st' /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\ MEM closing fn.fn_blocks /\
  r < LENGTH closing.bb_instructions /\
  (!fn0. fn0.fn_blocks = run_blocks st st' ==> ?live.
    (st.cs_current_bb,LENGTH st.cs_current_insts) NOTIN live /\
    (!lbl k. (lbl,k) IN live ==> run_position st st' lbl k) /\
    (!p q. inl_restore_unwritten_edge fn0 v p q /\ q IN live ==> p IN live) /\
    (!lbl k bb i. lookup_block lbl fn0.fn_blocks = SOME bb /\
      get_instruction bb k = SOME i /\ run_position st st' lbl k /\
      MEM (Var v) i.inst_operands ==> (lbl,k) IN live)) ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  simp_tac bool_ss [] >> strip_tac >>
  qpat_x_assum `!fn0. _ ==> ?live. _`
    (qspec_then `fn with fn_blocks := run_blocks st st'` mp_tac) >> simp[] >> strip_tac >>
  `!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i ==>
    MEM i (fn_insts fn) /\ (MEM i (added_insts st st') <=> run_position st st' lbl k) /\
    (run_position st st' lbl k ==> ?b. lookup_block lbl (run_blocks st st') = SOME b /\
      get_instruction b k = SOME i)` by
    (rpt strip_tac >> drule_all_then strip_assume_tac restore_run_position_read >>
     simp[] >> fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_fn_insts, EL_MEM]) >>
  `!lbl k. (lbl,SUC k) IN live ==> run_position st st' lbl k` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!lbl k. (lbl,k) IN live ==> _` (qspecl_then [`lbl`, `SUC k`]
       (drule_then (strip_assume_tac o REWRITE_RULE [run_position_def]))) >>
     simp_tac bool_ss [run_position_def] >> conj_tac
     >- (goal_assum (drule_at Any) >> decide_tac) >>
     strip_tac >> `LENGTH st.cs_current_insts <> SUC k` by metis_tac[] >> res_tac >> decide_tac) >>
  irule restore_redefined_from_live_positions >> simp[] >> qexists_tac `live` >> simp[] >>
  conj_tac
  >- (strip_tac >> `lookup_block closing.bb_label fn.fn_blocks = SOME closing` by
        fs[wf_function_def, fn_labels_def, venomExecProofsTheory.MEM_lookup_block] >>
      `get_instruction closing r = SOME (EL r closing.bb_instructions)` by simp[get_instruction_def] >>
      metis_tac[]) >>
  drule_then strip_assume_tac restore_run_blocks_layout >>
  `!lbl. (lbl,0) IN live ==> MEM lbl (added_labels st st')` by
    (rpt strip_tac >>
     `run_position st st' lbl 0` by
       (qpat_assum `!lbl k. (lbl,k) IN live ==> run_position _ _ lbl k`
          (qspecl_then [`lbl`, `0`] irule) >> simp[]) >>
     pop_assum (strip_assume_tac o REWRITE_RULE [run_position_def]) >>
     `lbl <> st.cs_current_bb` by
       (strip_tac >> `LENGTH st.cs_current_insts = 0` by fs[] >> fs[]) >>
     qpat_assum `lookup_block lbl (run_blocks st st') = SOME bb`
       (fn th => assume_tac (MATCH_MP venomExecProofsTheory.lookup_block_MEM th) >>
                 assume_tac (MATCH_MP venomExecProofsTheory.lookup_block_label th)) >>
     simp[MEM_MAP] >> qexists_tac `bb` >> simp[] >>
     qpat_assum `run_blocks st st' = first::tail` (fn layout =>
       qpat_assum `MEM bb (run_blocks st st')`
         (mp_tac o REWRITE_RULE [layout, MEM])) >> metis_tac[]) >>
  conj_tac
  >- (rpt gen_tac >> PairCases_on `p` >> PairCases_on `q` >>
      rw[inl_restore_unwritten_edge_def] >>
      Cases_on `is_terminator inst.inst_opcode` >> gvs[] >>
      qpat_assum `!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\
        get_instruction bb k = SOME i ==> _`
        (qspecl_then [`p0`, `p1`, `bb`, `inst`] mp_tac) >>
      impl_tac >- simp[] >> strip_tac >>
      `run_position st st' p0 p1` by metis_tac[] >>
      `?b. lookup_block p0 (run_blocks st st') = SOME b /\
        get_instruction b p1 = SOME inst` by metis_tac[] >>
      `lookup_block p0 (first::tail) = SOME b` by metis_tac[] >>
      qpat_assum `!p q. inl_restore_unwritten_edge (fn with fn_blocks := first::tail) v p q /\
        q IN live ==> p IN live` (qspec_then `(p0,p1)` mp_tac) >>
      simp[inl_restore_unwritten_edge_def] >> metis_tac[]) >>
  rpt strip_tac >>
  qpat_assum `!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\
    get_instruction bb k = SOME i ==> _`
    (qspecl_then [`lbl`, `k`, `bb`, `i`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `MEM i (added_insts st st')` by
    (qpat_assum `!i. MEM i (fn_insts fn) /\ _ ==> _` (qspec_then `i` irule) >>
     simp[]) >>
  `run_position st st' lbl k` by fs[] >>
  `?b. lookup_block lbl (run_blocks st st') = SOME b /\
    get_instruction b k = SOME i` by fs[] >>
  qpat_assum `!lbl k bb i. lookup_block lbl (run_blocks st st') = SOME bb /\ _ ==> _`
    (qspecl_then [`lbl`, `k`, `b`, `i`] mp_tac) >> simp[]
QED

Theorem restore_typed_store_invalid_counter:
  ~is_word_type elem /\ ~(is_bytestring_type elem /\ is_bytestring_type src_ty) /\
  ~acyclic_struct_metadata cenv.ce_struct_fields /\
  compile_store_memory_typed cenv dst elem src src_ty st = ((),st') ==>
  st'.cs_next_var = st.cs_next_var
Proof
  strip_tac >> drule_all typedCopyAgreementTheory.compile_store_memory_typed_invalid >>
  simp[emit_void_def] >> strip_tac >>
  gvs[comp_bind_def, fresh_id_def, emit_def]
QED

Theorem restore_copy_straight_positions:
  ^restore_copy_cut fn closing r v st st' /\ cs_extends st st' /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\ MEM closing fn.fn_blocks /\
  r < LENGTH closing.bb_instructions /\ same_blocks st st' /\
  st'.cs_current_insts = st.cs_current_insts ++ code /\
  (!k. k < LENGTH code /\ MEM (Var v) (EL k code).inst_operands ==>
    ?j. j < k /\ MEM v (EL j code).inst_outputs) ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `st`, `st'` |-> `st'`]
    restore_copy_run_positions)) >> asm_simp_tac bool_ss [] >>
  disch_then irule >> conj_tac >- (rpt strip_tac >> metis_tac[]) >>
  rpt strip_tac >>
  `run_blocks st st' = [<|bb_label := st.cs_current_bb;
    bb_instructions := st.cs_current_insts ++ code|>]` by
    fs[run_blocks_def, same_blocks_def, emitted_blocks_def] >>
  qexists_tac `{(lbl,k) | lbl = st.cs_current_bb /\
    LENGTH st.cs_current_insts <= k /\
    k < LENGTH st.cs_current_insts + LENGTH code /\
    ?j. j < k - LENGTH st.cs_current_insts /\
      MEM v (EL j code).inst_outputs}` >>
  simp[run_position_def, lookup_block_def, FIND_thm, pairTheory.FORALL_PROD, PULL_EXISTS] >>
  conj_tac
  >- (simp[inl_restore_unwritten_edge_def, PULL_EXISTS, lookup_block_def, FIND_thm,
           get_instruction_def, AllCaseEqs(), EL_APPEND_EQN] >>
      rpt gen_tac >> strip_tac >> gvs[AllCaseEqs()] >>
      rename1 `j < SUC k - LENGTH st.cs_current_insts` >>
      `LENGTH st.cs_current_insts <= k` by decide_tac >> gvs[] >>
      qexists_tac `j` >>
      `j <> k - LENGTH st.cs_current_insts` by (strip_tac >> fs[]) >>
      simp[] >> decide_tac) >>
  simp[get_instruction_def, AllCaseEqs(), EL_APPEND_EQN] >>
  rpt strip_tac >> gvs[] >> first_x_assum irule >> simp[]
QED

Theorem restore_typed_store_word_positions:
  is_word_type elem /\
  compile_store_memory_typed cenv dst elem src src_ty st = ((),st') /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\ ^restore_copy_cut fn closing r v st st' ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  drule_all_then strip_assume_tac typedWordStorePropsTheory.compile_typed_word_abi_code >>
  drule_then strip_assume_tac abiEncoderLeafRawTheory.compile_abi_encode_static_code >>
  `cs_extends st st'` by
    metis_tac[ci_mono_def, cj 1 ci_mono_typed_memory_family, pairTheory.SND] >>
  mp_tac (BETA_RULE (Q.INST [`code` |-> `emitted_insts st st'`]
    restore_copy_straight_positions)) >> asm_simp_tac bool_ss [] >>
  disch_then irule >> conj_tac >- (rpt strip_tac >> metis_tac[]) >>
  simp[mk_inst_def] >> rpt strip_tac >>
  `k = 0 \/ k = 1` by decide_tac >> gvs[]
QED

Theorem restore_typed_store_bytes_positions:
  is_bytestring_type elem /\ is_bytestring_type src_ty /\
  compile_store_memory_typed cenv dst elem src src_ty st = ((),st') /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\ ^restore_copy_cut fn closing r v st st' ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  drule_all_then strip_assume_tac typedBytesStorePropsTheory.compile_store_memory_typed_bytes_code >>
  `cs_extends st st'` by
    metis_tac[ci_mono_def, cj 1 ci_mono_typed_memory_family, pairTheory.SND] >>
  mp_tac (BETA_RULE (Q.INST [`code` |-> `emitted_insts st st'`]
    restore_copy_straight_positions)) >> asm_simp_tac bool_ss [] >>
  disch_then irule >> conj_tac >- (rpt strip_tac >> metis_tac[]) >>
  simp[bytes_copy_insts_def, mk_inst_def, compiler_var_names_five] >> rpt strip_tac >>
  `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5` by decide_tac >>
  gvs[] >> CONV_TAC (REDEPTH_CONV (numLib.BOUNDED_EXISTS_CONV ALL_CONV)) >> simp[]
QED

Theorem restore_copy_memory_positions:
  compile_copy_memory dst src copy_size st = ((),st') /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\ ^restore_copy_cut fn closing r v st st' ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  drule_then strip_assume_tac compile_copy_memory_code >>
  `cs_extends st st'` by fs[same_blocks_def, cs_extends_same_block, IS_PREFIX_APPEND] >>
  mp_tac (BETA_RULE (Q.INST [`code` |-> `emitted_insts st st'`]
    restore_copy_straight_positions)) >> asm_simp_tac bool_ss [] >>
  disch_then irule >> conj_tac >- (rpt strip_tac >> metis_tac[]) >>
  Cases_on `copy_size = 0` >> gvs[mk_inst_def] >> rpt strip_tac >> metis_tac[]
QED

Theorem restore_typed_dynarray_fast_positions:
  compile_copy_dynarray_typed cenv dst elem cap src elem st = ((),st') /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\ ^restore_copy_cut fn closing r v st st' ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  drule_then strip_assume_tac compile_copy_dynarray_code >>
  `cs_extends st st'` by fs[same_blocks_def, cs_extends_same_block, IS_PREFIX_APPEND] >>
  mp_tac (BETA_RULE (Q.INST [`code` |-> `emitted_insts st st'`]
    restore_copy_straight_positions)) >> asm_simp_tac bool_ss [] >>
  disch_then irule >> conj_tac >- (rpt strip_tac >> metis_tac[]) >>
  simp[dyn_copy_insts_def, dyn_copy_prefix_insts_def, compiler_var_names_six,
       mk_inst_def] >> rpt strip_tac >>
  `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/
   k = 7 \/ k = 8` by decide_tac >>
  gvs[] >> CONV_TAC (REDEPTH_CONV (numLib.BOUNDED_EXISTS_CONV ALL_CONV)) >> simp[]
QED

Theorem restore_typed_sarray_fast_positions:
  type_memory_bytes cenv elem = type_memory_bytes cenv src_ty /\
  ~is_abi_dynamic cenv.ce_struct_fields elem /\
  compile_copy_sarray_typed cenv dst elem src src_ty n st = ((),st') /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\ ^restore_copy_cut fn closing r v st st' ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  `compile_copy_memory dst src (n * type_memory_bytes cenv elem) st = ((),st')` by
    (mp_tac (Q.INST [`cenv` |-> `cenv`, `dst` |-> `dst`,
      `dst_elem_ty` |-> `elem`, `src` |-> `src`,
      `src_elem_ty` |-> `src_ty`, `count` |-> `n`]
      (List.nth (CONJUNCTS compile_store_memory_typed_def, 4))) >>
     simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`dst` |-> `dst`, `src` |-> `src`,
    `copy_size` |-> `n * type_memory_bytes cenv elem`,
    `st` |-> `st`, `st'` |-> `st'`]
    restore_copy_memory_positions) >>
  simp[] >> metis_tac[]
QED

Theorem restore_typed_store_guarded_positions:
  ~is_word_type elem /\ ~(is_bytestring_type elem /\ is_bytestring_type src_ty) /\
  ~acyclic_struct_metadata cenv.ce_struct_fields /\
  compile_store_memory_typed cenv dst elem src src_ty st = ((),st') /\
  ^restore_copy_cut fn closing r v st st' ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  drule_all_then assume_tac restore_typed_store_invalid_counter >>
  fs[not_fresh_at_def] >> metis_tac[]
QED

val restore_live_positions = ``
  \fn closing r v. ?live.
    (closing.bb_label,SUC r) NOTIN live /\
    (!p q. inl_restore_unwritten_edge fn v p q /\ q IN live ==> p IN live) /\
    (!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\
      get_instruction bb k = SOME i /\ MEM (Var v) i.inst_operands ==>
      (lbl,k) IN live)
``;

Theorem restore_live_positions_from_redefinition:
  inl_restore_redefined_before_use fn closing r {v} ==>
  ^restore_live_positions fn closing r v
Proof
  strip_tac >> BETA_TAC >>
  qexists_tac `{p | ~RTC (inl_restore_unwritten_edge fn v) (closing.bb_label,SUC r) p}` >>
  simp[RTC_REFL] >> conj_tac
  >- metis_tac[RTC_RULES_RIGHT1] >>
  fs[inl_restore_redefined_before_use_def] >> metis_tac[]
QED

Triviality restore_derived_uses_inside_window:
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  inl_restore_confined fn opening a mids closing r /\
  v IN pointer_derived_vars fn {root} DELETE root /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i /\
  MEM (Var v) i.inst_operands ==>
  inl_restore_inside opening a mids closing r bb k
Proof
  strip_tac >>
  `v IN pointer_derived_vars fn {root} /\ v <> root` by fs[IN_DELETE] >>
  drule_all restore_confined_operand_positions >> strip_tac >> simp[] >>
  gvs[get_instruction_def] >>
  fs[extend_restore_ok_def, LET_THM] >> gvs[]
QED

Triviality restore_live_in_local_block:
  lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
  get_instruction bb writer_idx = SOME writer /\ MEM v writer.inst_outputs /\
  (!lbl k b i. lookup_block lbl fn.fn_blocks = SOME b /\
    get_instruction b k = SOME i /\ MEM (Var v) i.inst_operands ==>
    lbl = bb.bb_label /\ writer_idx < k /\
    (lbl = closing.bb_label ==> k <= r)) ==>
  ^restore_live_positions fn closing r v
Proof
  strip_tac >> irule restore_live_positions_from_redefinition >>
  irule restore_redefined_in_single_entry_regions >> simp[] >>
  qexistsl_tac [`{bb.bb_label}`, `bb.bb_label`, `writer_idx`, `bb`, `writer`] >>
  simp[] >> metis_tac[]
QED

Triviality restore_word_copy_local_names:
  compile_word_copy_loop_base src dst cnt LocMemory LocCode ctor imm st = (out,st') /\
  MEM writer (added_insts st st') /\ is_pointer_preserving_op writer.inst_opcode /\
  MEM v writer.inst_outputs /\ v <> STRING #"%" (toString st.cs_next_var) /\
  Var v <> cnt ==>
  ?body_bb head entry. st'.cs_blocks = body_bb::head::entry::st.cs_blocks /\
    body_bb.bb_label <> st'.cs_current_bb /\
    !i. MEM i (added_insts st st') /\ MEM (Var v) i.inst_operands ==>
      MEM i body_bb.bb_instructions
Proof
  `fresh_label_output "wcopy_body" (st.cs_next_label + 1) <>
   fresh_label_output "wcopy_exit" (st.cs_next_label + 2)` by
    (strip_tac >> drule fresh_label_output_inj >> simp[]) >>
  Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_word_copy_loop_base_def, word_scale_def, compile_ptr_load_def,
       compile_ptr_store_def, compile_imm_store_word_def, emit_op_def,
       emit_inst_def, emit_void_def, fresh_label_def, fresh_var_def, fresh_id_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, emit_def, new_block_def] >>
  strip_tac >> qpat_x_assum `_ = st'` (SUBST_ALL_TAC o SYM) >>
  full_simp_tac bool_ss [added_insts_def, state_insts_def, all_blocks_def,
    compile_state_accessors, compile_state_accfupds, basic_block_accessors,
    basic_block_accfupds, combinTheory.K_THM, REVERSE_DEF, MAP_APPEND, FLAT_APPEND,
    MAP, FLAT, APPEND, APPEND_NIL, GSYM APPEND_ASSOC, DROP_LENGTH_APPEND,
    LENGTH_APPEND, DROP_APPEND2, DECIDE ``m <= m + n /\ m + n - m = n``] >>
  simp[NoAsms] >>
  qpat_x_assum `MEM writer _` (strip_assume_tac o REWRITE_RULE [MEM]) >>
  gvs[mk_inst_def, is_pointer_preserving_op_def, restore_counter_name_inj] >>
  rpt strip_tac >> gvs[restore_counter_name_inj]
QED

Theorem restore_word_copy_body_live:
  compile_word_copy_loop_base src dst cnt LocMemory LocCode ctor imm st = (out,st') /\
  wf_function fn /\ fn_has_code st st' fn /\ closing.bb_label = st'.cs_current_bb /\
  MEM writer (added_insts st st') /\ is_pointer_preserving_op writer.inst_opcode /\
  MEM v writer.inst_outputs /\ v <> STRING #"%" (toString st.cs_next_var) /\
  Var v <> src /\ Var v <> dst /\ Var v <> cnt /\ imm <> SOME (Var v) /\
  (!i. MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands ==>
    MEM i (added_insts st st')) ==>
  ^restore_live_positions fn closing r v
Proof
  strip_tac >> drule_all_then strip_assume_tac restore_word_copy_local_names >>
  `MEM body_bb (emitted_blocks st st')` by
    simp[emitted_blocks_def] >>
  `lookup_block body_bb.bb_label fn.fn_blocks = SOME body_bb` by
    (fs[fn_has_code_def] >> metis_tac[]) >>
  irule restore_live_positions_from_redefinition >>
  irule restore_redefined_for_word_copy_body >>
  qexistsl_tac [`head::entry::st.cs_blocks`,`cnt`,`ctor`,`dst`,`imm`,
                `body_bb`,`out`,`src`,`st`,`st'`] >>
  simp[] >> rpt strip_tac >>
  `MEM i (fn_insts fn)` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_fn_insts, EL_MEM]) >>
  `MEM i body_bb.bb_instructions` by metis_tac[] >>
  fs[wf_function_def, get_instruction_def, AllCaseEqs()] >>
  imp_res_tac venomExecProofsTheory.lookup_block_MEM >>
  imp_res_tac venomExecProofsTheory.lookup_block_label >>
  metis_tac[fn_inst_ids_distinct_position_unique, MEM_EL]
QED

Theorem restore_copy_input_writer_live:
  emit_op ADD ops before_write = (Var v,st) /\
  wf_function fn /\ fn_has_code st st' fn /\ peak_copy_step st st' /\
  closing.bb_label <> st.cs_current_bb /\
  ~MEM closing.bb_label (added_labels st st') /\
  (!i. MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands ==>
    MEM i (added_insts st st')) /\
  (!i lbl. MEM i (fn_insts fn) /\ MEM lbl (added_labels st st') /\
    MEM lbl (extend_window_targets i) ==> MEM i (added_insts st st')) ==>
  ^restore_live_positions fn closing r v
Proof
  strip_tac >>
  `?writer. st.cs_current_insts = before_write.cs_current_insts ++ [writer] /\
    MEM v writer.inst_outputs` by
    (qpat_x_assum `emit_op ADD _ _ = _` mp_tac >>
     simp[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
          fresh_var_def, fresh_id_def, emit_def] >> strip_tac >> gvs[mk_inst_def]) >>
  `cs_extends st st' /\ compile_state_ok st'` by
    fs[peak_copy_step_def, peak_emit_step_def] >>
  drule externalEntryShapeTheory.compile_state_ok_all_blocks_distinct >> strip_tac >>
  `?entry. lookup_block st.cs_current_bb fn.fn_blocks = SOME entry /\
    IS_PREFIX entry.bb_instructions st.cs_current_insts` by
    (drule_all_then strip_assume_tac fn_has_code_start >> metis_tac[]) >>
  `get_instruction entry (LENGTH before_write.cs_current_insts) = SOME writer` by
    (fs[IS_PREFIX_APPEND, get_instruction_def, EL_APPEND_EQN] >> simp[]) >>
  `!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\
    get_instruction bb k = SOME i /\ MEM i (added_insts st st') ==>
    (lbl = st.cs_current_bb /\ LENGTH before_write.cs_current_insts < k) \/
    (lbl <> st.cs_current_bb /\ MEM lbl (added_labels st st'))` by
    (rpt strip_tac >> drule_all_then strip_assume_tac restore_run_position_read >>
     fs[run_position_def] >>
     Cases_on `lbl = st.cs_current_bb`
     >- (qpat_x_assum `lbl = st.cs_current_bb ==> _` mp_tac >> simp[]) >>
     drule_then strip_assume_tac restore_run_blocks_layout >>
     imp_res_tac venomExecProofsTheory.lookup_block_MEM >>
     imp_res_tac venomExecProofsTheory.lookup_block_label >>
     simp[MEM_MAP] >> qexists_tac `bb'` >> gvs[]) >>
  irule restore_live_positions_from_redefinition >>
  irule restore_redefined_in_single_entry_regions >>
  simp[] >>
  qexistsl_tac [`st.cs_current_bb INSERT set (added_labels st st')`,
                `st.cs_current_bb`, `LENGTH before_write.cs_current_insts`,
                `entry`, `writer`] >>
  simp[] >> rpt strip_tac >>
  `MEM i (fn_insts fn)` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_fn_insts, EL_MEM]) >>
  `MEM i (added_insts st st')` by
    (FIRST
       [qpat_assum `!i. MEM i (fn_insts fn) /\ MEM (Var v) _ ==> _`
          (drule_all_then ACCEPT_TAC),
        qpat_assum `!i lbl. MEM i (fn_insts fn) /\ MEM lbl (added_labels st st') /\ _ ==> _`
          (drule_all_then ACCEPT_TAC)]) >>
  qpat_assum `!lbl k bb i. lookup_block lbl _ = SOME bb /\ _ /\ _ ==> _`
    (drule_all_then strip_assume_tac) >> simp[] >> metis_tac[]
QED

Theorem restore_ptr_store_skips_allocated_name:
  compile_ptr_store ctor imm loc dst value st = ((),st') /\ not_fresh_at st v /\
  Var v <> dst /\ Var v <> value /\ imm <> SOME (Var v) ==>
  !i. MEM i (added_insts st st') ==> ~MEM (Var v) i.inst_operands
Proof
  Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_ptr_store_def, compile_imm_store_word_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def,
       emit_op_def, emit_void_def, emit_def, fresh_var_def, fresh_id_def] >>
  strip_tac >> qpat_x_assum `_ = st'` (SUBST_ALL_TAC o SYM) >>
  simp_tac bool_ss [added_insts_def, state_insts_def, all_blocks_def,
    compile_state_accessors, compile_state_accfupds, basic_block_accessors,
    basic_block_accfupds, combinTheory.K_THM, MAP_APPEND, FLAT_APPEND, MAP, FLAT,
    APPEND, APPEND_NIL, GSYM APPEND_ASSOC, DROP_LENGTH_APPEND,
    LENGTH_APPEND, DROP_APPEND2, DECIDE ``m <= m + n /\ m + n - m = n``] >>
  fs[not_fresh_at_def, restore_counter_name_inj, mk_inst_def] >> rpt strip_tac >>
  gvs[restore_counter_name_inj]
QED

Theorem restore_window_fresh_suffix_uses:
  cs_extends st mid /\ cs_extends mid st' /\ shape_base_state mid /\
  st.cs_next_var <= mid.cs_next_var /\
  ~not_fresh_at mid v /\ not_fresh_at st' v /\
  (!i. MEM i (fn_insts fn) /\ ~MEM i (added_insts st st') ==>
    shape_inst_names (\w. not_fresh_at st w \/ ~not_fresh_at st' w) i) ==>
  !i. MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands ==>
    MEM i (added_insts mid st')
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `MEM i (added_insts st st')` by
    (spose_not_then assume_tac >>
     `~not_fresh_at st v` by metis_tac[loweringShapeDefsTheory.not_fresh_at_mono] >>
     qpat_x_assum `!i. MEM i (fn_insts fn) /\ ~MEM i _ ==> _`
       (drule_all_then mp_tac) >> simp[shape_inst_names_def] >> metis_tac[]) >>
  `~MEM i (state_insts mid)` by
    (strip_tac >> fs[shape_base_state_def] >> metis_tac[]) >>
  drule_all_then assume_tac compilerInstructionSuffixTheory.added_insts_append >>
  fs[MEM_APPEND, added_insts_def] >> metis_tac[MEM_DROP, MEM_EL]
QED

Theorem restore_word_copy_body_live_through_close:
  compile_word_copy_loop_base src dst cnt LocMemory LocCode ctor imm st = (out,st') /\
  compile_ptr_store ctor imm LocCode len_dst len_value st' = ((),stored) /\
  emit_void SETFMP [root] stored = ((),finished) /\
  compile_state_ok st /\ wf_function fn /\ fn_has_code st st' fn /\
  closing.bb_label = st'.cs_current_bb /\
  MEM writer (added_insts st st') /\ is_pointer_preserving_op writer.inst_opcode /\
  MEM v writer.inst_outputs /\ v <> STRING #"%" (toString st.cs_next_var) /\
  EVERY (plain_operand (not_fresh_at st) st) [src;dst;cnt;len_dst;len_value;root] /\
  (!b. imm = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  cs_extends start st /\ start.cs_next_var <= st.cs_next_var /\ shape_base_state st /\
  (!i. MEM i (fn_insts fn) /\ ~MEM i (added_insts start finished) ==>
    shape_inst_names (\w. not_fresh_at start w \/ ~not_fresh_at finished w) i) ==>
  ^restore_live_positions fn closing r v
Proof
  strip_tac >>
  `peak_copy_step st st'` by metis_tac[peak_extend_word_copy_step] >>
  `~not_fresh_at st v /\ not_fresh_at st' v` by metis_tac[peak_copy_output_interval] >>
  `Var v <> src /\ Var v <> dst /\ Var v <> cnt /\ imm <> SOME (Var v) /\
    Var v <> len_dst /\ Var v <> len_value /\ Var v <> root` by
      (fs[plain_operand_def] >> metis_tac[]) >>
  `ci_mono st' stored /\ ci_mono stored finished` by
    metis_tac[ci_mono_compile_ptr_store, ci_mono_emit_void, pairTheory.SND] >>
  `cs_extends st st' /\ cs_extends st' stored /\ cs_extends stored finished` by
    fs[peak_copy_step_def, peak_emit_step_def, ci_mono_def] >>
  `cs_extends st finished /\ not_fresh_at finished v` by
    (fs[ci_mono_def] >>
     metis_tac[cs_extends_trans, LESS_EQ_TRANS, loweringShapeDefsTheory.not_fresh_at_mono]) >>
  `!i. MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands ==>
    MEM i (added_insts st finished)` by metis_tac[restore_window_fresh_suffix_uses] >>
  irule restore_word_copy_body_live >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`cnt`,`ctor`,`dst`,`imm`,`out`,`src`,`st`,`st'`,`writer`] >> simp[] >>
  `!i. MEM i (added_insts st' stored) ==> ~MEM (Var v) i.inst_operands` by
    metis_tac[restore_ptr_store_skips_allocated_name] >>
  qpat_assum `emit_void SETFMP [_] stored = _`
    (strip_assume_tac o MATCH_MP compilerInstructionSuffixTheory.added_insts_emit_void) >>
  `added_insts st finished = added_insts st st' ++ added_insts st' stored ++
      added_insts stored finished` by
    metis_tac[compilerInstructionSuffixTheory.added_insts_append, cs_extends_trans] >>
  rpt strip_tac >> spose_not_then assume_tac >>
  `~MEM i (added_insts st' stored)` by metis_tac[] >>
  `MEM i (added_insts st finished)` by metis_tac[] >>
  fs[MEM_APPEND] >> gvs[mk_inst_def]
QED

val restore_copy_read_action = ``
  \VP args (m:'a compiler) (out:'a -> operand list). !st x st'.
    m st = (x,st') /\ shape_fresh_names VP st /\
    (!v. MEM (Var v) args ==> VP v /\ not_fresh_at st v) ==>
    ci_mono st st' /\ (!v. MEM (Var v) (out x) ==> VP v /\ not_fresh_at st' v) /\
    !i v. MEM i (added_insts st st') /\ MEM (Var v) i.inst_operands ==>
      VP v /\ not_fresh_at st' v
``;
val restore_copy_read_action_b = inst [alpha |-> beta] restore_copy_read_action;
val restore_copy_read_operand = inst [alpha |-> ``:operand``] restore_copy_read_action;
val restore_copy_read_unit = inst [alpha |-> ``:unit``] restore_copy_read_action;
val restore_copy_read_string = inst [alpha |-> ``:string``] restore_copy_read_action;

Triviality restore_copy_read_bind:
  ^restore_copy_read_action VP args m out /\
  (!a. ^restore_copy_read_action_b VP (args ++ out a) (k a) res) ==>
  ^restore_copy_read_action_b VP args (comp_bind m k) res
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> Cases_on `m st` >>
  simp_tac bool_ss [comp_bind_def,pairTheory.UNCURRY] >> strip_tac >> rename1 `m st = (a,mid)` >>
  `ci_mono st mid /\ (!v. MEM (Var v) (out a) ==> VP v /\ not_fresh_at mid v) /\
    (!i v. MEM i (added_insts st mid) /\ MEM (Var v) i.inst_operands ==> VP v /\ not_fresh_at mid v)`
    by metis_tac[] >>
  `st.cs_next_var <= mid.cs_next_var` by fs[ci_mono_def] >>
  `shape_fresh_names VP mid` by
    (PURE_REWRITE_TAC [shape_fresh_names_def] >> rpt strip_tac >>
     qpat_assum `shape_fresh_names VP st` (irule o REWRITE_RULE [shape_fresh_names_def]) >>
     metis_tac[not_fresh_at_mono]) >>
  `k a mid = (x,st')` by
    (qpat_assum `(m:'a compiler) st = (a,mid)` (fn th =>
      qpat_x_assum `(let (a,cs') = (m:'a compiler) st in (k:'a -> 'b compiler) a cs') = (x,st')` mp_tac >>
      simp_tac bool_ss [th,pairTheory.UNCURRY,pairTheory.FST,pairTheory.SND,LET_THM])) >>
  `!v. MEM (Var v) (args ++ out a) ==> VP v /\ not_fresh_at mid v`
    by (simp_tac bool_ss [MEM_APPEND] >> rpt strip_tac >> metis_tac[not_fresh_at_mono]) >>
  `ci_mono mid st' /\ (!v. MEM (Var v) (res x) ==> VP v /\ not_fresh_at st' v) /\
    (!i v. MEM i (added_insts mid st') /\ MEM (Var v) i.inst_operands ==> VP v /\ not_fresh_at st' v)`
    by metis_tac[] >>
  `added_insts st st' = added_insts st mid ++ added_insts mid st'`
    by metis_tac[ci_mono_def,compilerInstructionSuffixTheory.added_insts_append] >>
  asm_simp_tac bool_ss [MEM_APPEND] >> rpt strip_tac >> metis_tac[ci_mono_trans,ci_mono_def,not_fresh_at_mono]
QED

Triviality restore_copy_read_weaken:
  ^restore_copy_read_action VP args m out /\
  (!v. MEM (Var v) args ==> MEM (Var v) args') /\
  (!x v. MEM (Var v) (out' x) ==> MEM (Var v) (out x)) ==>
  ^restore_copy_read_action VP args' m out'
Proof
  BETA_TAC >> metis_tac[]
QED

Triviality restore_copy_read_emit_op:
  (!v. MEM (Var v) ops ==> MEM (Var v) args) ==>
  ^restore_copy_read_operand VP args (emit_op opc ops) (\x. [x])
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_op >>
  `VP q` by fs[shape_fresh_names_def] >>
  `not_fresh_at st' q` by (drule_then strip_assume_tac loweringShapeRulesTheory.emit_op_facts >> gvs[]) >>
  simp[mk_inst_def] >> metis_tac[ci_mono_def,not_fresh_at_mono]
QED

Triviality restore_copy_read_emit_void:
  (!v. MEM (Var v) ops ==> MEM (Var v) args) ==>
  ^restore_copy_read_unit VP args (emit_void opc ops) (K [])
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_void >>
  simp[mk_inst_def] >> metis_tac[ci_mono_def,not_fresh_at_mono]
QED

Triviality restore_copy_read_emit_inst:
  (!v. MEM (Var v) ops ==> MEM (Var v) args) ==>
  ^restore_copy_read_unit VP args (emit_inst opc ops outs) (K [])
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_inst >>
  simp[mk_inst_def] >> metis_tac[ci_mono_def,not_fresh_at_mono]
QED

Triviality restore_copy_read_fresh_var:
  ^restore_copy_read_string VP args fresh_var (\x. [Var x])
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  `ci_mono st st'` by metis_tac[ci_mono_fresh_var,pairTheory.SND] >>
  gvs[fresh_var_def,added_insts_def,state_insts_def,all_blocks_def,
      shape_fresh_names_def,not_fresh_at_def,restore_counter_name_inj,LENGTH_APPEND,DROP_LENGTH_TOO_LONG] >>
  metis_tac[DECIDE ``~(n + 1 <= n)``]
QED

Triviality restore_copy_read_fresh_label:
  ^restore_copy_read_string VP args (fresh_label tag) (K [])
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  `ci_mono st st'` by metis_tac[ci_mono_fresh_label,pairTheory.SND] >>
  gvs[fresh_label_def,added_insts_def,state_insts_def,all_blocks_def,LENGTH_APPEND,DROP_LENGTH_TOO_LONG]
QED

Triviality restore_copy_read_new_block:
  ^restore_copy_read_string VP args (new_block lbl) (K [])
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  `ci_mono st st'` by metis_tac[ci_mono_new_block,pairTheory.SND] >>
  gvs[new_block_def,added_insts_def,state_insts_def,all_blocks_def,MAP_APPEND,FLAT_APPEND,
      LENGTH_APPEND,DROP_LENGTH_TOO_LONG]
QED

Triviality restore_copy_read_return:
  (!v. MEM (Var v) (out a) ==> MEM (Var v) args) ==>
  ^restore_copy_read_action VP args (comp_return a) out
Proof
  BETA_TAC >> rpt strip_tac >> gvs[comp_return_def,ci_mono_refl,added_insts_def] >> metis_tac[]
QED

val restore_read_normalize = CONV_RULE (REDEPTH_CONV BETA_CONV);
val restore_read_primitives = map restore_read_normalize
  [restore_copy_read_emit_op,restore_copy_read_emit_void,restore_copy_read_emit_inst,
   restore_copy_read_fresh_var,restore_copy_read_fresh_label,restore_copy_read_new_block,
   Q.INST [`out` |-> `\x. [x]`] (INST_TYPE [alpha |-> ``:operand``] restore_copy_read_return),
   Q.INST [`out` |-> `K []`] restore_copy_read_return];

fun RESTORE_READ_APPLY th (g as (_,w)) =
  if is_imp (concl th) then
    let val matched = PART_MATCH (snd o dest_imp) th w
    in (mp_tac matched >> impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC]) g end
  else MATCH_ACCEPT_TAC th g;

fun RESTORE_READ_LEAF rules =
  FIRST (map RESTORE_READ_APPLY (rules @ restore_read_primitives) @
    [FIRST_ASSUM (RESTORE_READ_APPLY o restore_read_normalize o SPEC_ALL)]) >>
  rpt (WEAKEN_TAC (can (find_term (same_const ``shape_fresh_names``)))) >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [MEM_APPEND]) >>
  simp[MEM_APPEND] >> rpt strip_tac >> metis_tac[];

fun restore_read_compiler w =
  rator (lhs (hd (strip_conj (fst (dest_imp (snd (strip_forall w)))))));

fun RESTORE_READ_SEQUENCE rules g =
  (CONV_TAC (REDEPTH_CONV BETA_CONV) >> RESTORE_READ_NORMAL rules) g
and RESTORE_READ_NORMAL rules (g as (_,w)) =
  let val (head,args) = strip_comb (restore_read_compiler w)
  in if same_const head ``comp_bind`` then
       let val m = hd args
           val ty = fst (pairSyntax.dest_prod (snd (dom_rng (type_of m))))
           val out = if ty = ``:operand`` then `\x:operand. [x]`
                     else if aconv m ``fresh_var`` then `\x:string. [Var x]`
                     else `K []`
           val matched = HO_PART_MATCH (snd o dest_imp) (restore_read_normalize restore_copy_read_bind) w
           val instantiated = restore_read_normalize (Q.INST [`out` |-> out] matched)
       in (mp_tac instantiated >> impl_tac >|
           [conj_tac >| [RESTORE_READ_SEQUENCE rules, gen_tac >> RESTORE_READ_SEQUENCE rules],
            disch_then ACCEPT_TAC]) g end
     else RESTORE_READ_LEAF rules g
  end;

Triviality restore_copy_read_offsets:
  (!v. op = Var v ==> MEM (Var v) args) ==>
  ^restore_copy_read_operand VP args (compile_lit_byte_offset op off) (\x. [x]) /\
  ^restore_copy_read_operand VP args (compile_with_byte_offset op off) (\x. [x])
Proof
  BETA_TAC >> strip_tac >> Cases_on `off = 0` >> Cases_on `op` >>
  asm_simp_tac bool_ss [compile_lit_byte_offset_def,compile_with_byte_offset_def,COND_CLAUSES,
    venomStateTheory.operand_case_def] >>
  rpt conj_tac >> RESTORE_READ_LEAF []
QED

Triviality restore_copy_read_bytes_count:
  (!v. src = Var v ==> MEM (Var v) args) ==>
  ^restore_copy_read_operand VP args (compile_bytestring_word_count src) (\x. [x])
Proof
  BETA_TAC >> strip_tac >> PURE_REWRITE_TAC [compile_bytestring_word_count_def] >>
  RESTORE_READ_SEQUENCE []
QED

Triviality restore_copy_read_slot_word_loop:
  (!v. MEM (Var v) [src;dst;cnt] ==> MEM (Var v) args) ==>
  ^restore_copy_read_string VP args
    (compile_word_copy_loop_op src dst cnt LocMemory (if tr then LocTransient else LocStorage) F) (K [])
Proof
  BETA_TAC >> strip_tac >> RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [DISJ_IMP_THM,FORALL_AND_THM]) >> Cases_on `tr` >>
  simp_tac bool_ss [compile_word_copy_loop_op_def,compile_word_copy_loop_base_def,
    word_scale_def,compile_ptr_load_def,compile_ptr_store_def,LET_THM,COND_CLAUSES,
    comp_ignore_bind_def, DECIDE ``(32:num) <> 1``] >>
  RESTORE_READ_SEQUENCE []
QED

val restore_slot_read_rules = map restore_read_normalize
  [DISCH (lhand (concl restore_copy_read_offsets)) (CONJUNCT1 (UNDISCH restore_copy_read_offsets)),
   restore_copy_read_bytes_count,
   SIMP_RULE bool_ss [] (Q.INST [`tr` |-> `T`] restore_copy_read_slot_word_loop),
   SIMP_RULE bool_ss [] (Q.INST [`tr` |-> `F`] restore_copy_read_slot_word_loop)];

fun RESTORE_SLOT_IHS (g as (asl,_)) =
  let val facts = map (SIMP_RULE bool_ss [] o ASSUME) (filter (not o is_forall) asl)
  in RULE_ASSUM_TAC (fn th => if is_forall (concl th) then SIMP_RULE bool_ss (facts @
    [vyperASTTheory.type_11,vyperASTTheory.type_distinct,
     vyperASTTheory.bound_11,vyperASTTheory.bound_distinct,pairTheory.PAIR_EQ,
     optionTheory.option_case_def,pairTheory.pair_case_thm]) th else th) g end;

Theorem restore_slot_copy_read_family:
  (!cenv src slot ty tr args.
    (!v. MEM (Var v) [src;slot] ==> MEM (Var v) args) ==>
    ^restore_copy_read_unit VP args (compile_store_slots cenv src slot ty tr) (K [])) /\
  (!cenv src slot members mo so tr args.
    (!v. MEM (Var v) [src;slot] ==> MEM (Var v) args) ==>
    ^restore_copy_read_unit VP args (compile_store_slots_members cenv src slot members mo so tr) (K [])) /\
  (!cenv src slot elem cnt tr args.
    (!v. MEM (Var v) [src;slot;cnt] ==> MEM (Var v) args) ==>
    ^restore_copy_read_unit VP args (compile_copy_elements_to_slots cenv src slot elem cnt tr) (K []))
Proof
  BETA_TAC >> ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      simp_tac bool_ss [Once compile_store_slots_def,LET_THM,comp_ignore_bind_def] >>
      IF_CASES_TAC
      >- (IF_CASES_TAC >> Cases_on `tr` >> simp_tac bool_ss [COND_CLAUSES,
            compile_memory_to_storage_def,compile_memory_to_transient_def,
            compile_word_copy_loop_def,comp_ignore_bind_def] >>
          RESTORE_READ_SEQUENCE restore_slot_read_rules) >>
      IF_CASES_TAC
      >- (Cases_on `tr` >> simp_tac bool_ss [COND_CLAUSES] >> RESTORE_READ_SEQUENCE restore_slot_read_rules) >>
      IF_CASES_TAC >- RESTORE_READ_SEQUENCE restore_slot_read_rules >>
      Cases_on `ty` >> simp_tac bool_ss [vyperASTTheory.type_case_def]
      >~ [`is_abi_dynamic _ (ArrayT elem bd)`]
      >- (Cases_on `bd` >> simp_tac bool_ss [vyperASTTheory.bound_case_def,comp_ignore_bind_def] >>
          RESTORE_SLOT_IHS >> RESTORE_READ_SEQUENCE restore_slot_read_rules)
      >~ [`is_abi_dynamic _ (TupleT _)`]
      >- (RESTORE_SLOT_IHS >> RESTORE_READ_SEQUENCE restore_slot_read_rules)
      >~ [`is_abi_dynamic _ (StructT _)`]
      >- (RESTORE_SLOT_IHS >> RESTORE_READ_SEQUENCE restore_slot_read_rules) >>
      RESTORE_READ_SEQUENCE restore_slot_read_rules)
  >- (rpt gen_tac >> strip_tac >> PURE_ONCE_REWRITE_TAC [compile_store_slots_def] >>
      RESTORE_READ_SEQUENCE restore_slot_read_rules)
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      PURE_ONCE_REWRITE_TAC [compile_store_slots_def] >>
      PURE_REWRITE_TAC [comp_ignore_bind_def] >> RESTORE_READ_SEQUENCE restore_slot_read_rules) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (fn th =>
    case strip_forall (concl th) of
      ([mem,_,_,loop,_,_],body) =>
        (case strip_conj (lhand body) of
           [eq1,eq2,eq3] =>
             let val size = rhs eq1
             in assume_tac (SIMP_RULE bool_ss []
               (SPECL [size,subst [mem |-> size] (rhs eq2),rhs eq3,loop] th)) end
         | _ => NO_TAC)
    | _ => NO_TAC) >>
  simp_tac bool_ss [Once compile_store_slots_def, begin_slot_loop_def, end_slot_loop_def,
    LET_THM, comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return, pairTheory.UNCURRY,
    pairTheory.FST] >> RESTORE_READ_SEQUENCE restore_slot_read_rules
QED

Triviality restore_typed_read_memory:
  (!v. MEM (Var v) [dst;src] ==> MEM (Var v) args) ==>
  ^restore_copy_read_unit VP args (compile_copy_memory dst src n) (K [])
Proof
  BETA_TAC >> strip_tac >> Cases_on `n` >> PURE_REWRITE_TAC [compile_copy_memory_def] >>
  RESTORE_READ_SEQUENCE []
QED

val restore_typed_read_rules = map restore_read_normalize
  [DISCH (lhand (concl restore_copy_read_offsets)) (CONJUNCT2 (UNDISCH restore_copy_read_offsets)),
   restore_typed_read_memory];

Triviality restore_typed_read_scope:
  (!cenv dst dt src sty args. (!v. MEM (Var v) [dst;src] ==> MEM (Var v) args) ==>
    ^restore_copy_read_unit VP args (compile_store_memory_typed cenv dst dt src sty) (K [])) /\
  (!cenv dst src dts sts doff soff args. (!v. MEM (Var v) [dst;src] ==> MEM (Var v) args) ==>
    ^restore_copy_read_unit VP args (compile_typed_copy_fields cenv dst src dts sts doff soff) (K [])) /\
  (!cenv dst dt src sty n args. (!v. MEM (Var v) [dst;src] ==> MEM (Var v) args) ==>
    ^restore_copy_read_unit VP args (compile_copy_sarray_typed cenv dst dt src sty n) (K [])) /\
  (!cenv dst dt cap src sty args. (!v. MEM (Var v) [dst;src] ==> MEM (Var v) args) ==>
    ^restore_copy_read_unit VP args (compile_copy_dynarray_typed cenv dst dt cap src sty) (K [])) /\
  (!cenv dst src dfs sfs doff soff args. (!v. MEM (Var v) [dst;src] ==> MEM (Var v) args) ==>
    ^restore_copy_read_unit VP args (compile_struct_typed_copy cenv dst src dfs sfs doff soff) (K []))
Proof
  BETA_TAC >> ho_match_mp_tac compile_store_memory_typed_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      Cases_on `is_word_type dt`
      >- (qpat_assum `is_word_type dt` (fn th => simp_tac bool_ss [th,compile_store_memory_typed_word]) >> RESTORE_READ_SEQUENCE []) >>
      Cases_on `is_bytestring_type dt /\ is_bytestring_type sty`
      >- (qpat_assum `is_bytestring_type dt /\ is_bytestring_type sty`
          (fn th => simp_tac bool_ss [th,compile_store_memory_typed_bytes,compile_store_bytestring_def,flat_bytestring_copy_len]) >> RESTORE_READ_SEQUENCE []) >>
      Cases_on `acyclic_struct_metadata cenv.ce_struct_fields`
      >- (qpat_assum `acyclic_struct_metadata _` (fn th => simp_tac bool_ss [th,compile_store_memory_typed_valid]) >>
          qpat_assum `~is_word_type dt` (fn th => simp_tac bool_ss [th]) >>
          qpat_assum `~(is_bytestring_type dt /\ is_bytestring_type sty)` (fn th => simp_tac bool_ss [th]) >>
          Cases_on `sty` >> simp_tac bool_ss [pairTheory.pair_case_thm,vyperASTTheory.type_case_def]
          >~ [`is_bytestring_type (ArrayT se sb)`]
          >- (Cases_on `dt` >> simp_tac bool_ss [vyperASTTheory.type_case_def]
              >~ [`is_word_type (ArrayT de db)`]
              >- (Cases_on `sb` >> Cases_on `db` >> simp_tac bool_ss [vyperASTTheory.bound_case_def] >>
                  RESTORE_SLOT_IHS >> RESTORE_READ_SEQUENCE restore_typed_read_rules) >> RESTORE_READ_SEQUENCE restore_typed_read_rules)
          >~ [`is_bytestring_type (TupleT _)`]
          >- (Cases_on `dt` >> simp_tac bool_ss [vyperASTTheory.type_case_def] >> RESTORE_SLOT_IHS >> RESTORE_READ_SEQUENCE restore_typed_read_rules)
          >~ [`is_bytestring_type (StructT _)`]
          >- (Cases_on `dt` >> simp_tac bool_ss [vyperASTTheory.type_case_def,LET_THM] >> RESTORE_SLOT_IHS >> RESTORE_READ_SEQUENCE restore_typed_read_rules) >>
          RESTORE_READ_SEQUENCE restore_typed_read_rules) >>
      `compile_store_memory_typed cenv dst dt src sty = emit_void INVALID []`
        by metis_tac[compile_store_memory_typed_invalid] >>
      pop_assum (fn th => PURE_REWRITE_TAC [th]) >> RESTORE_READ_SEQUENCE [])
  >- (rpt gen_tac >> strip_tac >> PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >> RESTORE_READ_SEQUENCE [])
  >- (rpt gen_tac >> strip_tac >> PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >> RESTORE_READ_SEQUENCE [])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      simp_tac bool_ss [Once compile_store_memory_typed_def,LET_THM,comp_ignore_bind_def] >> RESTORE_SLOT_IHS >> RESTORE_READ_SEQUENCE restore_typed_read_rules)
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      simp_tac bool_ss [Once compile_store_memory_typed_def,LET_THM,comp_ignore_bind_def] >> IF_CASES_TAC >>
      RESTORE_SLOT_IHS >> RESTORE_READ_SEQUENCE restore_typed_read_rules)
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      simp_tac bool_ss [Once compile_store_memory_typed_def,LET_THM,comp_ignore_bind_def,compile_copy_memory_dynamic_def] >>
      Cases_on `type_memory_bytes cenv dt = type_memory_bytes cenv sty /\ dt = sty` >>
      first_assum (fn th => CHANGED_TAC (simp_tac bool_ss [th])) >>
      RESTORE_SLOT_IHS >> RESTORE_READ_SEQUENCE restore_typed_read_rules)
  >- (rpt gen_tac >> strip_tac >> PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >> RESTORE_READ_SEQUENCE []) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  simp_tac bool_ss [Once compile_store_memory_typed_def,LET_THM,comp_ignore_bind_def] >>
  Cases_on `ALOOKUP sfs name` >> simp_tac bool_ss [optionTheory.option_case_def] >>
  TRY (PairCases_on `x`) >> simp_tac bool_ss [pairTheory.pair_case_thm,pairTheory.UNCURRY,pairTheory.FST,pairTheory.SND] >>
  RESTORE_SLOT_IHS >> RESTORE_READ_SEQUENCE restore_typed_read_rules
QED

Theorem restore_typed_age_only_reads:
  (!cenv dst dt src sty st st' i v.
    compile_store_memory_typed cenv dst dt src sty st = ((),st') /\
    (!x. dst = Var x ==> not_fresh_at st x) /\ (!x. src = Var x ==> not_fresh_at st x) /\
    MEM i (added_insts st st') /\ MEM (Var v) i.inst_operands ==>
    not_fresh_at st' v /\ (not_fresh_at st v ==> dst = Var v \/ src = Var v)) /\
  (!cenv dst src dts sts doff soff st st' i v.
    compile_typed_copy_fields cenv dst src dts sts doff soff st = ((),st') /\
    (!x. dst = Var x ==> not_fresh_at st x) /\ (!x. src = Var x ==> not_fresh_at st x) /\
    MEM i (added_insts st st') /\ MEM (Var v) i.inst_operands ==>
    not_fresh_at st' v /\ (not_fresh_at st v ==> dst = Var v \/ src = Var v)) /\
  (!cenv dst dt src sty n st st' i v.
    compile_copy_sarray_typed cenv dst dt src sty n st = ((),st') /\
    (!x. dst = Var x ==> not_fresh_at st x) /\ (!x. src = Var x ==> not_fresh_at st x) /\
    MEM i (added_insts st st') /\ MEM (Var v) i.inst_operands ==>
    not_fresh_at st' v /\ (not_fresh_at st v ==> dst = Var v \/ src = Var v)) /\
  (!cenv dst dt cap src sty st st' i v.
    compile_copy_dynarray_typed cenv dst dt cap src sty st = ((),st') /\
    (!x. dst = Var x ==> not_fresh_at st x) /\ (!x. src = Var x ==> not_fresh_at st x) /\
    MEM i (added_insts st st') /\ MEM (Var v) i.inst_operands ==>
    not_fresh_at st' v /\ (not_fresh_at st v ==> dst = Var v \/ src = Var v)) /\
  (!cenv dst src dfs sfs doff soff st st' i v.
    compile_struct_typed_copy cenv dst src dfs sfs doff soff st = ((),st') /\
    (!x. dst = Var x ==> not_fresh_at st x) /\ (!x. src = Var x ==> not_fresh_at st x) /\
    MEM i (added_insts st st') /\ MEM (Var v) i.inst_operands ==>
    not_fresh_at st' v /\ (not_fresh_at st v ==> dst = Var v \/ src = Var v))
Proof
  rpt conj_tac >> rpt gen_tac >> strip_tac >>
  qpat_assum `_ st = ((),st')` (fn run =>
    let val (head,args) = strip_comb (rator (lhs (concl run)))
        val rule = List.find (can (find_term (same_const head)) o concl) (CONJUNCTS restore_typed_read_scope) |> valOf
        val scope = SIMP_RULE bool_ss [] (restore_read_normalize (SPECL (args @ [``[dst:operand;src]``]) rule))
    in mp_tac (Q.INST [`VP` |-> `K T`] scope) >>
       mp_tac (Q.INST [`VP` |-> `\x. x <> v`] scope) end) >>
  simp[shape_fresh_names_def] >> metis_tac[]
QED

Theorem restore_copy_intermediate_labels_distinct:
  !mid st'. cs_extends mid st' /\ compile_state_ok st' ==>
    ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks mid))
Proof
  rpt strip_tac >> drule_then strip_assume_tac block_labels_cs_extends >>
  drule externalEntryShapeTheory.compile_state_ok_all_blocks_distinct >>
  simp[ALL_DISTINCT_APPEND] >> metis_tac[]
QED

Triviality restore_slot_latch_excludes_name:
  end_slot_loop (counter,header,exit) latch = ((),st') /\
  v <> counter /\ v <> STRING #"%" (toString latch.cs_next_var) ==>
  !i. MEM i (added_insts latch st') ==> ~MEM (Var v) i.inst_operands
Proof
  simp[end_slot_loop_def, emit_op_def, emit_inst_def, fresh_var_def, fresh_id_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def,
       emit_def, new_block_def, added_insts_def, state_insts_def,
       all_blocks_def, mk_inst_def, DROP_LENGTH_APPEND] >>
  strip_tac >> gvs[DROP_APPEND, DROP_LENGTH_TOO_LONG] >>
  `!m n k:num. m + n - (m + (n + k)) = 0` by decide_tac >>
  pop_assum (fn th => simp[th]) >> rpt strip_tac >> gvs[]
QED

Triviality restore_typed_array_latch_emission:
  end_slot_loop (counter,header,exit) after =
    ((),typed_array_loop_finish counter header exit after)
Proof
  simp_tac bool_ss [end_slot_loop_def, emit_op_def, emit_inst_def, fresh_var_def,
    fresh_id_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
    emit_def, new_block_def, LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND,
    compile_state_accessors, compile_state_accfupds] >>
  simp_tac bool_ss [typed_array_loop_finish_def, typed_array_loop_counter_def,
    compiler_var_name_def, pairTheory.PAIR_EQ, compile_state_component_equality,
    compile_state_accessors, compile_state_accfupds] >>
  simp_tac bool_ss [combinTheory.K_THM, GSYM APPEND_ASSOC, APPEND, ADD_CLAUSES,
    DECIDE ``(n + 1 + 1 = n + 2) /\ (n + 1 + 1 + 1 = n + 3)``] >>
  simp[]
QED

Theorem restore_typed_array_latch_excludes_child_name:
  not_fresh_at child counter /\ ~not_fresh_at child v /\ not_fresh_at after v ==>
  !i. MEM i (added_insts after (typed_array_loop_finish counter header exit after)) ==>
    ~MEM (Var v) i.inst_operands
Proof
  strip_tac >>
  mp_tac (Q.INST [`latch` |-> `after`,
    `st'` |-> `typed_array_loop_finish counter header exit after`]
    restore_slot_latch_excludes_name) >>
  simp[restore_typed_array_latch_emission] >>
  impl_tac >- (conj_tac >> strip_tac >> gvs[not_fresh_at_def]) >> simp[]
QED

Triviality restore_typed_array_finish_labels:
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks (typed_array_loop_finish counter header exit after))) ==>
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks after)) /\ exit NOTIN bound_labels after
Proof
  simp[typed_array_loop_finish_def, all_blocks_def, bound_labels_def,
       MAP_APPEND, MAP_REVERSE, ALL_DISTINCT_APPEND, MEM_REVERSE] >> metis_tac[]
QED

Triviality restore_typed_array_latch_targets:
  MEM i (added_insts after (typed_array_loop_finish counter header exit after)) /\
  MEM lbl (extend_window_targets i) ==>
  lbl = header
Proof
  simp[typed_array_loop_finish_def, typed_array_loop_counter_def,
       added_insts_def, state_insts_def, all_blocks_def, mk_inst_def,
       DROP_APPEND, DROP_LENGTH_TOO_LONG,
       DECIDE ``m + n - (m + (n + k)) = 0``] >>
  strip_tac >> gvs[extend_window_targets_def, get_successors_def,
    is_terminator_def, venomStateTheory.get_label_def]
QED

Triviality restore_child_labels_disjoint:
  cs_extends child after /\ ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks after)) ==>
  !lbl. MEM lbl (added_labels child after) ==>
    lbl NOTIN bound_labels child /\ lbl IN bound_labels after
Proof
  strip_tac >>
  drule block_labels_cs_extends >> strip_tac >>
  drule peak_bound_labels_append >> strip_tac >>
  fs[all_blocks_def, MAP_APPEND, MAP_REVERSE, ALL_DISTINCT_APPEND,
     bound_labels_def, MEM_REVERSE] >> metis_tac[]
QED

Theorem restore_typed_array_latch_positions:
  out_st = typed_array_loop_finish counter header exit after /\
  v = compiler_var_name after.cs_next_var 0 /\
  not_fresh_at after counter /\ cs_extends start after /\
  (!i. MEM i (added_insts start after) ==> ~MEM (Var v) i.inst_operands) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ^restore_copy_cut fn closing r v start out_st ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  `cs_extends after out_st` by simp[typed_array_loop_finish_extends] >>
  `fn_has_code after out_st fn` by metis_tac[fn_has_code_mid, cs_extends_refl] >>
  `lookup_block after.cs_current_bb fn.fn_blocks = SOME
    <| bb_label := after.cs_current_bb;
       bb_instructions := after.cs_current_insts ++
         typed_array_loop_counter after.cs_next_id after.cs_next_var counter header |>`
    by metis_tac[typed_array_loop_suffix_contains] >>
  `v <> counter` by
    (qpat_assum `not_fresh_at after counter`
       (qspec_then `after.cs_next_var` mp_tac o REWRITE_RULE [not_fresh_at_def]) >>
     simp[compiler_var_name_def] >> metis_tac[]) >>
  `added_insts after out_st =
    typed_array_loop_counter after.cs_next_id after.cs_next_var counter header` by
    simp[typed_array_loop_finish_def, added_insts_def, state_insts_def, all_blocks_def,
         DROP_APPEND, DROP_LENGTH_TOO_LONG, DECIDE ``m + n - (m + (n + k)) = 0``] >>
  `added_insts start out_st = added_insts start after ++ added_insts after out_st` by
    metis_tac[compilerInstructionSuffixTheory.added_insts_append] >>
  `!i. MEM i (fn_insts fn) /\ MEM (Var v) i.inst_operands ==>
    i = mk_inst (after.cs_next_id + 1) ASSIGN [Var v] [counter]` by
    (rpt strip_tac >>
     `MEM i (added_insts start out_st)` by metis_tac[] >>
     qpat_assum `added_insts start out_st = _` (fn split =>
       qpat_x_assum `MEM i (added_insts start out_st)`
         (mp_tac o REWRITE_RULE [split, MEM_APPEND])) >>
     qpat_assum `added_insts after out_st = _` (fn code =>
       simp_tac (srw_ss()) [code, typed_array_loop_counter_def, mk_inst_def]) >>
     rpt strip_tac >> gvs[] >>
     metis_tac[]) >>
  `get_instruction
    <| bb_label := after.cs_current_bb;
       bb_instructions := after.cs_current_insts ++
         typed_array_loop_counter after.cs_next_id after.cs_next_var counter header |>
    (LENGTH after.cs_current_insts) =
    SOME (mk_inst after.cs_next_id ADD [Var counter; Lit 1w] [v])` by
    simp[get_instruction_def, EL_APPEND_EQN, typed_array_loop_counter_def] >>
  irule restore_redefined_from_live_positions >> simp[] >>
  qexists_tac `{(after.cs_current_bb,SUC (LENGTH after.cs_current_insts))}` >>
  simp[] >> conj_tac
  >- (strip_tac >> strip_tac >>
      `lookup_block closing.bb_label fn.fn_blocks = SOME closing` by
        fs[wf_function_def, fn_labels_def, venomExecProofsTheory.MEM_lookup_block] >>
      `MEM (EL r closing.bb_instructions) (added_insts after out_st)` by
        gvs[EL_APPEND_EQN, typed_array_loop_counter_def] >>
      metis_tac[MEM_APPEND]) >>
  conj_tac
  >- (gen_tac >> PairCases_on `p` >>
      simp[inl_restore_unwritten_edge_def, PULL_EXISTS, AllCaseEqs()] >>
      rpt strip_tac >> gvs[mk_inst_def, is_terminator_def]) >>
  rpt strip_tac >>
  `MEM i (fn_insts fn)` by
    (fs[get_instruction_def, AllCaseEqs()] >>
     metis_tac[lookup_block_fn_insts, EL_MEM]) >>
  `i = mk_inst (after.cs_next_id + 1) ASSIGN [Var v] [counter]` by
    metis_tac[] >>
  qabbrev_tac `latch_bb = <| bb_label := after.cs_current_bb;
    bb_instructions := after.cs_current_insts ++
      typed_array_loop_counter after.cs_next_id after.cs_next_var counter header |>` >>
  `get_instruction latch_bb (SUC (LENGTH after.cs_current_insts)) = SOME i` by
    simp[Abbr `latch_bb`, get_instruction_def, EL_APPEND_EQN,
         typed_array_loop_counter_def, DECIDE ``SUC n - n = 1``] >>
  imp_res_tac venomExecProofsTheory.lookup_block_MEM >>
  imp_res_tac venomExecProofsTheory.lookup_block_label >>
  fs[wf_function_def, get_instruction_def, AllCaseEqs()] >>
  metis_tac[fn_inst_ids_distinct_position_unique]
QED

Theorem restore_typed_array_prefix_writers:
  fn_has_code start
    (typed_array_loop_start start header body_label exit len_op dst src dsize ssize) fn /\
  j < 7 ==>
  ?bb i.
    lookup_block (if j = 0 then start.cs_current_bb else if j < 3 then header else body_label)
      fn.fn_blocks = SOME bb /\
    get_instruction bb
      (if j = 0 then LENGTH start.cs_current_insts else if j < 3 then j - 1 else j - 3) = SOME i /\
    MEM (compiler_var_name start.cs_next_var j) i.inst_outputs
Proof
  strip_tac >> drule_then strip_assume_tac typed_array_loop_prefix_contains >>
  `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6` by decide_tac >>
  gvs[IS_PREFIX_APPEND, typed_array_loop_entry_def, typed_array_loop_header_def,
      typed_array_loop_addresses_def, get_instruction_def, EL_APPEND_EQN, mk_inst_def]
QED

Theorem restore_typed_array_prefix_reads:
  child = typed_array_loop_start start header body_label exit len_op dst src dsize ssize /\
  (!x. MEM (Var x) [len_op;dst;src] ==> not_fresh_at start x) /\
  v = compiler_var_name start.cs_next_var j /\ j < 7 /\
  MEM i (added_insts start child) /\ MEM (Var v) i.inst_operands ==>
  (j < 3 /\ MEM i (DROP j (typed_array_loop_header start.cs_next_id
    start.cs_next_var body_label exit len_op))) \/
  ((j = 0 \/ 3 <= j) /\ MEM i (DROP (if j = 0 then 0 else j - 2)
    (typed_array_loop_addresses start.cs_next_id start.cs_next_var dst src dsize ssize)))
Proof
  strip_tac >>
  `~not_fresh_at start v` by
    (simp[not_fresh_at_def, compiler_var_name_def] >>
     qexists_tac `start.cs_next_var + j` >> simp[]) >>
  `Var v <> len_op /\ Var v <> dst /\ Var v <> src` by metis_tac[MEM] >>
  `!n. v = compiler_var_name start.cs_next_var n <=> j = n` by
    simp[compiler_var_name_def, restore_counter_name_inj] >>
  `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6` by decide_tac >>
  gvs[typed_array_loop_start_def, typed_array_loop_entry_def,
      typed_array_loop_header_def, typed_array_loop_addresses_def,
      added_insts_def, state_insts_def, all_blocks_def, DROP_APPEND,
      DROP_LENGTH_TOO_LONG, DECIDE ``m + n - (m + (n + k)) = 0``] >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs[mk_inst_def]
QED

Triviality restore_typed_array_prefix_fence:
  child = typed_array_loop_start start header body_label exit len_op dst src dsize ssize /\
  (!x. MEM (Var x) [len_op;dst;src] ==> not_fresh_at start x) /\
  ~not_fresh_at child v ==>
  !i. MEM i (added_insts start child) ==>
    ~MEM (Var v) i.inst_operands /\
    !lbl. MEM lbl (extend_window_targets i) ==> MEM lbl [header;body_label;exit]
Proof
  strip_tac >>
  `child.cs_next_var = start.cs_next_var + 7` by simp[typed_array_loop_start_def] >>
  `~not_fresh_at start v` by
    (mp_tac (Q.SPECL [`start`, `child`, `v`] loweringShapeDefsTheory.not_fresh_at_mono) >>
     simp[]) >>
  `Var v <> len_op /\ Var v <> dst /\ Var v <> src` by
    (fs[] >> metis_tac[]) >>
  `!j. j < 7 ==> v <> compiler_var_name start.cs_next_var j` by
    (fs[not_fresh_at_def, compiler_var_name_def] >>
     gen_tac >> strip_tac >> strip_tac >> gvs[restore_counter_name_inj] >> decide_tac) >>
  rpt gen_tac >>
  Q.PAT_X_ASSUM `child = _` SUBST_ALL_TAC >>
  simp[typed_array_loop_start_def, typed_array_loop_entry_def, typed_array_loop_header_def,
       typed_array_loop_addresses_def, added_insts_def, state_insts_def, all_blocks_def,
       DROP_APPEND, DROP_LENGTH_TOO_LONG, DECIDE ``m + n - (m + (n + k)) = 0``] >>
  strip_tac >> gvs[mk_inst_def, extend_window_targets_def, get_successors_def,
    is_terminator_def, venomStateTheory.get_label_def] >> rpt strip_tac >> simp[]
QED

Theorem restore_typed_array_recursive_child_cut:
  child = typed_array_loop_start start header body_label exit len_op dst src dsize ssize /\
  out_st = typed_array_loop_finish counter header exit after /\
  (!x. MEM (Var x) [len_op;dst;src] ==> not_fresh_at start x) /\
  not_fresh_at child counter /\ ~not_fresh_at child v /\ not_fresh_at after v /\
  cs_extends child after /\ ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks out_st)) /\
  ^restore_copy_cut fn closing r v start out_st ==>
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks after)) /\ ^restore_copy_cut fn closing r v child after
Proof
  BETA_TAC >> strip_tac >>
  `cs_extends start child /\ cs_extends after out_st` by
    simp[typed_array_loop_start_extends, typed_array_loop_finish_extends] >>
  `cs_extends child out_st` by metis_tac[cs_extends_trans] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks after)) /\ exit NOTIN bound_labels after` by
    metis_tac[restore_typed_array_finish_labels] >>
  `header IN bound_labels child /\ body_label IN bound_labels child` by
    simp[typed_array_loop_start_def, bound_labels_def] >>
  `!lbl. MEM lbl (added_labels child after) ==>
    lbl NOTIN bound_labels child /\ lbl IN bound_labels after` by
    (mp_tac restore_child_labels_disjoint >> asm_rewrite_tac[]) >>
  `!i. MEM i (added_insts start child) ==>
    ~MEM (Var v) i.inst_operands /\
    !lbl. MEM lbl (extend_window_targets i) ==> MEM lbl [header;body_label;exit]` by
    (mp_tac restore_typed_array_prefix_fence >> asm_rewrite_tac[]) >>
  `!i. MEM i (added_insts after out_st) ==>
    ~MEM (Var v) i.inst_operands /\
    !lbl. MEM lbl (extend_window_targets i) ==> lbl = header` by
    metis_tac[restore_typed_array_latch_excludes_child_name, restore_typed_array_latch_targets] >>
  `added_insts start out_st =
    added_insts start child ++ added_insts child after ++ added_insts after out_st` by
    (map_every (fn (a,b,c) => mp_tac (Q.INST [`a` |-> a, `b` |-> b, `c` |-> c]
       compilerInstructionSuffixTheory.added_insts_append))
       [(`start`,`child`,`out_st`),(`child`,`after`,`out_st`)] >>
     asm_rewrite_tac[] >> rpt strip_tac >> asm_rewrite_tac[APPEND_ASSOC]) >>
  `added_labels start out_st =
    added_labels start child ++ added_labels child after ++ added_labels after out_st` by
    (map_every (fn (a,b,c) => mp_tac (Q.INST [`a` |-> a, `b` |-> b, `c` |-> c]
       peak_added_labels_append))
       [(`start`,`child`,`out_st`),(`child`,`after`,`out_st`)] >>
     asm_rewrite_tac[] >> rpt strip_tac >> asm_rewrite_tac[APPEND_ASSOC]) >>
  `fn_has_code child after fn` by metis_tac[fn_has_code_mid] >>
  fs[MEM_APPEND] >> metis_tac[]
QED

Theorem restore_typed_sarray_child_instance:
  ~(type_memory_bytes cenv elem = type_memory_bytes cenv src_ty /\
    ~is_abi_dynamic cenv.ce_struct_fields elem) /\
  compile_copy_sarray_typed cenv dst elem src src_ty n st = ((),st') /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\ ^restore_copy_cut fn closing r v st st' ==>
  ?child after.
    compile_store_memory_typed cenv (Var (compiler_var_name st.cs_next_var 6)) elem
      (Var (compiler_var_name st.cs_next_var 5)) src_ty child = ((),after) /\
    child.cs_next_var = st.cs_next_var + 7 /\ st'.cs_next_var = after.cs_next_var + 1 /\
    not_fresh_at child (compiler_var_name st.cs_next_var 6) /\
    not_fresh_at child (compiler_var_name st.cs_next_var 5) /\
    (~not_fresh_at child v /\ not_fresh_at after v ==>
     ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks after)) /\ ^restore_copy_cut fn closing r v child after)
Proof
  BETA_TAC >> strip_tac >>
  qspecl_then [`cenv`,`dst`,`elem`,`src`,`src_ty`,`n`,`st`] mp_tac
    compile_copy_sarray_loop_result >> asm_simp_tac bool_ss [LET_THM, pairTheory.PAIR_EQ] >>
  impl_tac >- metis_tac[] >>
  qabbrev_tac `header = fresh_label_output "typed_sa_cond" st.cs_next_label` >>
  qabbrev_tac `body_lbl = fresh_label_output "typed_sa_body" (st.cs_next_label + 1)` >>
  qabbrev_tac `exit = fresh_label_output "typed_sa_exit" (st.cs_next_label + 2)` >>
  qabbrev_tac `child = typed_array_loop_start st header body_lbl exit
    (Lit (n2w n)) dst src (type_memory_bytes cenv elem) (type_memory_bytes cenv src_ty)` >>
  Cases_on `compile_store_memory_typed cenv (Var (compiler_var_name st.cs_next_var 6))
    elem (Var (compiler_var_name st.cs_next_var 5)) src_ty child` >>
  rename1 `_ = (u,after)` >> Cases_on `u` >> simp[] >> strip_tac >>
  `child.cs_next_var = st.cs_next_var + 7 /\
    st'.cs_next_var = after.cs_next_var + 1` by
    fs[Abbr `child`, typed_array_loop_start_def, typed_array_loop_finish_def] >>
  `!j. j < 7 ==> not_fresh_at child (compiler_var_name st.cs_next_var j)` by
    (simp[not_fresh_at_def, compiler_var_name_def] >> decide_tac) >>
  qpat_assum `!j. j < 7 ==> _`
    (fn age => map_every (fn q => qspec_then q
      (assume_tac o SIMP_RULE (srw_ss()) []) age) [`0`,`5`,`6`]) >>
  `cs_extends child after` by
    metis_tac[ci_mono_def, cj 1 ci_mono_typed_memory_family, pairTheory.SND] >>
  qexistsl_tac [`child`,`after`] >>
  asm_simp_tac bool_ss [] >> conj_tac >- simp[typed_array_loop_finish_def] >>
  disch_then strip_assume_tac >>
  mp_tac (BETA_RULE (Q.INST [`start` |-> `st`, `out_st` |-> `st'`,
    `counter` |-> `compiler_var_name st.cs_next_var 0`, `body_label` |-> `body_lbl`,
    `len_op` |-> `Lit (n2w n)`, `dsize` |-> `type_memory_bytes cenv elem`,
    `ssize` |-> `type_memory_bytes cenv src_ty`]
    restore_typed_array_recursive_child_cut)) >>
  impl_tac
  >- (asm_simp_tac bool_ss [Abbr `child`, MEM] >> rpt strip_tac >>
      gvs[] >> metis_tac[]) >>
  strip_tac >> asm_simp_tac bool_ss [] >> first_assum ACCEPT_TAC
QED

Theorem restore_copy_cut_drop_plain_prefix:
  ^restore_copy_cut fn closing r v st st' /\
  cs_extends st prefix /\ cs_extends prefix st' /\ ~not_fresh_at prefix v /\
  added_labels st prefix = [] /\
  (!i. MEM i (added_insts st prefix) ==>
    ~MEM (Var v) i.inst_operands /\ extend_window_targets i = []) ==>
  ^restore_copy_cut fn closing r v prefix st'
Proof
  BETA_TAC >> strip_tac >>
  `fn_has_code prefix st' fn` by metis_tac[fn_has_code_mid, cs_extends_refl] >>
  `added_labels st st' = added_labels prefix st'` by metis_tac[peak_added_labels_append, APPEND] >>
  `added_insts st st' = added_insts st prefix ++ added_insts prefix st'` by
    metis_tac[compilerInstructionSuffixTheory.added_insts_append] >>
  fs[MEM_APPEND] >> rpt strip_tac >> metis_tac[MEM]
QED

Theorem restore_copy_cut_split_steps:
  ^restore_copy_cut fn closing r v st st' /\ peak_copy_step st mid /\
  peak_copy_step mid st' ==>
  (not_fresh_at mid v /\
   (!i. MEM i (added_insts mid st') ==> ~MEM (Var v) i.inst_operands) ==>
   ^restore_copy_cut fn closing r v st mid) /\
  (~not_fresh_at mid v /\
   (!i. MEM i (added_insts st mid) ==> ~MEM (Var v) i.inst_operands) ==>
   ^restore_copy_cut fn closing r v mid st')
Proof
  BETA_TAC >> strip_tac >>
  drule_all_then strip_assume_tac peak_copy_steps_separate_jump_targets >>
  `cs_extends st mid /\ cs_extends mid st'` by fs[peak_copy_step_def, peak_emit_step_def] >>
  `fn_has_code st mid fn /\ fn_has_code mid st' fn` by metis_tac[fn_has_code_split] >>
  `added_insts st st' = added_insts st mid ++ added_insts mid st'` by
    metis_tac[compilerInstructionSuffixTheory.added_insts_append] >>
  `added_labels st st' = added_labels st mid ++ added_labels mid st'` by
    metis_tac[peak_added_labels_append] >>
  fs[MEM_APPEND] >> metis_tac[]
QED

Theorem restore_copy_cut_split_scoped:
  ^restore_copy_cut fn closing r v st st' /\
  cs_extends st mid /\ cs_extends mid st' /\ ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\
  (!i lbl. MEM i (added_insts st mid) /\ MEM lbl (extend_window_targets i) ==>
    MEM lbl (added_labels st mid)) /\
  (!i lbl. MEM i (added_insts mid st') /\ MEM lbl (extend_window_targets i) ==>
    MEM lbl (added_labels mid st')) ==>
  (not_fresh_at mid v /\
   (!i. MEM i (added_insts mid st') ==> ~MEM (Var v) i.inst_operands) ==>
   ^restore_copy_cut fn closing r v st mid) /\
  (~not_fresh_at mid v /\
   (!i. MEM i (added_insts st mid) ==> ~MEM (Var v) i.inst_operands) ==>
   ^restore_copy_cut fn closing r v mid st')
Proof
  BETA_TAC >> strip_tac >>
  `MAP (\bb. bb.bb_label) (all_blocks st') =
    (MAP (\bb. bb.bb_label) (all_blocks st) ++ added_labels st mid) ++ added_labels mid st'`
    by metis_tac[block_labels_cs_extends] >>
  `!lbl. MEM lbl (added_labels st mid) ==> ~MEM lbl (added_labels mid st')` by
    (fs[ALL_DISTINCT_APPEND] >> metis_tac[MEM_APPEND]) >>
  `fn_has_code st mid fn /\ fn_has_code mid st' fn` by metis_tac[fn_has_code_split] >>
  `added_insts st st' = added_insts st mid ++ added_insts mid st'` by
    metis_tac[compilerInstructionSuffixTheory.added_insts_append] >>
  `added_labels st st' = added_labels st mid ++ added_labels mid st'` by
    metis_tac[peak_added_labels_append] >>
  fs[MEM_APPEND] >> metis_tac[]
QED

Triviality restore_replay_reads_and_counter:
  !tr st.
    state_insts (code_replay tr st) = state_insts st ++ trace_instructions tr /\
    MAP (\bb. bb.bb_label) (all_blocks (code_replay tr st)) =
      MAP (\bb. bb.bb_label) (all_blocks st) ++ trace_labels tr /\
    (code_replay tr st).cs_next_var = st.cs_next_var
Proof
  Induct >> simp[code_replay_def, trace_instructions_def, trace_labels_def] >>
  Cases_on `h` >>
  simp[code_event_def, trace_instructions_def, trace_labels_def, state_insts_def, all_blocks_def,
       emit_def, new_block_def, MAP_APPEND, FLAT_APPEND, APPEND_ASSOC]
QED

Triviality restore_typed_child_replay:
  compile_store_memory_typed cenv dst elem src src_ty st = ((),st') ==>
  ?tr finish.
    st' = code_replay tr (code_patch st.cs_blocks st.cs_current_bb st.cs_current_insts finish) /\
    !blocks lbl insts. compile_store_memory_typed cenv dst elem src src_ty
      (code_patch blocks lbl insts st) = ((),code_replay tr (code_patch blocks lbl insts finish))
Proof
  strip_tac >>
  mp_tac (cj 1 code_trace_typed_copy_family) >>
  disch_then (qspecl_then [`cenv`,`dst`,`elem`,`src`,`src_ty`] mp_tac) >>
  simp_tac bool_ss [code_trace_parametric_def] >>
  disch_then (qspec_then `st` (qx_choosel_then
    [`copy_unit:unit`,`replay_finish:compile_state`,`replay_trace:(instruction + string) list`] assume_tac)) >>
  qexistsl_tac [`replay_trace`,`replay_finish`] >>
  simp_tac bool_ss [oneTheory.one] >> conj_tac
  >- (qpat_assum `compile_store_memory_typed _ _ _ _ _ st = _` (fn actual =>
      qpat_assum `!B L insts. _`
        (qspecl_then [`st.cs_blocks`,`st.cs_current_bb`,`st.cs_current_insts`]
          (ACCEPT_TAC o CONJUNCT2 o REWRITE_RULE [code_patch_self, actual, pairTheory.PAIR_EQ])))) >>
  qpat_assum `!B L insts. _` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [oneTheory.one])
QED

Triviality restore_typed_child_read_shape:
  compile_store_memory_typed cenv dst elem src src_ty st = ((),st') /\
  ~is_label_operand dst /\ ~is_label_operand src /\
  (!x. dst = Var x ==> VP x /\ not_fresh_at st x) /\
  (!x. src = Var x ==> VP x /\ not_fresh_at st x) /\
  shape_fresh_names VP st /\
  MEM i (added_insts st st') /\ MEM (Var v) i.inst_operands ==>
  not_fresh_at st' v /\ VP v
Proof
  strip_tac >>
  drule_then (qx_choosel_then [`replay_trace`,`replay_finish`] strip_assume_tac)
    restore_typed_child_replay >>
  `added_insts st st' = trace_instructions replay_trace /\ st'.cs_next_var = replay_finish.cs_next_var` by
    (qpat_assum `st' = code_replay _ _` SUBST1_TAC >>
     rewrite_tac[added_insts_def, restore_replay_reads_and_counter] >>
     simp[code_patch_def, state_insts_def, all_blocks_def, DROP_APPEND, DROP_LENGTH_TOO_LONG]) >>
  qabbrev_tac `empty = code_patch [] st.cs_current_bb [] st` >>
  qabbrev_tac `out_st = code_replay replay_trace (code_patch [] st.cs_current_bb [] replay_finish)` >>
  `compile_store_memory_typed cenv dst elem src src_ty empty = ((),out_st)`
    by (qpat_assum `!B L insts. _` (qspecl_then [`[]`,`st.cs_current_bb`,`[]`] mp_tac) >>
        simp[Abbr `empty`, Abbr `out_st`, oneTheory.one]) >>
  `state_insts empty = [] /\ empty.cs_next_var = st.cs_next_var /\
    shape_state empty` by
    simp[Abbr `empty`, code_patch_def, state_insts_def, all_blocks_def,
         shape_state_def, shape_base_state_def, opaque_insts_ok_def,
         rets_scoped_def, APPEND_EQ_CONS, def_order_ok_def] >>
  `plain_operand VP empty dst /\ plain_operand VP empty src` by
    fs[plain_operand_def, opaque_out_def, not_fresh_at_def] >>
  `shape_fresh_names VP empty` by fs[shape_fresh_names_def, not_fresh_at_def] >>
  mp_tac (cj 1 compile_typed_copy_shape) >>
  disch_then (qspecl_then [`cenv`,`dst`,`elem`,`src`,`src_ty`] mp_tac) >>
  simp_tac bool_ss [shape_step_def] >>
  disch_then (qspecl_then [`F`,`empty`,`()`,`out_st`] mp_tac) >>
  asm_simp_tac (srw_ss()) [shape_state_def] >> strip_tac >>
  `state_insts out_st = trace_instructions replay_trace /\ out_st.cs_next_var = replay_finish.cs_next_var` by
    (simp_tac bool_ss [Abbr `out_st`, restore_replay_reads_and_counter] >>
     simp[code_patch_def, state_insts_def, all_blocks_def]) >>
  `added_insts empty out_st = trace_instructions replay_trace` by simp[added_insts_def] >>
  fs[shape_base_state_def, not_fresh_at_def, shape_extends_def,
     EVERY_MEM, shape_inst_names_def] >> metis_tac[]
QED

Theorem restore_typed_child_read_age:
  compile_store_memory_typed cenv dst elem src src_ty st = ((),st') /\
  ~is_label_operand dst /\ ~is_label_operand src /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\
  MEM i (added_insts st st') /\ MEM (Var v) i.inst_operands ==>
  not_fresh_at st' v
Proof
  mp_tac (Q.INST [`VP` |-> `K T`] restore_typed_child_read_shape) >> simp[]
QED

Theorem restore_typed_child_old_reads:
  compile_store_memory_typed cenv dst elem src src_ty st = ((),st') /\
  ~is_label_operand dst /\ ~is_label_operand src /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\
  MEM i (added_insts st st') /\ MEM (Var v) i.inst_operands /\ not_fresh_at st v ==>
  dst = Var v \/ src = Var v
Proof
  strip_tac >> spose_not_then strip_assume_tac >>
  mp_tac (Q.INST [`VP` |-> `\x. x <> v`] restore_typed_child_read_shape) >>
  simp[shape_fresh_names_def] >> metis_tac[]
QED

Triviality restore_offset_old_read_scope:
  compile_with_byte_offset op off st = (out,mid) /\
  ~is_label_operand op /\ op <> Var v /\ not_fresh_at st v ==>
  cs_extends st mid /\ not_fresh_at mid v /\ ~is_label_operand out /\ out <> Var v /\
  (!i. MEM i (added_insts st mid) ==> ~MEM (Var v) i.inst_operands)
Proof
  Cases_on `off = 0`
  >- (strip_tac >> gvs[compile_with_byte_offset_def, comp_return_def] >>
      simp[added_insts_def, cs_extends_refl]) >>
  strip_tac >>
  qpat_x_assum `compile_with_byte_offset op off st = (out,mid)`
    (fn th => mp_tac th) >>
  simp[compile_with_byte_offset_def] >> strip_tac >>
  drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_op >>
  conj_tac
  >- fs[ci_mono_def] >>
  conj_tac
  >- (irule loweringShapeDefsTheory.not_fresh_at_mono >> qexists_tac `st` >>
      fs[ci_mono_def]) >>
  conj_tac
  >- simp[stackPlanTypesTheory.is_label_operand_def] >>
  conj_tac
  >- (strip_tac >> gvs[]) >>
  rpt strip_tac >>
  qpat_assum `added_insts st mid = _` (fn eq =>
    qpat_x_assum `MEM i (added_insts st mid)` (fn mem =>
      mp_tac mem >> rw[eq] >> simp[mk_inst_def, MEM] >>
      strip_tac >> gvs[]))
QED

Triviality restore_offset_extends:
  compile_with_byte_offset op off st = (out,mid) ==> cs_extends st mid
Proof
  Cases_on `off = 0`
  >- (strip_tac >> gvs[compile_with_byte_offset_def, comp_return_def, cs_extends_refl]) >>
  simp[compile_with_byte_offset_def, emit_op_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def,
       emit_def] >> strip_tac >> gvs[cs_extends_def] >> qexists_tac `[]` >> simp[]
QED

Triviality restore_offset_var_mono:
  compile_with_byte_offset op off st = (out,mid) ==> st.cs_next_var <= mid.cs_next_var
Proof
  Cases_on `off = 0`
  >- (strip_tac >> gvs[compile_with_byte_offset_def, comp_return_def]) >>
  simp[compile_with_byte_offset_def, emit_op_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def,
       emit_def] >> strip_tac >> gvs[]
QED

Triviality restore_offset_id_mono:
  compile_with_byte_offset op off st = (out,mid) ==> st.cs_next_id <= mid.cs_next_id
Proof
  Cases_on `off = 0`
  >- (strip_tac >> gvs[compile_with_byte_offset_def, comp_return_def]) >>
  simp[compile_with_byte_offset_def, emit_op_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def,
       emit_def] >> strip_tac >> gvs[]
QED

Triviality restore_offset_output_not_fresh:
  compile_with_byte_offset op off st = (out,mid) /\
  (!x. op = Var x ==> not_fresh_at st x) /\
  out = Var v ==> not_fresh_at mid v
Proof
  Cases_on `off = 0`
  >- (strip_tac >> gvs[compile_with_byte_offset_def, comp_return_def]) >>
  simp[compile_with_byte_offset_def, emit_op_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def,
       emit_def] >> strip_tac >> gvs[] >>
  fs[not_fresh_at_def, restore_counter_name_inj] >> decide_tac
QED

Triviality restore_offset_prefix_frame:
  compile_with_byte_offset op off st = (out,mid) /\
  (!x. op = Var x ==> not_fresh_at st x) /\ ~not_fresh_at mid v ==>
  cs_extends st mid /\ added_labels st mid = [] /\
  (!i. MEM i (added_insts st mid) ==>
    ~MEM (Var v) i.inst_operands /\ extend_window_targets i = [])
Proof
  Cases_on `off = 0`
  >- (strip_tac >> gvs[compile_with_byte_offset_def,comp_return_def] >>
      simp[cs_extends_refl,added_insts_def,added_labels_def]) >>
  simp[compile_with_byte_offset_def] >> strip_tac >>
  drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_op >>
  `op <> Var v` by metis_tac[ci_mono_def, not_fresh_at_mono] >>
  `same_blocks st mid` by metis_tac[emit_op_same_blocks] >>
  fs[ci_mono_def, same_blocks_def, added_labels_def, all_blocks_def,
     mk_inst_def,extend_window_targets_def]
QED

Theorem restore_field_offsets_cut:
  compile_with_byte_offset dst doff st = (dp,a) /\
  compile_with_byte_offset src soff a = (sp,b) /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\
  cs_extends b st' /\ ~not_fresh_at b v /\ ^restore_copy_cut fn closing r v st st' ==>
  ^restore_copy_cut fn closing r v b st' /\
  (!x. dp = Var x ==> not_fresh_at b x) /\ (!x. sp = Var x ==> not_fresh_at b x)
Proof
  BETA_TAC >> strip_tac >>
  `a.cs_next_var <= b.cs_next_var /\ st.cs_next_var <= a.cs_next_var`
    by metis_tac[restore_offset_var_mono] >>
  `~not_fresh_at a v /\ (!x. src = Var x ==> not_fresh_at a x)` by metis_tac[not_fresh_at_mono] >>
  `cs_extends st a /\ added_labels st a = [] /\
    (!i. MEM i (added_insts st a) ==> ~MEM (Var v) i.inst_operands /\ extend_window_targets i = [])`
    by metis_tac[restore_offset_prefix_frame] >>
  `cs_extends a b /\ added_labels a b = [] /\
    (!i. MEM i (added_insts a b) ==> ~MEM (Var v) i.inst_operands /\ extend_window_targets i = [])`
    by metis_tac[restore_offset_prefix_frame] >>
  `cs_extends st b /\ added_labels st b = []` by metis_tac[cs_extends_trans,peak_added_labels_append,APPEND] >>
  `added_insts st b = added_insts st a ++ added_insts a b`
    by metis_tac[compilerInstructionSuffixTheory.added_insts_append] >>
  mp_tac (BETA_RULE (Q.INST [`prefix` |-> `b`] restore_copy_cut_drop_plain_prefix)) >>
  impl_tac >- (simp[MEM_APPEND] >> metis_tac[]) >>
  strip_tac >> asm_simp_tac bool_ss [] >>
  metis_tac[restore_offset_output_not_fresh,not_fresh_at_mono]
QED

Theorem restore_typed_fields_old_reads:
  !dts sts doff soff st st' cenv dst src v.
  compile_typed_copy_fields cenv dst src dts sts doff soff st = ((),st') /\
  ~is_label_operand dst /\ ~is_label_operand src /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\
  not_fresh_at st v /\ dst <> Var v /\ src <> Var v ==>
  !i. MEM i (added_insts st st') ==> ~MEM (Var v) i.inst_operands
Proof
  Induct
  >- (rpt gen_tac >> Cases_on `sts` >>
      PURE_ONCE_REWRITE_TAC [cj 2 compile_store_memory_typed_def] >>
      simp[comp_return_def, added_insts_def]) >>
  rpt gen_tac >>
  Cases_on `sts`
  >- (PURE_ONCE_REWRITE_TAC [cj 3 compile_store_memory_typed_def] >>
      simp[comp_return_def, added_insts_def]) >>
  PURE_ONCE_REWRITE_TAC [cj 4 compile_store_memory_typed_def] >>
  simp[LET_THM, comp_bind_def,
       comp_ignore_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  rename1 `compile_with_byte_offset dst doff st = (dp,a)` >>
  rename1 `compile_with_byte_offset src soff a = (sp,b)` >>
  rename1 `compile_store_memory_typed cenv dp sty sp h' b = ((),c)` >>
  rename1 `compile_typed_copy_fields cenv dst src srest t _ _ c = ((),st')` >>
  `cs_extends st a /\ cs_extends a b /\ cs_extends b c /\ cs_extends c st'` by
    (rpt conj_tac >- metis_tac[restore_offset_extends] >-
     metis_tac[restore_offset_extends] >-
     metis_tac[ci_mono_def, cj 1 ci_mono_typed_memory_family, pairTheory.SND] >-
     (qpat_assum `compile_typed_copy_fields _ _ _ _ _ _ _ _ = _` mp_tac >>
      metis_tac[ci_mono_def, cj 2 ci_mono_typed_memory_family, pairTheory.SND])) >>
  `cs_extends st b /\ cs_extends st c /\ cs_extends st st'` by
    metis_tac[cs_extends_trans] >>
  `ci_mono st a /\ ci_mono a b /\ ci_mono b c /\ ci_mono c st'` by
    (rpt conj_tac >-
       metis_tac[ci_mono_def, restore_offset_var_mono, restore_offset_id_mono,
                 restore_offset_extends] >-
     metis_tac[ci_mono_def, restore_offset_var_mono, restore_offset_id_mono,
               restore_offset_extends] >-
     (qpat_assum `compile_store_memory_typed _ _ _ _ _ _ = _` mp_tac >>
      metis_tac[ci_mono_def, cj 1 ci_mono_typed_memory_family, pairTheory.SND]) >-
     (qpat_assum `compile_typed_copy_fields _ _ _ _ _ _ _ _ = _` mp_tac >>
      metis_tac[ci_mono_def, cj 2 ci_mono_typed_memory_family, pairTheory.SND])) >>
  `not_fresh_at b v /\ not_fresh_at c v /\ not_fresh_at st' v` by
    metis_tac[ci_mono_def, not_fresh_at_mono, LESS_EQ_TRANS] >>
  `not_fresh_at a v` by metis_tac[ci_mono_def, not_fresh_at_mono] >>
  `!x. src = Var x ==> not_fresh_at a x` by
    (rpt strip_tac >> metis_tac[ci_mono_def, not_fresh_at_mono, LESS_EQ_TRANS]) >>
  `~is_label_operand dp /\ dp <> Var v /\
   (!i. MEM i (added_insts st a) ==> ~MEM (Var v) i.inst_operands)` by
    metis_tac[restore_offset_old_read_scope] >>
  `~is_label_operand sp /\ sp <> Var v /\
   (!i. MEM i (added_insts a b) ==> ~MEM (Var v) i.inst_operands)` by
    metis_tac[restore_offset_old_read_scope] >>
  `!x. dp = Var x ==> not_fresh_at b x` by
    (rpt strip_tac >>
     metis_tac[restore_offset_output_not_fresh, ci_mono_def,
               not_fresh_at_mono, LESS_EQ_TRANS]) >>
  `!x. sp = Var x ==> not_fresh_at b x` by
    (rpt strip_tac >>
     metis_tac[restore_offset_output_not_fresh, ci_mono_def,
               not_fresh_at_mono, LESS_EQ_TRANS]) >>
  `!i. MEM i (added_insts b c) ==> ~MEM (Var v) i.inst_operands` by
    (rpt strip_tac >>
     drule_all restore_typed_child_old_reads >> metis_tac[]) >>
  `!x. dst = Var x ==> not_fresh_at c x` by
    (rpt strip_tac >> metis_tac[ci_mono_def, not_fresh_at_mono, LESS_EQ_TRANS]) >>
  `!x. src = Var x ==> not_fresh_at c x` by
    (rpt strip_tac >> metis_tac[ci_mono_def, not_fresh_at_mono, LESS_EQ_TRANS]) >>
  `!i. MEM i (added_insts c st') ==> ~MEM (Var v) i.inst_operands` by
    (first_x_assum
       (qspecl_then [`t`, `doff + type_memory_bytes cenv sty`,
                     `soff + type_memory_bytes cenv h'`, `c`, `st'`,
                     `cenv`, `dst`, `src`, `v`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> metis_tac[]) >>
     disch_then ACCEPT_TAC) >>
  `added_insts st c =
     added_insts st a ++ added_insts a b ++ added_insts b c` by
    (mp_tac (Q.INST [`a` |-> `st`, `b` |-> `a`, `c` |-> `c`]
       (SPEC_ALL compilerInstructionSuffixTheory.added_insts_append)) >>
     impl_tac >- metis_tac[cs_extends_trans] >>
     disch_then (fn th => rw[th]) >>
     mp_tac (Q.INST [`a` |-> `a`, `b` |-> `b`, `c` |-> `c`]
       (SPEC_ALL compilerInstructionSuffixTheory.added_insts_append)) >>
     impl_tac >- simp[] >>
     disch_then (fn th => rw[th]) >> simp[APPEND_ASSOC]) >>
  `added_insts st st' = added_insts st c ++ added_insts c st'` by
    (mp_tac (Q.INST [`a` |-> `st`, `b` |-> `c`, `c` |-> `st'`]
       (SPEC_ALL compilerInstructionSuffixTheory.added_insts_append)) >>
     impl_tac >- simp[] >> disch_then ACCEPT_TAC) >>
  simp[MEM_APPEND] >> rpt strip_tac >> metis_tac[]
QED

Theorem restore_typed_child_targets:
  compile_store_memory_typed cenv dst elem src src_ty st = ((),st') /\
  st.cs_current_bb NOTIN compiler_labels_future st.cs_next_label /\
  MEM i (added_insts st st') /\ MEM lbl (extend_window_targets i) ==>
  MEM lbl (added_labels st st')
Proof
  strip_tac >>
  drule_then (qx_choosel_then [`replay_trace`,`replay_finish`] strip_assume_tac)
    restore_typed_child_replay >>
  qabbrev_tac `empty = code_patch [] st.cs_current_bb [] st` >>
  qabbrev_tac `out_st = code_replay replay_trace (code_patch [] st.cs_current_bb [] replay_finish)` >>
  `compile_store_memory_typed cenv dst elem src src_ty empty = ((),out_st)`
    by (qpat_assum `!B L insts. _` (qspecl_then [`[]`,`st.cs_current_bb`,`[]`] mp_tac) >>
        simp[Abbr `empty`, Abbr `out_st`, oneTheory.one]) >>
  `compile_state_ok empty` by
    fs[Abbr `empty`, code_patch_def, compile_state_ok_def, bound_labels_def] >>
  `peak_copy_step empty out_st` by metis_tac[peak_typed_copy_step] >>
  `added_insts st st' = trace_instructions replay_trace /\ added_labels st st' = trace_labels replay_trace` by
    (qpat_assum `st' = code_replay _ _` SUBST1_TAC >>
     rewrite_tac[added_insts_def, added_labels_def, restore_replay_reads_and_counter] >>
     simp[code_patch_def, state_insts_def, all_blocks_def, MAP_APPEND, DROP_APPEND, DROP_LENGTH_TOO_LONG]) >>
  `added_insts empty out_st = trace_instructions replay_trace /\
    added_labels empty out_st = trace_labels replay_trace` by
    (simp_tac bool_ss [Abbr `empty`, Abbr `out_st`, added_insts_def, added_labels_def,
                       restore_replay_reads_and_counter] >>
     simp[code_patch_def, state_insts_def, all_blocks_def]) >>
  `MEM lbl (get_successors i)` by
    (Cases_on `i.inst_opcode` >>
     fs[extend_window_targets_def, get_successors_def, is_terminator_def, MEM_MAP, MEM_FILTER] >>
     metis_tac[MEM_DROP_IMP]) >>
  fs[peak_copy_step_def, EVERY_MEM] >> metis_tac[]
QED

Triviality restore_typed_replay_empty:
  code_trace_parametric (m:unit compiler) /\ m st = ((),st') ==>
  ?empty out_st. m empty = ((),out_st) /\
    compile_state_ok empty /\ shape_state empty /\ state_insts empty = [] /\
    empty.cs_next_var = st.cs_next_var /\ out_st.cs_next_var = st'.cs_next_var /\
    added_insts empty out_st = added_insts st st' /\ added_labels empty out_st = added_labels st st'
Proof
  simp_tac bool_ss [code_trace_parametric_def] >> strip_tac >>
  first_x_assum (qspec_then `st` strip_assume_tac) >>
  qpat_assum `!B L insts. _`
    (qspecl_then [`st.cs_blocks`,`st.cs_current_bb`,`st.cs_current_insts`]
      (assume_tac o SIMP_RULE (srw_ss()) [code_patch_self,oneTheory.one])) >>
  `st' = code_replay tr (code_patch st.cs_blocks st.cs_current_bb st.cs_current_insts sb)` by metis_tac[pairTheory.PAIR_EQ] >>
  qexistsl_tac [`code_patch [] "" [] st`,`code_replay tr (code_patch [] "" [] sb)`] >>
  `"" NOTIN compiler_labels_future st.cs_next_label` by
    (strip_tac >> drule runtime_future_label_prefix >> simp[]) >>
  qpat_assum `st' = code_replay _ _` SUBST1_TAC >>
  simp_tac bool_ss [added_insts_def,added_labels_def,restore_replay_reads_and_counter] >>
  simp[code_patch_def,compile_state_ok_def,bound_labels_def,state_insts_def,all_blocks_def,
       shape_state_def,shape_base_state_def,opaque_insts_ok_def,rets_scoped_def,APPEND_EQ_CONS,
       MAP_APPEND,DROP_APPEND,DROP_LENGTH_TOO_LONG] >>
  qpat_assum `!B L insts. _` (qspecl_then [`[]`,`""`,`[]`] mp_tac) >>
  simp[code_patch_def,oneTheory.one,def_order_ok_def]
QED

Theorem restore_typed_replay_targets:
  code_trace_parametric (m:unit compiler) /\ m st = ((),st') /\
  (!s. compile_state_ok s ==> peak_copy_step s (SND (m s))) /\
  MEM i (added_insts st st') /\ MEM lbl (extend_window_targets i) ==>
  MEM lbl (added_labels st st')
Proof
  strip_tac >> drule_all_then (qx_choosel_then [`empty`,`out_st`] strip_assume_tac) restore_typed_replay_empty >>
  `peak_copy_step empty out_st` by metis_tac[pairTheory.SND] >>
  `MEM lbl (get_successors i)` by
    (Cases_on `i.inst_opcode` >>
     fs[extend_window_targets_def,get_successors_def,is_terminator_def,MEM_MAP,MEM_FILTER] >>
     metis_tac[MEM_DROP_IMP]) >>
  fs[peak_copy_step_def,EVERY_MEM] >> metis_tac[]
QED

Theorem restore_slot_copy_targets:
  (!cenv src dst ty tr st st' i lbl.
    compile_store_slots cenv src dst ty tr st = ((),st') /\
    MEM i (added_insts st st') /\ MEM lbl (extend_window_targets i) ==>
    MEM lbl (added_labels st st')) /\
  (!cenv src dst members mo so tr st st' i lbl.
    compile_store_slots_members cenv src dst members mo so tr st = ((),st') /\
    MEM i (added_insts st st') /\ MEM lbl (extend_window_targets i) ==>
    MEM lbl (added_labels st st')) /\
  (!cenv src dst elem cnt tr st st' i lbl.
    compile_copy_elements_to_slots cenv src dst elem cnt tr st = ((),st') /\
    MEM i (added_insts st st') /\ MEM lbl (extend_window_targets i) ==>
    MEM lbl (added_labels st st'))
Proof
  rpt conj_tac >> rpt gen_tac >> strip_tac >> irule restore_typed_replay_targets >>
  (conj_tac >| [qpat_assum `_ st = ((),st')`
      (exists_tac o rator o lhs o concl) >>
      simp[peak_store_slots_copy_step,peak_store_slots_helper_steps] >>
      mp_tac store_slots_trace_family >> simp_tac bool_ss [code_trace_certified_def,code_trace_parametric_def] >> metis_tac[],
    qexists_tac `i` >> simp[]])
QED

Theorem restore_typed_replay_old_reads:
  code_trace_parametric (m:unit compiler) /\ m st = ((),st') /\
  shape_step (\x. x <> v) F compiler_label
    (\s. plain_operand (\x. x <> v) s dst /\ plain_operand (\x. x <> v) s src) m (\u s. T) /\
  ~is_label_operand dst /\ ~is_label_operand src /\
  (!x. dst = Var x ==> not_fresh_at st x) /\ (!x. src = Var x ==> not_fresh_at st x) /\
  not_fresh_at st v /\ dst <> Var v /\ src <> Var v ==>
  !i. MEM i (added_insts st st') ==> ~MEM (Var v) i.inst_operands
Proof
  strip_tac >> drule_all_then (qx_choosel_then [`empty`,`out_st`] strip_assume_tac) restore_typed_replay_empty >>
  `plain_operand (\x. x <> v) empty dst /\ plain_operand (\x. x <> v) empty src` by
    (fs[plain_operand_def,opaque_out_def,not_fresh_at_def] >> metis_tac[]) >>
  `shape_fresh_names (\x. x <> v) empty` by fs[shape_fresh_names_def,not_fresh_at_def] >>
  qpat_assum `shape_step _ _ _ _ _ _`
    (qspecl_then [`empty`,`()`,`out_st`] mp_tac o REWRITE_RULE [shape_step_def]) >>
  asm_simp_tac (srw_ss()) [shape_state_def] >> strip_tac >>
  fs[shape_base_state_def,shape_extends_def,EVERY_MEM,shape_inst_names_def] >> metis_tac[]
QED

Theorem restore_struct_fields_old_reads:
  compile_struct_typed_copy cenv dst src dfs sfs doff soff st = ((),st') /\
  ~is_label_operand dst /\ ~is_label_operand src /\
  (!x. dst = Var x ==> not_fresh_at st x) /\ (!x. src = Var x ==> not_fresh_at st x) /\
  not_fresh_at st v /\ dst <> Var v /\ src <> Var v ==>
  !i. MEM i (added_insts st st') ==> ~MEM (Var v) i.inst_operands
Proof
  strip_tac >> mp_tac (Q.INST [`m` |-> `compile_struct_typed_copy cenv dst src dfs sfs doff soff`]
    restore_typed_replay_old_reads) >>
  simp[code_trace_typed_copy_family,compile_typed_copy_shape]
QED

Theorem restore_typed_field_child_cut:
  compile_store_memory_typed cenv dp dt sp sty b = ((),c) /\
  m c = ((),st') /\ code_trace_parametric m /\
  (!s. compile_state_ok s ==> peak_copy_step s (SND (m s))) /\
  cs_extends c st' /\ ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\ ^restore_copy_cut fn closing r v b st' ==>
  (not_fresh_at c v /\
   (!i. MEM i (added_insts c st') ==> ~MEM (Var v) i.inst_operands) ==>
   ^restore_copy_cut fn closing r v b c) /\
  (~not_fresh_at c v /\
   (!i. MEM i (added_insts b c) ==> ~MEM (Var v) i.inst_operands) ==>
   ^restore_copy_cut fn closing r v c st')
Proof
  BETA_TAC >> strip_tac >>
  `cs_extends b c` by metis_tac[ci_mono_def,cj 1 ci_mono_typed_memory_family,pairTheory.SND] >>
  `!i lbl. MEM i (added_insts b c) /\ MEM lbl (extend_window_targets i) ==> MEM lbl (added_labels b c)` by
    (rpt gen_tac >> mp_tac (Q.INST [`m` |-> `compile_store_memory_typed cenv dp dt sp sty`,
                     `st` |-> `b`,`st'` |-> `c`] restore_typed_replay_targets) >>
     simp[code_trace_typed_copy_family] >>
     `!s. compile_state_ok s ==> peak_copy_step s (SND (compile_store_memory_typed cenv dp dt sp sty s))` by
       (gen_tac >> strip_tac >> Cases_on `compile_store_memory_typed cenv dp dt sp sty s` >>
        metis_tac[peak_typed_copy_step,pairTheory.SND]) >> metis_tac[]) >>
  `!i lbl. MEM i (added_insts c st') /\ MEM lbl (extend_window_targets i) ==> MEM lbl (added_labels c st')`
    by metis_tac[restore_typed_replay_targets] >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `b`,`mid` |-> `c`] restore_copy_cut_split_scoped)) >>
  impl_tac >- (asm_simp_tac bool_ss [] >> rpt conj_tac >> rpt strip_tac >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED

Theorem restore_typed_array_child_avoids_parent_labels:
  header = fresh_label_output h_tag start.cs_next_label /\
  body_label = fresh_label_output b_tag (start.cs_next_label + 1) /\
  exit = fresh_label_output e_tag (start.cs_next_label + 2) /\
  child = typed_array_loop_start start header body_label exit len_op dst src dsize ssize /\
  out_st = typed_array_loop_finish counter header exit after /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks out_st)) /\
  compile_store_memory_typed cenv dst_arg elem src_arg src_ty child = ((),after) /\
  MEM i (added_insts child after) /\ MEM lbl (extend_window_targets i) ==>
  MEM lbl (added_labels child after) /\ ~MEM lbl [header;body_label;exit]
Proof
  strip_tac >>
  `child.cs_current_bb NOTIN compiler_labels_future child.cs_next_label` by
    simp[typed_array_loop_start_def, fresh_label_output_in_future] >>
  `MEM lbl (added_labels child after)` by metis_tac[restore_typed_child_targets] >>
  simp[] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks after)) /\ exit NOTIN bound_labels after` by
    metis_tac[restore_typed_array_finish_labels] >>
  `cs_extends child after` by
    metis_tac[ci_mono_def, cj 1 ci_mono_typed_memory_family, pairTheory.SND] >>
  `header IN bound_labels child /\ body_label IN bound_labels child` by
    simp[typed_array_loop_start_def, bound_labels_def] >>
  metis_tac[restore_child_labels_disjoint]
QED

Theorem restore_typed_array_parent_read_inventory:
  child = typed_array_loop_start start header body_label exit len_op dst src dsize ssize /\
  out_st = typed_array_loop_finish (compiler_var_name start.cs_next_var 0) header exit after /\
  compile_store_memory_typed cenv (Var (compiler_var_name start.cs_next_var 6)) elem
    (Var (compiler_var_name start.cs_next_var 5)) src_ty child = ((),after) /\
  j < 7 /\ v = compiler_var_name start.cs_next_var j /\
  MEM i (added_insts start out_st) /\ MEM (Var v) i.inst_operands ==>
  MEM i (added_insts start child) \/
  ((j = 5 \/ j = 6) /\ MEM i (added_insts child after)) \/
  (j = 0 /\ MEM i (added_insts after out_st))
Proof
  strip_tac >>
  `ci_mono child after` by metis_tac[cj 1 ci_mono_typed_memory_family, pairTheory.SND] >>
  `child.cs_next_var = start.cs_next_var + 7 /\ child.cs_next_var <= after.cs_next_var /\
    cs_extends child after` by fs[typed_array_loop_start_def, ci_mono_def] >>
  `cs_extends start child /\ cs_extends after out_st` by
    simp[typed_array_loop_start_extends, typed_array_loop_finish_extends] >>
  `cs_extends start after` by metis_tac[cs_extends_trans] >>
  `added_insts start out_st =
    (added_insts start child ++ added_insts child after) ++ added_insts after out_st` by
    metis_tac[compilerInstructionSuffixTheory.added_insts_append] >>
  `!k. k < 7 ==> not_fresh_at child (compiler_var_name start.cs_next_var k)` by
    (fs[not_fresh_at_def, compiler_var_name_def, restore_counter_name_inj] >> decide_tac) >>
  `!k. v = compiler_var_name start.cs_next_var k <=> j = k` by
    simp[compiler_var_name_def, restore_counter_name_inj] >>
  qpat_x_assum `MEM i (added_insts start out_st)` mp_tac >>
  asm_simp_tac bool_ss [MEM_APPEND] >> strip_tac >> simp[]
  >- (drule_then mp_tac restore_typed_child_old_reads >>
      simp[stackPlanTypesTheory.is_label_operand_def] >> metis_tac[DECIDE ``5 < 7 /\ 6 < 7``]) >>
  `not_fresh_at after v` by metis_tac[loweringShapeDefsTheory.not_fresh_at_mono] >>
  `v <> compiler_var_name after.cs_next_var 0` by
    (qpat_assum `not_fresh_at after v`
       (qspec_then `after.cs_next_var` mp_tac o REWRITE_RULE [not_fresh_at_def]) >>
     simp[compiler_var_name_def]) >>
  qpat_x_assum `MEM i (added_insts after (typed_array_loop_finish _ _ _ _))` mp_tac >>
  simp[typed_array_loop_finish_def, typed_array_loop_counter_def, added_insts_def,
       state_insts_def, all_blocks_def, DROP_APPEND, DROP_LENGTH_TOO_LONG,
       DECIDE ``m + n - (m + (n + k)) = 0``] >>
  strip_tac >> gvs[mk_inst_def] >> metis_tac[]
QED

Triviality restore_read_after_block_prefix:
  wf_function fn /\ lookup_block label fn.fn_blocks = SOME prefix_bb /\
  isPREFIX code prefix_bb.bb_instructions /\ MEM i (DROP a code) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i ==>
  lbl = label /\ a <= k
Proof
  strip_tac >>
  qpat_x_assum `MEM i (DROP a code)`
    (strip_assume_tac o REWRITE_RULE [MEM_DROP]) >>
  rename1 `m + a < LENGTH code` >>
  `get_instruction prefix_bb (m + a) = SOME i` by
    (fs[IS_PREFIX_APPEND, get_instruction_def, EL_APPEND_EQN] >> decide_tac) >>
  imp_res_tac venomExecProofsTheory.lookup_block_MEM >>
  imp_res_tac venomExecProofsTheory.lookup_block_label >>
  fs[wf_function_def, get_instruction_def, AllCaseEqs()] >>
  `bb = prefix_bb /\ k = a + m` by metis_tac[fn_inst_ids_distinct_position_unique] >>
  gvs[]
QED

Theorem restore_typed_array_local_prefix_positions:
  child = typed_array_loop_start start header body_label exit len_op dst src dsize ssize /\
  out_st = typed_array_loop_finish (compiler_var_name start.cs_next_var 0) header exit after /\
  compile_store_memory_typed cenv (Var (compiler_var_name start.cs_next_var 6)) elem
    (Var (compiler_var_name start.cs_next_var 5)) src_ty child = ((),after) /\
  (!x. MEM (Var x) [len_op;dst;src] ==> not_fresh_at start x) /\
  0 < j /\ j < 5 /\ v = compiler_var_name start.cs_next_var j /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks out_st)) /\ ^restore_copy_cut fn closing r v start out_st ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  `cs_extends child after` by
    metis_tac[ci_mono_def, cj 1 ci_mono_typed_memory_family, pairTheory.SND] >>
  `cs_extends start child /\ cs_extends after out_st` by
    simp[typed_array_loop_start_extends, typed_array_loop_finish_extends] >>
  `cs_extends child out_st /\ cs_extends start out_st` by metis_tac[cs_extends_trans] >>
  `fn_has_code start
     (typed_array_loop_start start header body_label exit len_op dst src dsize ssize) fn` by
    metis_tac[fn_has_code_mid, cs_extends_refl] >>
  drule_then strip_assume_tac typed_array_loop_prefix_contains >>
  `j < 7` by decide_tac >>
  drule_all_then strip_assume_tac restore_typed_array_prefix_writers >>
  qabbrev_tac `head_code = typed_array_loop_header start.cs_next_id
    start.cs_next_var body_label exit len_op` >>
  qabbrev_tac `addr_code = typed_array_loop_addresses start.cs_next_id
    start.cs_next_var dst src dsize ssize` >>
  `added_insts start child =
      typed_array_loop_entry start.cs_next_id start.cs_next_var header ++
      head_code ++ addr_code` by
    simp[Abbr `head_code`, Abbr `addr_code`, typed_array_loop_start_def, added_insts_def,
         state_insts_def, all_blocks_def, DROP_APPEND, DROP_LENGTH_TOO_LONG,
         DECIDE ``m + n - (m + (n + k)) = 0``] >>
  rename1 `get_instruction writer_bb (if _ then _ else _) = SOME writer` >>
  `MEM writer (added_insts start child)` by
    (Cases_on `j < 3` >> gvs[get_instruction_def, AllCaseEqs(), IS_PREFIX_APPEND,
        EL_APPEND_EQN, MEM_APPEND, Abbr `head_code`, Abbr `addr_code`,
        typed_array_loop_header_def, typed_array_loop_addresses_def] >>
     `j = 1 \/ j = 2 \/ j = 3 \/ j = 4` by decide_tac >> gvs[]) >>
  `MEM writer (added_insts start out_st)` by
    (drule_all_then SUBST1_TAC compilerInstructionSuffixTheory.added_insts_append >> simp[]) >>
  `j <> 0` by decide_tac >>
  `!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\
    get_instruction bb k = SOME i /\ MEM (Var v) i.inst_operands ==>
    lbl = (if j < 3 then header else body_label) /\
    (if j < 3 then j - 1 else j - 3) < k` by
    (rpt gen_tac >> strip_tac >>
     `MEM i (fn_insts fn)` by
       (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_fn_insts, EL_MEM]) >>
     `MEM i (added_insts start out_st)` by metis_tac[] >>
     `MEM i (added_insts start child)` by
       (drule_all restore_typed_array_parent_read_inventory >> simp[] >> decide_tac) >>
     drule_all restore_typed_array_prefix_reads >>
     qpat_assum `Abbrev (head_code = _)`
       (fn th => rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qpat_assum `Abbrev (addr_code = _)`
       (fn th => rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     strip_tac
     >- (`isPREFIX head_code
          <|bb_label := header; bb_instructions := head_code|>.bb_instructions` by simp[] >>
         drule_all_then strip_assume_tac restore_read_after_block_prefix >> fs[] >>
         decide_tac) >>
     drule_all_then strip_assume_tac restore_read_after_block_prefix >> fs[] >> decide_tac) >>
  `MEM v writer.inst_outputs` by fs[] >>
  mp_tac (BETA_RULE (Q.INST [`label` |-> `if j < 3 then header else body_label`,
    `st` |-> `start`, `st'` |-> `out_st`, `w` |-> `if j < 3 then j - 1 else j - 3`]
    restore_copy_block_reads_after_writer)) >>
  impl_tac >- (asm_simp_tac bool_ss [] >> rpt conj_tac >> metis_tac[]) >> simp[]
QED

Triviality restore_position_label_inventory:
  cs_extends st st' /\ run_position st st' lbl k ==>
  lbl = st.cs_current_bb \/ MEM lbl (added_labels st st')
Proof
  strip_tac >> drule_then strip_assume_tac restore_run_blocks_layout >>
  fs[run_position_def] >>
  imp_res_tac venomExecProofsTheory.lookup_block_MEM >>
  imp_res_tac venomExecProofsTheory.lookup_block_label >> fs[MEM_MAP] >> metis_tac[]
QED

Theorem restore_copy_first_writer_positions:
  ^restore_copy_cut fn closing r v st st' /\ cs_extends st st' /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  lookup_block st.cs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb (LENGTH st.cs_current_insts) = SOME writer /\
  MEM v writer.inst_outputs /\ ~MEM (Var v) writer.inst_operands /\
  extend_window_targets writer = [] ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`entry` |-> `st.cs_current_bb`,
    `region` |-> `\l. l = st.cs_current_bb \/ MEM l (added_labels st st')`,
    `w` |-> `LENGTH st.cs_current_insts`, `writer_bb` |-> `bb`]
    restore_copy_region_reads_after_writer)) >>
  impl_tac >- (asm_simp_tac bool_ss [] >> rpt conj_tac
    >- metis_tac[] >- simp[] >- metis_tac[] >>
    rpt gen_tac >> strip_tac >>
    `MEM i (fn_insts fn)` by
      (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_fn_insts, EL_MEM]) >>
    `MEM i (added_insts st st')` by metis_tac[] >>
    `run_position st st' lbl k` by metis_tac[restore_run_position_read] >>
    (conj_tac >- metis_tac[restore_position_label_inventory]) >>
    strip_tac >> fs[run_position_def] >>
    `k <> LENGTH st.cs_current_insts` by (strip_tac >> gvs[]) >> decide_tac) >> simp[]
QED

Theorem restore_typed_array_counter_positions:
  child = typed_array_loop_start start header body_label exit len_op dst src dsize ssize /\
  out_st = typed_array_loop_finish (compiler_var_name start.cs_next_var 0) header exit after /\
  cs_extends child after /\ v = compiler_var_name start.cs_next_var 0 /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks out_st)) /\
  ^restore_copy_cut fn closing r v start out_st ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  `cs_extends start child /\ cs_extends after out_st` by
    simp[typed_array_loop_start_extends, typed_array_loop_finish_extends] >>
  `cs_extends start out_st /\ fn_has_code start
    (typed_array_loop_start start header body_label exit len_op dst src dsize ssize) fn` by
    metis_tac[cs_extends_trans, fn_has_code_mid, cs_extends_refl] >>
  drule_then strip_assume_tac typed_array_loop_prefix_contains >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `start`, `st'` |-> `out_st`,
    `bb` |-> `<|bb_label := start.cs_current_bb; bb_instructions := start.cs_current_insts ++
       typed_array_loop_entry start.cs_next_id start.cs_next_var header|>`,
    `writer` |-> `mk_inst start.cs_next_id ASSIGN [Lit 0w] [v]`]
    restore_copy_first_writer_positions)) >>
  fs[get_instruction_def, EL_APPEND_EQN, typed_array_loop_entry_def, mk_inst_def,
     extend_window_targets_def, get_successors_def, is_terminator_def] >> metis_tac[]
QED

Theorem restore_typed_array_address_positions:
  child = typed_array_loop_start start header body_label exit len_op dst src dsize ssize /\
  out_st = typed_array_loop_finish (compiler_var_name start.cs_next_var 0) header exit after /\
  compile_store_memory_typed cenv (Var (compiler_var_name start.cs_next_var 6)) elem
    (Var (compiler_var_name start.cs_next_var 5)) src_ty child = ((),after) /\
  (!x. MEM (Var x) [len_op;dst;src] ==> not_fresh_at start x) /\
  5 <= j /\ j < 7 /\ v = compiler_var_name start.cs_next_var j /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks out_st)) /\
  ^restore_copy_cut fn closing r v start out_st ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  `cs_extends child after` by metis_tac[ci_mono_def,cj 1 ci_mono_typed_memory_family,pairTheory.SND] >>
  `cs_extends start child /\ cs_extends after out_st` by
    simp[typed_array_loop_start_extends,typed_array_loop_finish_extends] >>
  `cs_extends start out_st /\ cs_extends child out_st /\ fn_has_code child after fn /\
    fn_has_code start (typed_array_loop_start start header body_label exit len_op dst src dsize ssize) fn` by
    metis_tac[cs_extends_trans,fn_has_code_mid,cs_extends_refl] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks after)) /\ exit NOTIN bound_labels after` by
    metis_tac[restore_typed_array_finish_labels] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks child))` by
    (drule_then strip_assume_tac block_labels_cs_extends >> fs[ALL_DISTINCT_APPEND]) >>
  `body_label <> start.cs_current_bb /\ body_label <> header /\
    header IN bound_labels child /\ start.cs_current_bb IN bound_labels child /\
    child.cs_current_bb = body_label /\ LENGTH child.cs_current_insts = 4` by
    gvs[typed_array_loop_start_def, all_blocks_def, MAP_APPEND, MAP_REVERSE,
       ALL_DISTINCT_APPEND, MEM_REVERSE, bound_labels_def, typed_array_loop_addresses_def] >>
  `!l. MEM l (added_labels child after) ==> l NOTIN bound_labels child /\ l IN bound_labels after` by
    metis_tac[restore_child_labels_disjoint] >>
  `added_labels start out_st = added_labels start child ++ added_labels child after ++ added_labels after out_st` by
    metis_tac[peak_added_labels_append, APPEND_ASSOC, cs_extends_trans] >>
  `added_insts start out_st = added_insts start child ++ added_insts child after ++ added_insts after out_st` by
    metis_tac[compilerInstructionSuffixTheory.added_insts_append, APPEND_ASSOC, cs_extends_trans] >>
  `!i. MEM i (added_insts start child) ==> !l. MEM l (extend_window_targets i) ==> MEM l [header;body_label;exit]` by
    (gen_tac >> Q.PAT_X_ASSUM `child = _` SUBST_ALL_TAC >>
     simp[typed_array_loop_start_def, typed_array_loop_entry_def, typed_array_loop_header_def,
       typed_array_loop_addresses_def, added_insts_def, state_insts_def, all_blocks_def,
       DROP_APPEND, DROP_LENGTH_TOO_LONG, DECIDE ``m + n - (m + (n + k)) = 0``] >>
     strip_tac >> gvs[mk_inst_def, extend_window_targets_def, get_successors_def,
       is_terminator_def, venomStateTheory.get_label_def] >> rpt strip_tac >> simp[]) >>
  `!i. MEM i (added_insts start out_st) /\ MEM (Var v) i.inst_operands ==> MEM i (added_insts child after)` by
    (rpt strip_tac >> drule_all_then strip_assume_tac restore_typed_array_parent_read_inventory
     >- (drule_all restore_typed_array_prefix_reads >>
         `j = 5 \/ j = 6` by decide_tac >> pop_assum strip_assume_tac >>
         gvs[typed_array_loop_addresses_def,mk_inst_def,compiler_var_name_def,restore_counter_name_inj] >>
         strip_tac >> gvs[restore_counter_name_inj] >> metis_tac[])
     >> decide_tac) >>
  drule_all_then strip_assume_tac restore_typed_array_prefix_writers >>
  `j <> 0 /\ ~(j < 3)` by decide_tac >>
  fs[] >>
  `^restore_copy_cut fn closing r v start out_st` by (BETA_TAC >> fs[MEM_APPEND] >> metis_tac[]) >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `start`,`st'` |-> `out_st`,`entry` |-> `body_label`,
    `w` |-> `j - 3`, `writer_bb` |-> `bb`, `writer` |-> `i`, `region` |-> `\l. l = body_label \/ MEM l (added_labels child after)`]
    restore_copy_region_reads_after_writer)) >>
  impl_tac >- (conj_tac >- (BETA_TAC >> metis_tac[]) >>
    asm_simp_tac bool_ss [] >> rpt conj_tac
    >- metis_tac[] >- metis_tac[MEM, MEM_APPEND] >>
    rpt gen_tac >> strip_tac >> rename1 `get_instruction _ k = SOME ins` >>
    `MEM ins (fn_insts fn)` by
      (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_fn_insts,EL_MEM]) >>
    `MEM ins (added_insts child after)` by
      (fs[MEM_APPEND] >> metis_tac[restore_typed_array_latch_targets, MEM]) >>
    `run_position child after lbl k` by metis_tac[restore_run_position_read] >>
    (conj_tac >- metis_tac[restore_position_label_inventory]) >>
    strip_tac >>
    `4 <= k` by metis_tac[run_position_def] >> decide_tac) >> simp[]
QED

Theorem restore_typed_array_latch_instance:
  child = typed_array_loop_start start header body_label exit len_op dst src dsize ssize /\
  out_st = typed_array_loop_finish (compiler_var_name start.cs_next_var 0) header exit after /\
  compile_store_memory_typed cenv (Var (compiler_var_name start.cs_next_var 6))
    elem (Var (compiler_var_name start.cs_next_var 5)) src_ty child = ((),after) /\
  (!x. MEM (Var x) [len_op;dst;src] ==> not_fresh_at start x) /\
  v = compiler_var_name after.cs_next_var 0 /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ^restore_copy_cut fn closing r v start out_st ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  `ci_mono child after` by metis_tac[cj 1 ci_mono_typed_memory_family, pairTheory.SND] >>
  `child.cs_next_var = start.cs_next_var + 7 /\ child.cs_next_var <= after.cs_next_var /\
    cs_extends child after` by fs[typed_array_loop_start_def, ci_mono_def] >>
  `~not_fresh_at child v /\ ~not_fresh_at after v` by
    (simp[not_fresh_at_def, compiler_var_name_def] >>
     metis_tac[LESS_EQ_REFL]) >>
  `not_fresh_at after (compiler_var_name start.cs_next_var 0)` by
    (fs[not_fresh_at_def, compiler_var_name_def, restore_counter_name_inj] >> decide_tac) >>
  `cs_extends start child` by simp[typed_array_loop_start_extends] >>
  `!i. MEM i (added_insts start child) ==> ~MEM (Var v) i.inst_operands` by
    (mp_tac restore_typed_array_prefix_fence >> asm_rewrite_tac[] >> metis_tac[]) >>
  `not_fresh_at child (compiler_var_name start.cs_next_var 5) /\
    not_fresh_at child (compiler_var_name start.cs_next_var 6)` by
    (fs[not_fresh_at_def, compiler_var_name_def, restore_counter_name_inj] >> decide_tac) >>
  `!i. MEM i (added_insts child after) ==> ~MEM (Var v) i.inst_operands` by
    (gen_tac >> strip_tac >> strip_tac >>
     drule_then (mp_tac o Q.INST [`i` |-> `i`, `v` |-> `v`]) restore_typed_child_read_age >>
     fs[stackPlanTypesTheory.is_label_operand_def] >> metis_tac[]) >>
  `cs_extends start after` by metis_tac[cs_extends_trans] >>
  `!i. MEM i (added_insts start after) ==> ~MEM (Var v) i.inst_operands` by
    (drule_all_then SUBST1_TAC compilerInstructionSuffixTheory.added_insts_append >>
     simp[MEM_APPEND] >> metis_tac[]) >>
  irule (BETA_RULE restore_typed_array_latch_positions) >>
  asm_simp_tac bool_ss [] >>
  qexistsl_tac [`after`,`compiler_var_name start.cs_next_var 0`,`exit`,`header`,`start`] >>
  gvs[] >> rpt strip_tac >> metis_tac[]
QED

Triviality restore_dynarray_prefix_fence:
  prefix = dyn_copy_prefix_state st dst src cap /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\ ~not_fresh_at prefix v ==>
  cs_extends st prefix /\ added_labels st prefix = [] /\
  (!i. MEM i (added_insts st prefix) ==>
    ~MEM (Var v) i.inst_operands /\ extend_window_targets i = [])
Proof
  strip_tac >>
  `st.cs_next_var <= prefix.cs_next_var` by simp[] >>
  `dst <> Var v /\ src <> Var v` by metis_tac[loweringShapeDefsTheory.not_fresh_at_mono] >>
  `!j. j < 5 ==> compiler_var_name st.cs_next_var j <> v` by
    (rpt strip_tac >> gvs[not_fresh_at_def, compiler_var_name_def] >> decide_tac) >>
  qpat_x_assum `prefix = _` SUBST_ALL_TAC >>
  conj_tac >- (simp_tac bool_ss [cs_extends_def] >> qexists_tac `[]` >>
    simp[IS_PREFIX_APPEND]) >>
  conj_tac >- simp[added_labels_def, all_blocks_def, MAP_APPEND, DROP_LENGTH_TOO_LONG] >>
  simp[added_insts_def, state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND] >>
  PURE_REWRITE_TAC [APPEND_ASSOC, GSYM LENGTH_APPEND, DROP_LENGTH_APPEND] >>
  simp[dynCopyCodeTheory.dyn_copy_prefix_insts_def, compiler_var_names_five, mk_inst_def,
    extend_window_targets_def, get_successors_def, is_terminator_def] >>
  qpat_assum `!j. j < 5 ==> _`
    (fn age => map_every (fn q => qspec_then q
      (assume_tac o SIMP_RULE (srw_ss()) [compiler_var_name_def]) age)
      [`0`,`1`,`2`,`3`,`4`]) >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem restore_typed_dynarray_child_instance:
  ~(type_memory_bytes cenv elem = type_memory_bytes cenv src_ty /\ elem = src_ty) /\
  compile_copy_dynarray_typed cenv dst elem cap src src_ty st = ((),st') /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\ ^restore_copy_cut fn closing r v st st' ==>
  ?child after.
    compile_store_memory_typed cenv (Var (compiler_var_name st.cs_next_var 11)) elem
      (Var (compiler_var_name st.cs_next_var 10)) src_ty child = ((),after) /\
    child.cs_next_var = st.cs_next_var + 12 /\ st'.cs_next_var = after.cs_next_var + 1 /\
    not_fresh_at child (compiler_var_name st.cs_next_var 11) /\
    not_fresh_at child (compiler_var_name st.cs_next_var 10) /\
    (~not_fresh_at child v /\ not_fresh_at after v ==>
     ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks after)) /\ ^restore_copy_cut fn closing r v child after)
Proof
  BETA_TAC >> strip_tac >>
  qspecl_then [`cenv`,`dst`,`elem`,`cap`,`src`,`src_ty`,`st`] mp_tac
    compile_copy_dynarray_loop_result >> asm_simp_tac bool_ss [LET_THM, pairTheory.PAIR_EQ] >>
  impl_tac >- metis_tac[] >>
  qabbrev_tac `child = dynarray_copy_start cenv dst elem cap src src_ty st` >>
  Cases_on `compile_store_memory_typed cenv (Var (compiler_var_name st.cs_next_var 11))
    elem (Var (compiler_var_name st.cs_next_var 10)) src_ty child` >>
  rename1 `_ = (u,after)` >> Cases_on `u` >> simp[] >> strip_tac >>
  `child.cs_next_var = st.cs_next_var + 12` by
    simp[Abbr `child`, dynarray_copy_start_def, typed_array_loop_start_def] >>
  `!j. j < 12 ==> not_fresh_at child (compiler_var_name st.cs_next_var j)` by
    (simp[not_fresh_at_def, compiler_var_name_def] >> decide_tac) >>
  qpat_assum `!j. j < 12 ==> _`
    (fn age => map_every (fn q => qspec_then q
      (assume_tac o SIMP_RULE (srw_ss()) []) age) [`5`,`10`,`11`]) >>
  qexistsl_tac [`child`,`after`] >> asm_simp_tac bool_ss [] >>
  conj_tac >- simp[dynarray_copy_finish_def, typed_array_loop_finish_def] >>
  disch_then strip_assume_tac >>
  qabbrev_tac `prefix = dyn_copy_prefix_state st dst src cap` >>
  `prefix.cs_next_var = st.cs_next_var + 5` by simp[Abbr `prefix`] >>
  `!j. j < 5 ==> not_fresh_at prefix (compiler_var_name st.cs_next_var j)` by
    (simp[not_fresh_at_def, compiler_var_name_def] >> decide_tac) >>
  `~not_fresh_at prefix v` by
    metis_tac[loweringShapeDefsTheory.not_fresh_at_mono, DECIDE ``n + 5 <= n + 12``] >>
  `cs_extends child after` by
    metis_tac[ci_mono_def, cj 1 ci_mono_typed_memory_family, pairTheory.SND] >>
  `cs_extends prefix child /\ cs_extends after st'` by
    simp[Abbr `child`, Abbr `prefix`, dynarray_copy_start_def, dynarray_copy_finish_def,
      typed_array_loop_start_extends, typed_array_loop_finish_extends] >>
  `cs_extends prefix st'` by metis_tac[cs_extends_trans] >>
  `prefix = dyn_copy_prefix_state st dst src cap` by simp[Abbr `prefix`] >>
  drule_all_then strip_assume_tac restore_dynarray_prefix_fence >>
  `^restore_copy_cut fn closing r v prefix st'` by
    (mp_tac (BETA_RULE (Q.INST [`prefix` |-> `prefix`] restore_copy_cut_drop_plain_prefix)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> BETA_TAC >> simp_tac bool_ss []) >>
  mp_tac (BETA_RULE (Q.INST [`start` |-> `prefix`, `out_st` |-> `st'`,
    `header` |-> `fresh_label_output "typed_dyn_cond" st.cs_next_label`,
    `body_label` |-> `fresh_label_output "typed_dyn_body" (st.cs_next_label + 1)`,
    `exit` |-> `fresh_label_output "typed_dyn_exit" (st.cs_next_label + 2)`,
    `counter` |-> `compiler_var_name st.cs_next_var 5`,
    `len_op` |-> `Var (compiler_var_name st.cs_next_var 0)`,
    `dst` |-> `Var (compiler_var_name st.cs_next_var 4)`,
    `src` |-> `Var (compiler_var_name st.cs_next_var 3)`,
    `dsize` |-> `type_memory_bytes cenv elem`, `ssize` |-> `type_memory_bytes cenv src_ty`]
    restore_typed_array_recursive_child_cut)) >>
  impl_tac
  >- (conj_tac >- simp[Abbr `child`, Abbr `prefix`, dynarray_copy_start_def] >>
      conj_tac >- simp[dynarray_copy_finish_def] >>
      FULL_SIMP_TAC bool_ss [] >> simp[] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem restore_widened_latch_excludes_child_input:
  emit_op ADD [dst_data;dst_off] before_copy = (Var v,st) /\
  not_fresh_at before_copy counter /\ st.cs_next_var <= latch.cs_next_var /\
  end_slot_loop (counter,header,exit) latch = ((),st') ==>
  !i. MEM i (added_insts latch st') ==> ~MEM (Var v) i.inst_operands
Proof
  strip_tac >>
  `v = STRING #"%" (toString before_copy.cs_next_var) /\
    st.cs_next_var = SUC before_copy.cs_next_var` by
    (qpat_x_assum `emit_op ADD _ _ = _` mp_tac >>
     simp[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       fresh_var_def, fresh_id_def, emit_def] >> strip_tac >> gvs[]) >>
  `v <> counter` by
    (strip_tac >> gvs[not_fresh_at_def, restore_counter_name_inj]) >>
  `v <> STRING #"%" (toString latch.cs_next_var)` by
    (strip_tac >> gvs[restore_counter_name_inj] >> decide_tac) >>
  mp_tac (Q.INST [`v` |-> `v`, `counter` |-> `counter`, `header` |-> `header`,
    `exit` |-> `exit`, `latch` |-> `latch`, `st'` |-> `st'`]
    restore_slot_latch_excludes_name) >> asm_rewrite_tac[]
QED

Theorem restore_slot_latch_avoids_child_labels:
  begin_slot_loop prefix count_op before_loop = ((counter,header,exit),body_st) /\
  body_st.cs_next_label <= st.cs_next_label /\ peak_copy_step st latch /\
  end_slot_loop (counter,header,exit) latch = ((),st') ==>
  !i. MEM i (added_insts latch st') ==>
    !lbl. MEM lbl (extend_window_targets i) ==> ~MEM lbl (added_labels st latch)
Proof
  strip_tac >>
  `header NOTIN compiler_labels_future st.cs_next_label` by
    (qpat_x_assum `begin_slot_loop _ _ _ = _` mp_tac >>
     simp[begin_slot_loop_def, emit_op_def, emit_inst_def, fresh_label_def,
       fresh_var_def, fresh_id_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_def, new_block_def] >>
     strip_tac >> gvs[fresh_label_output_in_future] >> decide_tac) >>
  `~MEM header (added_labels st latch)` by
    (fs[peak_copy_step_def, peak_emit_step_def, EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `end_slot_loop _ _ = _` mp_tac >>
  simp[end_slot_loop_def, emit_op_def, emit_inst_def, fresh_var_def, fresh_id_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def,
       emit_def, new_block_def, added_insts_def, state_insts_def,
       all_blocks_def, mk_inst_def, DROP_LENGTH_APPEND] >>
  strip_tac >> gvs[DROP_APPEND, DROP_LENGTH_TOO_LONG] >>
  `!m n k:num. m + n - (m + (n + k)) = 0` by decide_tac >>
  pop_assum (fn th => simp[th]) >>
  rpt strip_tac >> gvs[extend_window_targets_def, get_successors_def,
    is_terminator_def, venomStateTheory.get_label_def]
QED

Theorem restore_slot_age_only_reads:
  (!cenv src dst ty tr st st' i v.
    compile_store_slots cenv src dst ty tr st = ((),st') /\
    (!x. MEM (Var x) [src;dst] ==> not_fresh_at st x) /\
    MEM i (added_insts st st') /\ MEM (Var v) i.inst_operands ==>
    not_fresh_at st' v /\ (not_fresh_at st v ==> MEM (Var v) [src;dst])) /\
  (!cenv src dst members mo so tr st st' i v.
    compile_store_slots_members cenv src dst members mo so tr st = ((),st') /\
    (!x. MEM (Var x) [src;dst] ==> not_fresh_at st x) /\
    MEM i (added_insts st st') /\ MEM (Var v) i.inst_operands ==>
    not_fresh_at st' v /\ (not_fresh_at st v ==> MEM (Var v) [src;dst])) /\
  (!cenv src dst elem cnt tr st st' i v.
    compile_copy_elements_to_slots cenv src dst elem cnt tr st = ((),st') /\
    (!x. MEM (Var x) [src;dst;cnt] ==> not_fresh_at st x) /\
    MEM i (added_insts st st') /\ MEM (Var v) i.inst_operands ==>
    not_fresh_at st' v /\ (not_fresh_at st v ==> MEM (Var v) [src;dst;cnt]))
Proof
  rpt conj_tac >> rpt gen_tac >> strip_tac >>
  qpat_assum `_ st = ((),st')` (fn run =>
    let val (head,args) = strip_comb (rator (lhs (concl run)))
        val rule = List.find (can (find_term (same_const head)) o concl) (CONJUNCTS restore_slot_copy_read_family) |> valOf
        val operands = if same_const head ``compile_copy_elements_to_slots`` then ``[src:operand;dst;cnt]`` else ``[src:operand;dst]``
        val scope = SIMP_RULE bool_ss [] (restore_read_normalize (SPECL (args @ [operands]) rule))
    in mp_tac (Q.SPECL [`st`,`st'`] (Q.INST [`VP` |-> `K T`] scope)) >>
       mp_tac (Q.SPECL [`st`,`st'`] (Q.INST [`VP` |-> `\x. x <> v`] scope)) end) >>
  simp[shape_fresh_names_def] >> metis_tac[]
QED

Theorem restore_slot_prefix_emit:
  emit_op opc ops st = (op,mid) /\ ~is_terminator opc /\
  (!x. MEM (Var x) ops ==> not_fresh_at st x) /\ cs_extends mid st' /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ^restore_copy_cut fn closing r v st st' ==>
  (!x. op = Var x ==> not_fresh_at mid x) /\ st.cs_next_var <= mid.cs_next_var /\
  (not_fresh_at mid v ==> inl_restore_redefined_before_use fn closing r {v}) /\
  (~not_fresh_at mid v ==> ^restore_copy_cut fn closing r v mid st')
Proof
  BETA_TAC >> strip_tac >> drule_then strip_assume_tac loweringShapeRulesTheory.emit_op_facts >>
  drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_op >>
  `cs_extends st mid /\ cs_extends st st'` by metis_tac[ci_mono_def,cs_extends_trans] >>
  `added_labels st mid = []` by simp[added_labels_def,all_blocks_def,DROP_LENGTH_TOO_LONG] >>
  `q = out` by gvs[] >>
  simp[] >> conj_tac
  >- (strip_tac >>
      `v = out` by
        (qpat_x_assum `~not_fresh_at st v` mp_tac >>
         qpat_x_assum `~not_fresh_at st out` mp_tac >>
         fs[not_fresh_at_def] >> metis_tac[DECIDE ``m <= n /\ ~(m + 1 <= n) ==> n = m``]) >>
      `fn_has_code mid st' fn` by metis_tac[fn_has_code_mid,cs_extends_refl] >>
      mp_tac (Q.SPECL [`mid`,`st'`,`fn`] fn_has_code_start) >> simp_tac bool_ss [] >>
      impl_tac >- metis_tac[] >> strip_tac >>
      `~MEM (Var v) ops` by metis_tac[] >>
      `extend_window_targets (mk_inst st.cs_next_id opc ops [out]) = []` by
        (irule inl_restore_nonterm_targets >> simp[mk_inst_def]) >>
      mp_tac (BETA_RULE (Q.INST [`writer_bb` |-> `bb`,`writer` |-> `mk_inst st.cs_next_id opc ops [out]`] restore_copy_first_writer_positions)) >>
      asm_simp_tac bool_ss [] >>
      fs[IS_PREFIX_APPEND,get_instruction_def,EL_APPEND_EQN,mk_inst_def] >> metis_tac[]) >>
  strip_tac >> mp_tac (BETA_RULE (Q.INST [`prefix` |-> `mid`] restore_copy_cut_drop_plain_prefix)) >>
  impl_tac >- (asm_simp_tac bool_ss [mk_inst_def] >> rpt conj_tac
    >- metis_tac[] >> rpt strip_tac >> gvs[] >>
    irule inl_restore_nonterm_targets >> simp[]) >> simp[] >> metis_tac[]
QED

Theorem restore_slot_prefix_offset:
  compile_lit_byte_offset base_op off st = (op,mid) /\
  (!x. base_op = Var x ==> not_fresh_at st x) /\ cs_extends mid st' /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ^restore_copy_cut fn closing r v st st' ==>
  (!x. op = Var x ==> not_fresh_at mid x) /\ st.cs_next_var <= mid.cs_next_var /\
  (not_fresh_at mid v ==> inl_restore_redefined_before_use fn closing r {v}) /\
  (~not_fresh_at mid v ==> ^restore_copy_cut fn closing r v mid st')
Proof
  BETA_TAC >> strip_tac >> Cases_on `off = 0`
  >- (gvs[compile_lit_byte_offset_def,comp_return_def] >> metis_tac[]) >>
  Cases_on `base_op` >> fs[compile_lit_byte_offset_def,comp_return_def]
  >- (gvs[] >> metis_tac[]) >>
  qpat_assum `emit_op ADD _ st = _` (fn th =>
    mp_tac (BETA_RULE (INST [``opc:opcode`` |-> ``ADD``, ``ops:operand list`` |-> rand (rator (lhs (concl th)))] restore_slot_prefix_emit))) >>
  simp[is_terminator_def] >> metis_tac[]
QED

Triviality restore_slot_intermediate_distinct:
  cs_extends mid st' /\ ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) ==>
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks mid))
Proof
  strip_tac >> drule_then strip_assume_tac block_labels_cs_extends >> fs[ALL_DISTINCT_APPEND]
QED

val restore_slot_position_action = ``
  \(m:unit compiler) args. !st st' fn closing r v.
    m st = ((),st') /\ (!x. MEM (Var x) args ==> not_fresh_at st x) /\
    MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
    ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\
    ^restore_copy_cut fn closing r v st st' ==> inl_restore_redefined_before_use fn closing r {v}
``;

Theorem restore_slot_members_step_positions:
  (!p q. ^restore_slot_position_action (compile_store_slots cenv p q ty tr) [p;q]) /\
  ^restore_slot_position_action (compile_store_slots_members cenv src dst rest (mo+sz) (so+sz DIV 32) tr) [src;dst] ==>
  ^restore_slot_position_action (compile_store_slots_members cenv src dst ((ty,sz)::rest) mo so tr) [src;dst]
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_store_slots_members _ _ _ _ _ _ _ _ = _` mp_tac >>
  PURE_ONCE_REWRITE_TAC [compile_store_slots_def] >>
  simp_tac bool_ss [comp_bind_def,comp_ignore_bind_def,LET_THM] >> rpt (pairarg_tac >> fs[]) >> strip_tac >>
  rename1 `compile_lit_byte_offset src mo st = (p,a)` >>
  rename1 `compile_lit_byte_offset dst so a = (q,b)` >>
  rename1 `compile_store_slots cenv p q ty tr b = ((),c)` >>
  `ci_mono st a /\ ci_mono a b /\ ci_mono b c /\ ci_mono c st'` by
    metis_tac[ci_mono_compile_lit_byte_offset,ci_mono_compile_store_slots,pairTheory.SND] >>
  `cs_extends st a /\ cs_extends a b /\ cs_extends b c /\ cs_extends c st' /\
    cs_extends a st' /\ cs_extends b st' /\ st.cs_next_var <= b.cs_next_var` by
    metis_tac[ci_mono_def,cs_extends_trans,LESS_EQ_TRANS] >>
  mp_tac (BETA_RULE (Q.INST [`base_op` |-> `src`,`off` |-> `mo`,`op` |-> `p`,`mid` |-> `a`] restore_slot_prefix_offset)) >>
  impl_tac >- (simp_tac bool_ss [] >> rpt conj_tac >> metis_tac[MEM]) >> strip_tac >>
  Cases_on `not_fresh_at a v` >- metis_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `a`,`base_op` |-> `dst`,`off` |-> `so`,`op` |-> `q`,`mid` |-> `b`] restore_slot_prefix_offset)) >>
  impl_tac >- (simp_tac bool_ss [] >> rpt conj_tac >> metis_tac[MEM,not_fresh_at_mono]) >> strip_tac >>
  Cases_on `not_fresh_at b v` >- metis_tac[] >>
  `(!x. MEM (Var x) [p;q] ==> not_fresh_at b x) /\
    (!x. MEM (Var x) [src;dst] ==> not_fresh_at c x)` by
    metis_tac[ci_mono_def,not_fresh_at_mono,LESS_EQ_TRANS,MEM] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks c))` by metis_tac[restore_slot_intermediate_distinct] >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `b`,`mid` |-> `c`] restore_copy_cut_split_scoped)) >>
  impl_tac >- (simp_tac bool_ss [] >> rpt conj_tac >> metis_tac[restore_slot_copy_targets]) >> strip_tac >>
  Cases_on `not_fresh_at c v`
  >- (`!i. MEM i (added_insts c st') ==> ~MEM (Var v) i.inst_operands` by
        (rpt strip_tac >> drule_all_then strip_assume_tac (cj 2 restore_slot_age_only_reads) >> metis_tac[MEM,not_fresh_at_mono]) >>
      qpat_x_assum `not_fresh_at c v /\ _ ==> _` mp_tac >> asm_simp_tac bool_ss [] >> strip_tac >>
      qpat_x_assum `!p q st st' fn closing r v. _`
        (qspecl_then [`p`,`q`,`b`,`c`,`fn`,`closing`,`r`,`v`] mp_tac) >>
      asm_simp_tac bool_ss [] >> impl_tac >-
        (conj_tac >- (qpat_assum `!x. MEM (Var x) [p;q] ==> _` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
         first_assum ACCEPT_TAC) >> simp[]) >>
  `!i. MEM i (added_insts b c) ==> ~MEM (Var v) i.inst_operands` by
    metis_tac[cj 1 restore_slot_age_only_reads] >>
  qpat_x_assum `~not_fresh_at c v /\ _ ==> _` mp_tac >> asm_simp_tac bool_ss [] >> strip_tac >>
  qpat_x_assum `!st st' fn closing r v. _`
    (qspecl_then [`c`,`st'`,`fn`,`closing`,`r`,`v`] mp_tac) >>
  asm_simp_tac bool_ss [] >> impl_tac >-
    (conj_tac >- (qpat_assum `!x. MEM (Var x) [src;dst] ==> not_fresh_at c x` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
     first_assum ACCEPT_TAC) >> simp[]
QED

Theorem restore_slot_dynamic_positions:
  (!p q cnt. ^restore_slot_position_action (compile_copy_elements_to_slots cenv p q elem cnt tr) [p;q;cnt]) ==>
  ^restore_slot_position_action
    (do len_op <- emit_op MLOAD [src];
        p <- emit_op ADD [src;Lit 32w]; q <- emit_op ADD [dst;Lit 1w];
        compile_copy_elements_to_slots cenv p q elem len_op tr;
        emit_void (if tr then TSTORE else SSTORE) [dst;len_op]
     od) [src;dst]
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `_ st = ((),st')` mp_tac >>
  simp_tac bool_ss [comp_bind_def,comp_ignore_bind_def,LET_THM] >> rpt (pairarg_tac >> fs[]) >> strip_tac >>
  rename1 `emit_op MLOAD [src] st = (len_op,a)` >>
  rename1 `emit_op ADD [src;Lit 32w] a = (p,b)` >>
  rename1 `emit_op ADD [dst;Lit 1w] b = (q,c)` >>
  rename1 `compile_copy_elements_to_slots cenv p q elem len_op tr c = ((),d)` >>
  `ci_mono st a /\ ci_mono a b /\ ci_mono b c /\ ci_mono c d /\ ci_mono d st'` by
    metis_tac[ci_mono_emit_op,ci_mono_emit_void,cj 3 ci_mono_compile_store_slots,pairTheory.SND] >>
  `cs_extends a st' /\ cs_extends b st' /\ cs_extends c st' /\ cs_extends c d /\ cs_extends d st' /\
    st.cs_next_var <= a.cs_next_var /\ a.cs_next_var <= b.cs_next_var /\ b.cs_next_var <= c.cs_next_var` by
    metis_tac[ci_mono_def,cs_extends_trans] >>
  mp_tac (BETA_RULE (Q.INST [`opc` |-> `MLOAD`,`ops` |-> `[src]`,`op` |-> `len_op`,`mid` |-> `a`] restore_slot_prefix_emit)) >>
  impl_tac >- (simp_tac bool_ss [] >> rpt conj_tac >> metis_tac[MEM,is_terminator_def]) >> strip_tac >>
  Cases_on `not_fresh_at a v` >- metis_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `a`,`opc` |-> `ADD`,`ops` |-> `[src;Lit 32w]`,`op` |-> `p`,`mid` |-> `b`] restore_slot_prefix_emit)) >>
  impl_tac >- (simp[is_terminator_def] >> rpt conj_tac >> metis_tac[MEM,not_fresh_at_mono]) >> strip_tac >>
  Cases_on `not_fresh_at b v` >- metis_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `b`,`opc` |-> `ADD`,`ops` |-> `[dst;Lit 1w]`,`op` |-> `q`,`mid` |-> `c`] restore_slot_prefix_emit)) >>
  impl_tac >- (simp[is_terminator_def] >> rpt conj_tac >> metis_tac[MEM,not_fresh_at_mono,LESS_EQ_TRANS]) >> strip_tac >>
  Cases_on `not_fresh_at c v` >- metis_tac[] >>
  qpat_x_assum `~not_fresh_at c v ==> _` mp_tac >> asm_simp_tac bool_ss [] >> strip_tac >>
  `(!x. MEM (Var x) [p;q;len_op] ==> not_fresh_at c x) /\ dst <> Var v /\ len_op <> Var v` by
    metis_tac[MEM,not_fresh_at_mono,LESS_EQ_TRANS] >>
  `st'.cs_next_var = d.cs_next_var` by gvs[loweringShapeRulesTheory.emit_void_eq] >>
  `not_fresh_at d v` by fs[not_fresh_at_def] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks d))` by metis_tac[restore_slot_intermediate_distinct] >>
  drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_void >>
  `extend_window_targets (mk_inst d.cs_next_id (if tr then TSTORE else SSTORE) [dst;len_op] []) = []` by
    (irule inl_restore_nonterm_targets >> Cases_on `tr` >> simp[mk_inst_def,is_terminator_def]) >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `c`,`mid` |-> `d`] restore_copy_cut_split_scoped)) >>
  impl_tac >- (asm_simp_tac bool_ss [] >> rpt conj_tac >> rpt strip_tac >> gvs[] >> metis_tac[cj 3 restore_slot_copy_targets]) >> strip_tac >>
  qpat_x_assum `not_fresh_at d v /\ _ ==> _` mp_tac >>
  impl_tac >- simp[mk_inst_def] >> strip_tac >>
  qpat_x_assum `!p q cnt st st' fn closing r v. _`
    (qspecl_then [`p`,`q`,`len_op`,`c`,`d`,`fn`,`closing`,`r`,`v`] mp_tac) >>
  asm_simp_tac bool_ss [] >> impl_tac >- (conj_tac >-
    (qpat_assum `!x. MEM (Var x) [p;q;len_op] ==> _` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
    first_assum ACCEPT_TAC) >> simp[]
QED

val slot_word_head = ``
  <|bb_label := fresh_label_output "wcopy_cond" st.cs_next_label;
    bb_instructions :=
      [mk_inst (st.cs_next_id+2) EQ [Var (compiler_var_name st.cs_next_var 0);cnt] [compiler_var_name st.cs_next_var 1];
       mk_inst (st.cs_next_id+3) JNZ [Var (compiler_var_name st.cs_next_var 1);
         Label (fresh_label_output "wcopy_exit" (st.cs_next_label+2));
         Label (fresh_label_output "wcopy_body" (st.cs_next_label+1))] []]|>``;
val slot_word_body = ``
  <|bb_label := fresh_label_output "wcopy_body" (st.cs_next_label+1);
    bb_instructions :=
      [mk_inst (st.cs_next_id+4) MUL [Var (compiler_var_name st.cs_next_var 0);Lit 32w] [compiler_var_name st.cs_next_var 2];
       mk_inst (st.cs_next_id+5) ADD [src;Var (compiler_var_name st.cs_next_var 2)] [compiler_var_name st.cs_next_var 3];
       mk_inst (st.cs_next_id+6) MLOAD [Var (compiler_var_name st.cs_next_var 3)] [compiler_var_name st.cs_next_var 4];
       mk_inst (st.cs_next_id+7) ADD [dst;Var (compiler_var_name st.cs_next_var 0)] [compiler_var_name st.cs_next_var 5];
       mk_inst (st.cs_next_id+8) (if tr then TSTORE else SSTORE)
         [Var (compiler_var_name st.cs_next_var 5);Var (compiler_var_name st.cs_next_var 4)] [];
       mk_inst (st.cs_next_id+9) ADD [Var (compiler_var_name st.cs_next_var 0);Lit 1w] [compiler_var_name st.cs_next_var 6];
       mk_inst (st.cs_next_id+10) ASSIGN [Var (compiler_var_name st.cs_next_var 6)] [compiler_var_name st.cs_next_var 0];
       mk_inst (st.cs_next_id+11) JMP [Label (fresh_label_output "wcopy_cond" st.cs_next_label)] []]|>``;
val slot_word_entry = ``<|bb_label := st.cs_current_bb;
    bb_instructions := st.cs_current_insts ++ typed_array_loop_entry st.cs_next_id st.cs_next_var
      (fresh_label_output "wcopy_cond" st.cs_next_label)|>``;

Theorem restore_slot_word_loop_blocks:
  compile_word_copy_loop_op src dst cnt LocMemory (if tr then LocTransient else LocStorage) F st = (out,st') ==>
  st'.cs_blocks = [^slot_word_body;^slot_word_head;^slot_word_entry] ++ st.cs_blocks /\
  st'.cs_current_bb = fresh_label_output "wcopy_exit" (st.cs_next_label+2) /\
  st'.cs_current_insts = [] /\ st'.cs_next_var = st.cs_next_var+7
Proof
  Cases_on `tr` >> simp[compile_word_copy_loop_op_def,compile_word_copy_loop_base_def,
    word_scale_def,compile_ptr_load_def,compile_ptr_store_def,LET_THM,
    emit_op_def,emit_inst_def,emit_void_def,emit_def,new_block_def,fresh_label_def,fresh_id_def,fresh_var_def,
    comp_bind_def,comp_ignore_bind_def,comp_return_def,compiler_var_name_def,typed_array_loop_entry_def] >>
  strip_tac >> gvs[compile_state_accessors,compile_state_accfupds,ADD_CLAUSES] >>
  simp[GSYM APPEND_ASSOC]
QED

Theorem restore_slot_word_loop_positions:
  ^restore_slot_position_action (do compile_word_copy_loop_op src dst cnt LocMemory
    (if tr then LocTransient else LocStorage) F; return () od) [src;dst;cnt]
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `_ st = ((),st')` mp_tac >> simp_tac bool_ss [comp_ignore_bind_def,comp_bind_def,comp_return_def,LET_THM] >>
  pairarg_tac >> fs[] >> strip_tac >> gvs[] >>
  rename1 `compile_word_copy_loop_op _ _ _ _ _ _ st = (out,st')` >>
  drule_then strip_assume_tac restore_slot_word_loop_blocks >>
  `cs_extends st st'` by metis_tac[ci_mono_compile_word_copy_loop_op,ci_mono_def,pairTheory.SND] >>
  `?j. j < 7 /\ v = compiler_var_name st.cs_next_var j` by
    (fs[not_fresh_at_def,compiler_var_name_def] >> rename1 `st.cs_next_var <= n` >>
     `n < st.cs_next_var + 7` by metis_tac[NOT_LESS] >> qexists_tac `n - st.cs_next_var` >> simp[]) >>
  `src <> Var v /\ dst <> Var v /\ cnt <> Var v` by metis_tac[MEM] >>
  qabbrev_tac `head_bb = ^slot_word_head` >> qabbrev_tac `body_bb = ^slot_word_body` >>
  qabbrev_tac `entry_bb = ^slot_word_entry` >>
  `emitted_blocks st st' = [body_bb;head_bb;entry_bb]` by simp[emitted_blocks_def,TAKE_APPEND,TAKE_LENGTH_TOO_LONG] >>
  `lookup_block head_bb.bb_label fn.fn_blocks = SOME head_bb /\
    lookup_block body_bb.bb_label fn.fn_blocks = SOME body_bb /\
    lookup_block entry_bb.bb_label fn.fn_blocks = SOME entry_bb` by fs[fn_has_code_def] >>
  Cases_on `j = 0`
  >- (mp_tac (BETA_RULE (Q.INST [`bb` |-> `entry_bb`, `writer` |-> `mk_inst st.cs_next_id ASSIGN [Lit 0w] [v]`]
        restore_copy_first_writer_positions)) >>
      asm_simp_tac bool_ss [] >> fs[Abbr `entry_bb`,typed_array_loop_entry_def,get_instruction_def,EL_APPEND_EQN,
        mk_inst_def,extend_window_targets_def] >> metis_tac[]) >>
  qabbrev_tac `bb = if j = 1 then head_bb else body_bb` >>
  qabbrev_tac `w = if j = 1 then 0 else if j = 6 then 5 else j - 2` >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by (Cases_on `j = 1` >> simp[Abbr `bb`]) >>
  `?writer. get_instruction bb w = SOME writer /\ MEM v writer.inst_outputs` by
    (`j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6` by decide_tac >>
     gvs[Abbr `bb`,Abbr `w`,Abbr `head_bb`,Abbr `body_bb`,get_instruction_def,mk_inst_def]) >>
  `added_insts st st' = typed_array_loop_entry st.cs_next_id st.cs_next_var
     (fresh_label_output "wcopy_cond" st.cs_next_label) ++ head_bb.bb_instructions ++ body_bb.bb_instructions` by
    simp[Abbr `entry_bb`,added_insts_def,state_insts_def,all_blocks_def,FLAT_APPEND,DROP_APPEND,DROP_LENGTH_TOO_LONG,
      DECIDE ``m + n - (m + (n + k)) = 0``,DECIDE ``a+b-(a+(c+(b+d)))=0``] >>
  `!i. MEM i (added_insts st st') /\ MEM (Var v) i.inst_operands ==> MEM i (DROP (SUC w) bb.bb_instructions)` by
    (qpat_assum `added_insts st st' = _` (fn th => rewrite_tac[th]) >>
     simp_tac (srw_ss()) [Abbr `bb`,Abbr `w`,Abbr `head_bb`,Abbr `body_bb`,typed_array_loop_entry_def] >>
     qpat_assum `v = _` (fn th => rewrite_tac[th]) >>
     qpat_assum `src <> Var v` mp_tac >> qpat_assum `dst <> Var v` mp_tac >>
     qpat_assum `cnt <> Var v` mp_tac >> qpat_assum `v = _` (fn th => rewrite_tac[th]) >>
     `j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6` by decide_tac >>
     pop_assum mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     strip_tac >> rw[] >> gvs[mk_inst_def,compiler_var_name_def,restore_counter_name_inj]) >>
  `MEM writer (added_insts st st')` by
    (Cases_on `j = 1` >> fs[Abbr `bb`,get_instruction_def,AllCaseEqs(),MEM_APPEND] >> metis_tac[EL_MEM]) >>
  mp_tac (BETA_RULE (Q.INST [`label` |-> `bb.bb_label`,`writer_bb` |-> `bb`,
    `writer` |-> `writer`,`w` |-> `w`] restore_copy_block_reads_after_writer)) >>
  impl_tac >- (asm_simp_tac bool_ss [] >> conj_tac >- metis_tac[] >>
    rpt gen_tac >> strip_tac >> rename1 `get_instruction read_bb k = SOME read_i` >>
    `MEM read_i (fn_insts fn)` by (fs[get_instruction_def,AllCaseEqs()] >> metis_tac[lookup_block_fn_insts,EL_MEM]) >>
    `MEM read_i (DROP (SUC w) bb.bb_instructions)` by metis_tac[] >>
    `isPREFIX bb.bb_instructions bb.bb_instructions` by simp[] >>
    `lbl = bb.bb_label /\ SUC w <= k` by metis_tac[restore_read_after_block_prefix] >> simp[]) >> simp[]
QED

val slot_element_addresses = ``
 [mk_inst (st.cs_next_id+5) MUL [Var (compiler_var_name st.cs_next_var 0);Lit (n2w (type_memory_bytes cenv elem))] [compiler_var_name st.cs_next_var 3];
  mk_inst (st.cs_next_id+6) ADD [src;Var (compiler_var_name st.cs_next_var 3)] [compiler_var_name st.cs_next_var 4];
  mk_inst (st.cs_next_id+7) MUL [Var (compiler_var_name st.cs_next_var 0);Lit (n2w (type_memory_bytes cenv elem DIV 32))] [compiler_var_name st.cs_next_var 5];
  mk_inst (st.cs_next_id+8) ADD [dst;Var (compiler_var_name st.cs_next_var 5)] [compiler_var_name st.cs_next_var 6]]``;
val slot_element_start = ``
  (typed_array_loop_start st header body_label exit cnt dst src 0 0)
   with cs_current_insts := ^slot_element_addresses``;

Theorem restore_slot_element_result:
  header = fresh_label_output "dyn_cond" st.cs_next_label /\
  body_label = fresh_label_output "dyn_body" (st.cs_next_label+1) /\
  exit = fresh_label_output "dyn_exit" (st.cs_next_label+2) /\
  child = ^slot_element_start /\
  compile_store_slots cenv (Var (compiler_var_name st.cs_next_var 4))
    (Var (compiler_var_name st.cs_next_var 6)) elem tr child = ((),after) ==>
  compile_copy_elements_to_slots cenv src dst elem cnt tr st =
    ((),typed_array_loop_finish (compiler_var_name st.cs_next_var 0) header exit after)
Proof
  strip_tac >> PURE_ONCE_REWRITE_TAC [compile_store_slots_def] >>
  simp[begin_slot_loop_def,LET_THM,comp_bind_def,comp_ignore_bind_def,comp_return_def,
    emit_op_def,emit_inst_def,emit_void_def,fresh_var_def,fresh_label_def,fresh_id_def,emit_def,new_block_def,
    restore_typed_array_latch_emission] >>
  simp_tac bool_ss [pairTheory.UNCURRY,pairTheory.PAIR_EQ] >>
  qmatch_goalsub_abbrev_tac `SND (compile_store_slots _ _ _ _ _ actual)` >>
  `actual = child` by
    (simp[Abbr `actual`,typed_array_loop_start_def,typed_array_loop_entry_def,typed_array_loop_header_def,
       compiler_var_name_def,compile_state_component_equality] >>
     PURE_REWRITE_TAC [GSYM APPEND_ASSOC] >> simp[]) >>
  qpat_assum `actual = child` (fn th => rewrite_tac[th]) >>
  qpat_assum `compile_store_slots _ _ _ _ _ child = _` (fn th =>
    simp_tac bool_ss [SIMP_RULE (srw_ss()) [compiler_var_name_def] th,compiler_var_name_def,ADD_CLAUSES,pairTheory.SND])
QED

Theorem restore_slot_element_prefix_geometry:
  child = ^slot_element_start ==>
  cs_extends st child /\ child.cs_current_bb = body_label /\ child.cs_next_var = st.cs_next_var+7 /\
  child.cs_current_insts = ^slot_element_addresses /\
  added_labels st child = [header;body_label] /\
  added_insts st child = typed_array_loop_entry st.cs_next_id st.cs_next_var header ++
    typed_array_loop_header st.cs_next_id st.cs_next_var body_label exit cnt ++ ^slot_element_addresses /\
  (fn_has_code st child fn ==>
    lookup_block header fn.fn_blocks = SOME <|bb_label := header;bb_instructions :=
      typed_array_loop_header st.cs_next_id st.cs_next_var body_label exit cnt|> /\
    lookup_block st.cs_current_bb fn.fn_blocks = SOME <|bb_label := st.cs_current_bb;bb_instructions :=
      st.cs_current_insts ++ typed_array_loop_entry st.cs_next_id st.cs_next_var header|> /\
    ?bb. lookup_block body_label fn.fn_blocks = SOME bb /\ isPREFIX child.cs_current_insts bb.bb_instructions)
Proof
  strip_tac >> conj_tac
  >- (simp[cs_extends_def,typed_array_loop_start_def,IS_PREFIX_APPEND] >>
      metis_tac[]) >>
  simp[typed_array_loop_start_def,added_labels_def,added_insts_def,state_insts_def,
    all_blocks_def,MAP_APPEND,FLAT_APPEND,DROP_APPEND,DROP_LENGTH_TOO_LONG,
    DECIDE ``m+n-(m+(n+k))=0``,DECIDE ``n+1-(n+2)=0``] >>
  strip_tac >> fs[fn_has_code_def,emitted_blocks_def,typed_array_loop_start_def] >>
  conj_tac >> qmatch_goalsub_abbrev_tac `SOME wanted` >>
  qpat_x_assum `!bb. _` (qspec_then `wanted` mp_tac) >> simp[Abbr `wanted`]
QED

Theorem restore_slot_element_positions:
  (!p q. ^restore_slot_position_action (compile_store_slots cenv p q elem tr) [p;q]) ==>
  ^restore_slot_position_action (compile_copy_elements_to_slots cenv src dst elem cnt tr) [src;dst;cnt]
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `header = fresh_label_output "dyn_cond" st.cs_next_label` >>
  qabbrev_tac `body_label = fresh_label_output "dyn_body" (st.cs_next_label+1)` >>
  qabbrev_tac `exit = fresh_label_output "dyn_exit" (st.cs_next_label+2)` >>
  qabbrev_tac `child = ^slot_element_start` >>
  qabbrev_tac `counter = compiler_var_name st.cs_next_var 0` >>
  Cases_on `compile_store_slots cenv (Var (compiler_var_name st.cs_next_var 4))
     (Var (compiler_var_name st.cs_next_var 6)) elem tr child` >>
  rename1 `_ = (u,after)` >> Cases_on `u` >>
  `st' = typed_array_loop_finish counter header exit after` by
    (mp_tac restore_slot_element_result >> simp[Abbr `header`,Abbr `body_label`,Abbr `exit`,Abbr `counter`] >> metis_tac[]) >>
  mp_tac restore_slot_element_prefix_geometry >>
  impl_tac >- simp[Abbr `child`,Abbr `counter`] >> strip_tac >>
  `ci_mono child after` by metis_tac[ci_mono_compile_store_slots,pairTheory.SND] >>
  `cs_extends child after /\ cs_extends after st' /\ cs_extends child st' /\ cs_extends st after /\ cs_extends st st'` by
    metis_tac[ci_mono_def,typed_array_loop_finish_extends,cs_extends_trans] >>
  `fn_has_code st child fn /\ fn_has_code child after fn` by metis_tac[fn_has_code_mid,cs_extends_refl] >>
  qpat_x_assum `fn_has_code st child fn ==> _` (mp_tac) >> asm_simp_tac bool_ss [] >> strip_tac >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks after)) /\ exit NOTIN bound_labels after /\
    ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks child))` by
    (conj_tac >- metis_tac[restore_slot_intermediate_distinct] >>
     conj_tac >- (mp_tac (Q.INST [`counter` |-> `counter`,`header` |-> `header`,`exit` |-> `exit`,`after` |-> `after`] restore_typed_array_finish_labels) >> metis_tac[]) >>
     metis_tac[restore_slot_intermediate_distinct]) >>
  `header IN bound_labels child /\ body_label IN bound_labels child /\ st.cs_current_bb IN bound_labels child /\
   header <> body_label /\ header <> st.cs_current_bb /\ body_label <> st.cs_current_bb` by
    fs[Abbr `child`,typed_array_loop_start_def,bound_labels_def,all_blocks_def,MAP_APPEND,ALL_DISTINCT_APPEND] >>
  `!l. MEM l (added_labels child after) ==> l NOTIN bound_labels child /\ l IN bound_labels after` by
    metis_tac[restore_child_labels_disjoint] >>
  `added_labels st st' = added_labels st child ++ added_labels child after ++ added_labels after st' /\
    added_insts st st' = added_insts st child ++ added_insts child after ++ added_insts after st'` by
    metis_tac[peak_added_labels_append,compilerInstructionSuffixTheory.added_insts_append,APPEND_ASSOC] >>
  `!j. j < 7 ==> not_fresh_at child (compiler_var_name st.cs_next_var j)` by
    (simp[not_fresh_at_def,compiler_var_name_def,restore_counter_name_inj] >> decide_tac) >>
  `!x. MEM (Var x) [Var (compiler_var_name st.cs_next_var 4);Var (compiler_var_name st.cs_next_var 6)] ==> not_fresh_at child x` by
    (simp[DISJ_IMP_THM] >> metis_tac[DECIDE ``4 < 7 /\ 6 < 7``]) >>
  `not_fresh_at child counter /\ not_fresh_at after counter` by
    (simp[Abbr `counter`] >> metis_tac[ci_mono_def,not_fresh_at_mono,DECIDE ``0 < 7``]) >>
  qabbrev_tac `head_code = typed_array_loop_header st.cs_next_id st.cs_next_var body_label exit cnt` >>
  qabbrev_tac `addr_code = ^slot_element_addresses` >>
  `!i. MEM i (added_insts st child) ==> !lbl. MEM lbl (extend_window_targets i) ==> MEM lbl [header;body_label;exit]` by
    (simp[Abbr `head_code`,Abbr `addr_code`,typed_array_loop_entry_def,typed_array_loop_header_def,
       GSYM AND_IMP_INTRO,DISJ_IMP_THM,FORALL_AND_THM] >> rpt strip_tac >>
       gvs[mk_inst_def,extend_window_targets_def,get_successors_def,is_terminator_def,venomStateTheory.get_label_def]) >>
  `!i. MEM i (added_insts after st') ==> !l. MEM l (extend_window_targets i) ==> l = header` by
    metis_tac[restore_typed_array_latch_targets] >>
  Cases_on `not_fresh_at child v`
  >- (`?j. j < 7 /\ v = compiler_var_name st.cs_next_var j` by
        (fs[not_fresh_at_def,compiler_var_name_def] >> rename1 `st.cs_next_var <= n` >>
         `n < st.cs_next_var+7` by metis_tac[NOT_LESS] >> qexists_tac `n-st.cs_next_var` >> simp[]) >>
      Cases_on `j = 0`
      >- (mp_tac (BETA_RULE (Q.INST [`writer` |-> `mk_inst st.cs_next_id ASSIGN [Lit 0w] [v]`,
             `bb` |-> `<|bb_label := st.cs_current_bb;bb_instructions := st.cs_current_insts ++ typed_array_loop_entry st.cs_next_id st.cs_next_var header|>`]
             restore_copy_first_writer_positions)) >>
          impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
            simp[get_instruction_def,EL_APPEND_EQN,typed_array_loop_entry_def,mk_inst_def,extend_window_targets_def,Abbr `counter`]) >> simp[]) >>
      `v <> counter /\ v <> STRING #"%" (toString after.cs_next_var)` by
        (fs[Abbr `counter`,compiler_var_name_def,restore_counter_name_inj,ci_mono_def] >> decide_tac) >>
      `!i. MEM i (added_insts after st') ==> ~MEM (Var v) i.inst_operands` by
        metis_tac[restore_slot_latch_excludes_name,restore_typed_array_latch_emission] >>
      `Var v <> src /\ Var v <> dst /\ Var v <> cnt` by metis_tac[MEM] >>
      `!i. MEM i (added_insts st child) /\ MEM (Var v) i.inst_operands ==>
         (j < 3 /\ MEM i (DROP j head_code)) \/ (3 <= j /\ MEM i (DROP (j-2) addr_code))` by
        (qpat_assum `added_insts st child = _` (fn th => rewrite_tac[th]) >>
         simp_tac (srw_ss()) [Abbr `head_code`,Abbr `addr_code`,typed_array_loop_entry_def,typed_array_loop_header_def] >>
         qpat_assum `v = _` (fn th => rewrite_tac[th]) >>
         qpat_assum `Var v <> src` mp_tac >> qpat_assum `Var v <> dst` mp_tac >> qpat_assum `Var v <> cnt` mp_tac >>
         qpat_assum `v = _` (fn th => rewrite_tac[th]) >>
         `j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6` by decide_tac >>
         pop_assum mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
         gvs[mk_inst_def,compiler_var_name_def,restore_counter_name_inj]) >>
      rename1 `lookup_block body_label fn.fn_blocks = SOME body_bb` >>
      qabbrev_tac `entry = if j < 3 then header else body_label` >>
      qabbrev_tac `w = if j < 3 then j-1 else j-3` >>
      qabbrev_tac `writer_bb = if j < 3 then <|bb_label := header;bb_instructions := head_code|> else body_bb` >>
      `lookup_block entry fn.fn_blocks = SOME writer_bb` by (Cases_on `j < 3` >> simp[Abbr `entry`,Abbr `writer_bb`,Abbr `head_code`]) >>
      `?writer. get_instruction writer_bb w = SOME writer /\ MEM v writer.inst_outputs` by
        (qpat_assum `isPREFIX _ body_bb.bb_instructions` (strip_assume_tac o REWRITE_RULE [IS_PREFIX_APPEND]) >>
         `j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6` by decide_tac >>
         simp[Abbr `writer_bb`,Abbr `w`,Abbr `head_code`,Abbr `addr_code`,typed_array_loop_header_def,
              get_instruction_def,EL_APPEND_EQN,mk_inst_def]) >>
      `!i. MEM i (added_insts child after) /\ MEM (Var v) i.inst_operands ==> 3 <= j` by
        (rpt strip_tac >>
         `MEM (Var v) [Var (compiler_var_name st.cs_next_var 4);Var (compiler_var_name st.cs_next_var 6)]` by
           metis_tac[cj 1 restore_slot_age_only_reads] >>
         qpat_x_assum `MEM (Var v) [Var _;Var _]` mp_tac >>
         simp[compiler_var_name_def,restore_counter_name_inj]) >>
      `isPREFIX addr_code body_bb.bb_instructions /\ LENGTH addr_code = 4` by
        (qpat_assum `isPREFIX _ body_bb.bb_instructions` mp_tac >> simp[Abbr `addr_code`,Abbr `counter`]) >>
      `!lbl k bb i. lookup_block lbl fn.fn_blocks = SOME bb /\ get_instruction bb k = SOME i /\
         MEM i (added_insts child after) /\ 3 <= j ==>
         (lbl = entry \/ 3 <= j /\ MEM lbl (added_labels child after)) /\ (lbl = entry ==> w < k)` by
        (rpt gen_tac >> strip_tac >> `run_position child after lbl k` by metis_tac[restore_run_position_read] >>
         `entry = body_label /\ w = j-3` by simp[Abbr `entry`,Abbr `w`] >>
         conj_tac >- metis_tac[restore_position_label_inventory] >> strip_tac >>
         `LENGTH child.cs_current_insts <= k` by metis_tac[run_position_def] >>
         `4 <= k` by metis_tac[] >> decide_tac) >>
      mp_tac (BETA_RULE (Q.INST [`region` |-> `\l. l = entry \/ (3 <= j /\ MEM l (added_labels child after))`]
        restore_copy_region_reads_after_writer)) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
        >- (simp[Abbr `entry`] >> metis_tac[]) >- (simp[MEM_APPEND] >> metis_tac[]) >>
        rpt gen_tac >> strip_tac >> rename1 `get_instruction read_bb k = SOME ins`
        >- (`MEM ins (fn_insts fn)` by (match_mp_tac (Q.SPECL [`lbl`,`fn`,`read_bb`,`ins`] lookup_block_fn_insts) >>
               simp[] >> qpat_assum `get_instruction read_bb k = SOME ins` mp_tac >>
               POP_ASSUM_LIST (K ALL_TAC) >> simp[get_instruction_def,AllCaseEqs()] >> metis_tac[EL_MEM]) >>
            `MEM ins (added_insts st st')` by metis_tac[] >>
            Cases_on `MEM ins (added_insts child after)` >- metis_tac[] >>
            `MEM ins (added_insts st child)` by (qpat_assum `added_insts st st' = _` (fn th => fs[th,MEM_APPEND]) >> metis_tac[]) >>
            qpat_assum `!i. MEM i (added_insts st child) /\ _ ==> _` (qspec_then `ins` mp_tac) >>
            impl_tac >- simp[] >> strip_tac
            >- (`isPREFIX head_code (<|bb_label := header;bb_instructions := head_code|>).bb_instructions` by simp[] >>
                `lbl = header /\ j <= k` by metis_tac[restore_read_after_block_prefix] >> simp[Abbr `entry`,Abbr `w`]) >>
            `lbl = body_label /\ j-2 <= k` by metis_tac[restore_read_after_block_prefix] >>
            simp[Abbr `entry`,Abbr `w`] >> decide_tac) >>
        rename1 `MEM target (extend_window_targets ins)` >>
        `MEM target (added_labels child after) /\ 3 <= j` by metis_tac[] >>
        `MEM ins (added_insts child after)` by
          (qpat_assum `added_insts st st' = _` (fn th => fs[th,MEM_APPEND]) >> metis_tac[MEM]) >> metis_tac[]) >> simp[]) >>
  `!i. MEM i (added_insts st child) ==> ~MEM (Var v) i.inst_operands` by
    (`!j. j < 7 ==> v <> compiler_var_name st.cs_next_var j` by metis_tac[] >>
     `Var v <> src /\ Var v <> dst /\ Var v <> cnt` by metis_tac[MEM,not_fresh_at_mono,DECIDE ``n <= n+7``] >>
     qpat_assum `added_insts st child = _` (fn th => rewrite_tac[th]) >>
     simp_tac (srw_ss()) [Abbr `head_code`,Abbr `addr_code`,Abbr `counter`,typed_array_loop_entry_def,typed_array_loop_header_def] >>
     qpat_assum `!j. j < 7 ==> v <> _` (fn th => map_every (fn n => mp_tac (SPEC (numSyntax.term_of_int n) th)) [0,1,2,3,4,5,6]) >>
     qpat_assum `Var v <> src` mp_tac >> qpat_assum `Var v <> dst` mp_tac >> qpat_assum `Var v <> cnt` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> rpt strip_tac >> gvs[mk_inst_def]) >>
  Cases_on `not_fresh_at after v`
  >- (`!i. MEM i (added_insts after st') ==> ~MEM (Var v) i.inst_operands` by
        metis_tac[restore_typed_array_latch_excludes_child_name] >>
      `^restore_copy_cut fn closing r v child after` by
        (BETA_TAC >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
         >- (qpat_assum `~MEM (EL r closing.bb_instructions) (added_insts st st')` mp_tac >>
             qpat_assum `added_insts st st' = _` (fn th => rewrite_tac[th,MEM_APPEND]) >> simp[])
         >- (rpt strip_tac >> `MEM i (added_insts st st')` by metis_tac[] >>
             qpat_x_assum `MEM i (added_insts st st')` mp_tac >>
             qpat_assum `added_insts st st' = _` (fn th => rewrite_tac[th,MEM_APPEND]) >> strip_tac >> metis_tac[]) >>
         rpt strip_tac >> `MEM lbl (added_labels st st')` by
           (qpat_assum `added_labels st st' = _` (fn th => rewrite_tac[th,MEM_APPEND]) >> simp[]) >>
         `MEM i (added_insts st st')` by metis_tac[] >>
         qpat_x_assum `MEM i (added_insts st st')` mp_tac >>
         qpat_assum `added_insts st st' = _` (fn th => rewrite_tac[th,MEM_APPEND]) >> strip_tac >>
         metis_tac[MEM]) >>
      qpat_x_assum `^restore_copy_cut fn closing r v child after` (strip_assume_tac o BETA_RULE) >>
      qpat_x_assum `!p q st st' fn closing r v. _`
        (qspecl_then [`Var (compiler_var_name st.cs_next_var 4)`,`Var (compiler_var_name st.cs_next_var 6)`,
          `child`,`after`,`fn`,`closing`,`r`,`v`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  `!i. MEM i (added_insts child after) ==> ~MEM (Var v) i.inst_operands` by metis_tac[cj 1 restore_slot_age_only_reads] >>
  `!i. MEM i (added_insts st after) ==> ~MEM (Var v) i.inst_operands` by
    (mp_tac (Q.INST [`a` |-> `st`,`b` |-> `child`,`c` |-> `after`]
        (SPEC_ALL compilerInstructionSuffixTheory.added_insts_append)) >>
     impl_tac >- simp[] >> disch_then SUBST1_TAC >> simp_tac bool_ss [MEM_APPEND] >> metis_tac[]) >>
  `v = compiler_var_name after.cs_next_var 0` by
    (qpat_assum `not_fresh_at st' v` mp_tac >> qpat_assum `~not_fresh_at after v` mp_tac >>
     qpat_assum `st' = _` (fn th => rewrite_tac[th]) >> POP_ASSUM_LIST (K ALL_TAC) >>
     simp[typed_array_loop_finish_def,not_fresh_at_def,compiler_var_name_def] >>
     metis_tac[DECIDE ``m <= n /\ ~(m+1 <= n) ==> n=m``]) >>
  mp_tac (BETA_RULE (Q.INST [`out_st` |-> `st'`,`start` |-> `st`] restore_typed_array_latch_positions)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

Triviality restore_slot_word_single_positions:
  ^restore_slot_position_action (do loaded <- emit_op MLOAD [src];
    emit_void (if tr then TSTORE else SSTORE) [dst;loaded] od) [src;dst]
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `_ st = ((),st')` mp_tac >>
  simp_tac bool_ss [comp_bind_def,LET_THM] >> pairarg_tac >> fs[] >> strip_tac >>
  rename1 `emit_op MLOAD [src] st = (loaded,a)` >>
  `cs_extends a st'` by metis_tac[ci_mono_def,ci_mono_emit_void,pairTheory.SND] >>
  `st'.cs_next_var = a.cs_next_var` by gvs[loweringShapeRulesTheory.emit_void_eq] >>
  `not_fresh_at a v` by fs[not_fresh_at_def] >>
  mp_tac (BETA_RULE (Q.INST [`opc` |-> `MLOAD`,`ops` |-> `[src]`,`op` |-> `loaded`,`mid` |-> `a`] restore_slot_prefix_emit)) >>
  impl_tac >- (simp_tac bool_ss [is_terminator_def] >> rpt conj_tac >> metis_tac[MEM]) >> metis_tac[]
QED

Triviality restore_slot_word_static_positions:
  ^restore_slot_position_action (do (if tr then compile_memory_to_transient else compile_memory_to_storage) src dst n;
    return () od) [src;dst]
Proof
  Cases_on `tr` >> simp_tac bool_ss [COND_CLAUSES,compile_memory_to_transient_def,compile_memory_to_storage_def,compile_word_copy_loop_def] >>
  BETA_TAC >- (mp_tac (BETA_RULE (Q.INST [`cnt` |-> `Lit (n2w n)`,`tr` |-> `T`] restore_slot_word_loop_positions)) >> simp[]) >>
  mp_tac (BETA_RULE (Q.INST [`cnt` |-> `Lit (n2w n)`,`tr` |-> `F`] restore_slot_word_loop_positions)) >> simp[]
QED

Triviality restore_slot_bytes_positions:
  ^restore_slot_position_action (do cnt <- compile_bytestring_word_count src;
    compile_word_copy_loop_op src dst cnt LocMemory (if tr then LocTransient else LocStorage) F;
    return () od) [src;dst]
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `_ st = ((),st')` mp_tac >>
  simp_tac bool_ss [compile_bytestring_word_count_def,comp_bind_def,comp_ignore_bind_def,LET_THM,comp_return_def] >>
  rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
  rename1 `emit_op MLOAD [src] st = (len_op,a)` >>
  rename1 `emit_op ADD [len_op;Lit 63w] a = (sum_op,b)` >>
  rename1 `emit_op SHR [Lit 5w;sum_op] b = (cnt,c)` >>
  rename1 `compile_word_copy_loop_op _ _ _ _ _ _ c = (out,st')` >>
  `ci_mono st a /\ ci_mono a b /\ ci_mono b c /\ ci_mono c st'` by
    metis_tac[ci_mono_emit_op,ci_mono_compile_word_copy_loop_op,pairTheory.SND] >>
  `cs_extends c st' /\ cs_extends b st' /\ cs_extends a st' /\
    st.cs_next_var <= a.cs_next_var /\ a.cs_next_var <= b.cs_next_var /\ b.cs_next_var <= c.cs_next_var` by
    metis_tac[ci_mono_def,cs_extends_trans] >>
  mp_tac (BETA_RULE (Q.INST [`opc` |-> `MLOAD`,`ops` |-> `[src]`,`op` |-> `len_op`,`mid` |-> `a`] restore_slot_prefix_emit)) >>
  impl_tac >- (simp_tac bool_ss [is_terminator_def] >> rpt conj_tac >> metis_tac[MEM]) >> strip_tac >>
  Cases_on `not_fresh_at a v` >- metis_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `a`,`opc` |-> `ADD`,`ops` |-> `[len_op;Lit 63w]`,`op` |-> `sum_op`,`mid` |-> `b`] restore_slot_prefix_emit)) >>
  impl_tac >- (simp[is_terminator_def] >> rpt conj_tac >> metis_tac[]) >> strip_tac >>
  Cases_on `not_fresh_at b v` >- metis_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `b`,`opc` |-> `SHR`,`ops` |-> `[Lit 5w;sum_op]`,`op` |-> `cnt`,`mid` |-> `c`] restore_slot_prefix_emit)) >>
  impl_tac >- (simp[is_terminator_def] >> rpt conj_tac >> metis_tac[]) >> strip_tac >>
  Cases_on `not_fresh_at c v` >- metis_tac[] >>
  qpat_x_assum `~not_fresh_at c v ==> _` mp_tac >> asm_simp_tac bool_ss [] >> strip_tac >>
  mp_tac (BETA_RULE restore_slot_word_loop_positions) >>
  disch_then (qspecl_then [`c`,`st'`,`fn`,`closing`,`r`,`v`] mp_tac) >>
  simp_tac bool_ss [comp_ignore_bind_def,comp_bind_def,comp_return_def,LET_THM] >>
  impl_tac >- (rpt conj_tac >- (pairarg_tac >> fs[] >> metis_tac[]) >> metis_tac[MEM,not_fresh_at_mono,LESS_EQ_TRANS]) >> simp[]
QED

Triviality restore_slot_invalid_positions:
  ^restore_slot_position_action (emit_void INVALID []) args
Proof
  BETA_TAC >> rpt strip_tac >> gvs[loweringShapeRulesTheory.emit_void_eq,not_fresh_at_def] >> metis_tac[]
QED

Theorem restore_slot_positions_family:
  (!cenv src dst ty tr. ^restore_slot_position_action (compile_store_slots cenv src dst ty tr) [src;dst]) /\
  (!cenv src dst members mo so tr. ^restore_slot_position_action (compile_store_slots_members cenv src dst members mo so tr) [src;dst]) /\
  (!cenv src dst elem cnt tr. ^restore_slot_position_action (compile_copy_elements_to_slots cenv src dst elem cnt tr) [src;dst;cnt])
Proof
  CONV_TAC (REDEPTH_CONV BETA_CONV) >> ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> simp_tac bool_ss [Once compile_store_slots_def,LET_THM] >> IF_CASES_TAC
      >- (IF_CASES_TAC >- MATCH_ACCEPT_TAC (BETA_RULE restore_slot_word_single_positions) >>
          MATCH_ACCEPT_TAC (BETA_RULE restore_slot_word_static_positions)) >>
      IF_CASES_TAC >- MATCH_ACCEPT_TAC (BETA_RULE restore_slot_bytes_positions) >>
      IF_CASES_TAC >- MATCH_ACCEPT_TAC (BETA_RULE restore_slot_invalid_positions) >>
      Cases_on `ty` >> simp_tac bool_ss [vyperASTTheory.type_case_def]
      >~ [`is_abi_dynamic _ (ArrayT elem bd)`]
      >- (Cases_on `bd` >> simp_tac bool_ss [vyperASTTheory.bound_case_def] >> RESTORE_SLOT_IHS
          >- (qpat_assum `!st st' fn closing r v. _` mp_tac >> simp[]) >>
          RESTORE_READ_APPLY (restore_read_normalize restore_slot_dynamic_positions) >> FIRST_ASSUM MATCH_ACCEPT_TAC) >>
      FIRST [MATCH_ACCEPT_TAC (BETA_RULE restore_slot_invalid_positions), RESTORE_SLOT_IHS >> FIRST_ASSUM MATCH_ACCEPT_TAC])
  >- (PURE_ONCE_REWRITE_TAC [compile_store_slots_def] >> rpt gen_tac >> strip_tac >> gvs[comp_return_def])
  >- (rpt gen_tac >> strip_tac >> RESTORE_READ_APPLY (restore_read_normalize restore_slot_members_step_positions) >>
      RESTORE_SLOT_IHS >> rpt conj_tac >> FIRST_ASSUM MATCH_ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >> RESTORE_READ_APPLY (restore_read_normalize restore_slot_element_positions) >>
  first_x_assum (fn th =>
    case strip_forall (concl th) of
      ([mem,_,_,loop,_,_],body) =>
        (case strip_conj (lhand body) of
           [eq1,eq2,eq3] =>
             let val size = rhs eq1
             in assume_tac (SIMP_RULE bool_ss []
               (SPECL [size,subst [mem |-> size] (rhs eq2),rhs eq3,loop] th)) end
         | _ => NO_TAC)
    | _ => NO_TAC) >> FIRST_ASSUM MATCH_ACCEPT_TAC
QED

(* Instance (2), temporary text for assembly. *)
Theorem restore_slot_copy_positions:
  compile_copy_elements_to_slots cenv src dst elem count_op transient st = ((),st') /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\
  (!x. count_op = Var x ==> not_fresh_at st x) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  compile_state_ok st' /\
  ^restore_copy_cut fn closing r v st st' ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  CONV_TAC (REDEPTH_CONV BETA_CONV) >> strip_tac >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st'))` by metis_tac[externalEntryShapeTheory.compile_state_ok_all_blocks_distinct] >>
  mp_tac (cj 3 restore_slot_positions_family) >> simp_tac bool_ss [] >> metis_tac[MEM]
QED

val restore_typed_position_action = ``
  \(m:unit compiler) dst src. !st st' fn closing r v.
    m st = ((),st') /\ (!x. dst = Var x ==> not_fresh_at st x) /\
    (!x. src = Var x ==> not_fresh_at st x) /\ MEM closing fn.fn_blocks /\
    r < LENGTH closing.bb_instructions /\ ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\
    ^restore_copy_cut fn closing r v st st' ==> inl_restore_redefined_before_use fn closing r {v}
``;

Triviality restore_typed_prefix_offset:
  compile_with_byte_offset base_op off st = (op,mid) /\
  (!x. base_op = Var x ==> not_fresh_at st x) /\ cs_extends mid st' /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ^restore_copy_cut fn closing r v st st' ==>
  (!x. op = Var x ==> not_fresh_at mid x) /\ st.cs_next_var <= mid.cs_next_var /\
  (not_fresh_at mid v ==> inl_restore_redefined_before_use fn closing r {v}) /\
  (~not_fresh_at mid v ==> ^restore_copy_cut fn closing r v mid st')
Proof
  BETA_TAC >> strip_tac >> Cases_on `off = 0`
  >- (gvs[compile_with_byte_offset_def,comp_return_def] >> metis_tac[]) >>
  fs[compile_with_byte_offset_def] >>
  mp_tac (BETA_RULE (Q.INST [`opc` |-> `ADD`,`ops` |-> `[base_op;Lit (n2w off)]`] restore_slot_prefix_emit)) >>
  simp[is_terminator_def] >> metis_tac[]
QED

Triviality restore_typed_field_step_positions:
  (!p q. ^restore_typed_position_action (compile_store_memory_typed cenv p dt q sty) p q) /\
  ^restore_typed_position_action m dst src /\ code_trace_parametric m /\
  (!s. compile_state_ok s ==> peak_copy_step s (SND (m s))) /\
  (!s. ci_mono s (SND (m s))) /\
  (!a b i v. m a = ((),b) /\ (!x. dst = Var x ==> not_fresh_at a x) /\
    (!x. src = Var x ==> not_fresh_at a x) /\ MEM i (added_insts a b) /\ MEM (Var v) i.inst_operands ==>
    not_fresh_at a v ==> dst = Var v \/ src = Var v) ==>
  ^restore_typed_position_action
    (do p <- compile_with_byte_offset dst doff; q <- compile_with_byte_offset src soff;
        compile_store_memory_typed cenv p dt q sty; m od) dst src
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `_ st = ((),st')` mp_tac >>
  simp_tac bool_ss [comp_bind_def,comp_ignore_bind_def,LET_THM] >> rpt (pairarg_tac >> fs[]) >> strip_tac >>
  rename1 `compile_with_byte_offset dst doff st = (p,a)` >>
  rename1 `compile_with_byte_offset src soff a = (q,b)` >>
  rename1 `compile_store_memory_typed cenv p dt q sty b = ((),c)` >>
  `ci_mono b c /\ ci_mono c st'` by metis_tac[cj 1 ci_mono_typed_memory_family,pairTheory.SND] >>
  `cs_extends b c /\ cs_extends c st' /\ cs_extends a st' /\ cs_extends b st' /\ st.cs_next_var <= a.cs_next_var` by
    metis_tac[ci_mono_def,cs_extends_trans,restore_offset_extends,restore_offset_var_mono] >>
  mp_tac (BETA_RULE (Q.INST [`base_op` |-> `dst`,`off` |-> `doff`,`op` |-> `p`,`mid` |-> `a`] restore_typed_prefix_offset)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  Cases_on `not_fresh_at a v` >- metis_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`st` |-> `a`,`base_op` |-> `src`,`off` |-> `soff`,`op` |-> `q`,`mid` |-> `b`] restore_typed_prefix_offset)) >>
  impl_tac >- (rpt conj_tac >> metis_tac[not_fresh_at_mono]) >> strip_tac >>
  Cases_on `not_fresh_at b v` >- metis_tac[] >>
  `(!x. p = Var x ==> not_fresh_at b x) /\ (!x. dst = Var x ==> not_fresh_at c x) /\
    (!x. src = Var x ==> not_fresh_at c x)` by metis_tac[ci_mono_def,not_fresh_at_mono,LESS_EQ_TRANS] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks c))` by metis_tac[restore_slot_intermediate_distinct] >>
  qpat_x_assum `~not_fresh_at b v ==> _` mp_tac >> asm_simp_tac bool_ss [] >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`dp` |-> `p`,`sp` |-> `q`] restore_typed_field_child_cut)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  Cases_on `not_fresh_at c v`
  >- (`!i. MEM i (added_insts c st') ==> ~MEM (Var v) i.inst_operands` by metis_tac[] >>
      qpat_x_assum `not_fresh_at c v /\ _ ==> _` mp_tac >> asm_simp_tac bool_ss [] >> strip_tac >>
      qpat_x_assum `!p q st st' fn closing r v. _` (qspecl_then [`p`,`q`,`b`,`c`,`fn`,`closing`,`r`,`v`] mp_tac) >>
      asm_simp_tac bool_ss [] >> metis_tac[]) >>
  `!i. MEM i (added_insts b c) ==> ~MEM (Var v) i.inst_operands` by metis_tac[cj 1 restore_typed_age_only_reads] >>
  qpat_x_assum `~not_fresh_at c v /\ _ ==> _` mp_tac >> asm_simp_tac bool_ss [] >> strip_tac >>
  qpat_x_assum `!st st' fn closing r v. _` (qspecl_then [`c`,`st'`,`fn`,`closing`,`r`,`v`] mp_tac) >>
  asm_simp_tac bool_ss [] >> metis_tac[]
QED

(* Temporary named child cuts for the mutual fold. *)
Theorem restore_typed_tuple_position_case:
  (!dp sp. ^restore_typed_position_action (compile_store_memory_typed cenv dp dt sp sty) dp sp) /\
  ^restore_typed_position_action (compile_typed_copy_fields cenv dst src dts sts
    (doff + type_memory_bytes cenv dt) (soff + type_memory_bytes cenv sty)) dst src ==>
  ^restore_typed_position_action (compile_typed_copy_fields cenv dst src (dt::dts) (sty::sts) doff soff) dst src
Proof
  BETA_TAC >> strip_tac >> PURE_ONCE_REWRITE_TAC [cj 4 compile_store_memory_typed_def] >>
  simp_tac bool_ss [LET_THM] >>
  mp_tac (BETA_RULE (Q.INST [`m` |-> `compile_typed_copy_fields cenv dst src dts sts
    (doff + type_memory_bytes cenv dt) (soff + type_memory_bytes cenv sty)`] restore_typed_field_step_positions)) >>
  impl_tac >- (asm_simp_tac bool_ss [code_trace_typed_copy_family,peak_typed_copy_helper_steps,ci_mono_typed_memory_family] >>
    conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
    rpt gen_tac >> strip_tac >> drule_all_then strip_assume_tac (cj 2 restore_typed_age_only_reads) >> simp[]) >> simp[]
QED

Theorem restore_typed_struct_position_case:
  (sty,ssz) = (case ALOOKUP sfs name of NONE => (dt,dsz) | SOME (t,z) => (t,z)) /\
  (!dp sp. ^restore_typed_position_action (compile_store_memory_typed cenv dp dt sp sty) dp sp) /\
  ^restore_typed_position_action (compile_struct_typed_copy cenv dst src dfs sfs (doff + dsz) (soff + ssz)) dst src ==>
  ^restore_typed_position_action (compile_struct_typed_copy cenv dst src ((name,dt,dsz)::dfs) sfs doff soff) dst src
Proof
  BETA_TAC >> strip_tac >> PURE_ONCE_REWRITE_TAC [cj 8 compile_store_memory_typed_def] >>
  qpat_assum `(sty,ssz) = _` (fn th => rewrite_tac[GSYM th,LET_THM,pairTheory.pair_case_thm]) >>
  mp_tac (BETA_RULE (Q.INST [`m` |-> `compile_struct_typed_copy cenv dst src dfs sfs (doff + dsz) (soff + ssz)`]
    restore_typed_field_step_positions)) >>
  impl_tac >- (asm_simp_tac bool_ss [code_trace_typed_copy_family,peak_typed_copy_helper_steps,ci_mono_typed_memory_family] >>
    conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
    rpt gen_tac >> strip_tac >> drule_all_then strip_assume_tac (cj 5 restore_typed_age_only_reads) >> simp[]) >> simp[]
QED

Triviality restore_copy_fresh_interval:
  ~not_fresh_at st v /\ not_fresh_at st' v ==>
  ?j. j < st'.cs_next_var - st.cs_next_var /\ v = compiler_var_name st.cs_next_var j
Proof
  simp[not_fresh_at_def, compiler_var_name_def] >> rpt strip_tac >>
  rename1 `st.cs_next_var <= n` >>
  `n < st'.cs_next_var` by metis_tac[NOT_LESS] >>
  qexists_tac `n - st.cs_next_var` >> simp[]
QED

Theorem restore_typed_array_positions:
  child = typed_array_loop_start start header body_label exit len_op dst src dsize ssize /\
  out_st = typed_array_loop_finish (compiler_var_name start.cs_next_var 0) header exit after /\
  compile_store_memory_typed cenv (Var (compiler_var_name start.cs_next_var 6)) elem
    (Var (compiler_var_name start.cs_next_var 5)) src_ty child = ((),after) /\
  ^restore_typed_position_action (compile_store_memory_typed cenv
    (Var (compiler_var_name start.cs_next_var 6)) elem
    (Var (compiler_var_name start.cs_next_var 5)) src_ty)
    (Var (compiler_var_name start.cs_next_var 6)) (Var (compiler_var_name start.cs_next_var 5)) /\
  (!x. MEM (Var x) [len_op;dst;src] ==> not_fresh_at start x) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks out_st)) /\
  ^restore_copy_cut fn closing r v start out_st ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  `cs_extends child after` by metis_tac[ci_mono_def,cj 1 ci_mono_typed_memory_family,pairTheory.SND] >>
  `child.cs_next_var = start.cs_next_var + 7 /\ out_st.cs_next_var = after.cs_next_var + 1` by
    fs[typed_array_loop_start_def,typed_array_loop_finish_def] >>
  `!j. j < 7 ==> not_fresh_at child (compiler_var_name start.cs_next_var j)` by
    (simp[not_fresh_at_def,compiler_var_name_def,restore_counter_name_inj] >> decide_tac) >>
  Cases_on `not_fresh_at child v`
  >- (drule_all_then strip_assume_tac restore_copy_fresh_interval >>
      `j < 7` by decide_tac >> Cases_on `j = 0`
      >- (mp_tac (BETA_RULE restore_typed_array_counter_positions) >> asm_simp_tac bool_ss [] >> metis_tac[]) >> Cases_on `j < 5`
      >- (`0 < j` by decide_tac >> mp_tac (BETA_RULE restore_typed_array_local_prefix_positions) >> asm_simp_tac bool_ss [] >> metis_tac[]) >>
      `5 <= j` by decide_tac >> mp_tac (BETA_RULE restore_typed_array_address_positions) >> asm_simp_tac bool_ss [] >> metis_tac[]) >>
  Cases_on `not_fresh_at after v`
  >- (mp_tac (BETA_RULE (Q.INST [`counter` |-> `compiler_var_name start.cs_next_var 0`]
        restore_typed_array_recursive_child_cut)) >>
      impl_tac >- (simp_tac bool_ss [] >> rpt conj_tac >> metis_tac[DECIDE ``0 < 7``]) >>
      strip_tac >> first_x_assum irule >> asm_simp_tac bool_ss [] >>
      qexistsl_tac [`child`,`after`] >> simp[] >> metis_tac[DECIDE ``5 < 7 /\ 6 < 7``]) >>
  `?j. j < out_st.cs_next_var - after.cs_next_var /\ v = compiler_var_name after.cs_next_var j` by
    metis_tac[restore_copy_fresh_interval] >>
  `j = 0` by decide_tac >> mp_tac (BETA_RULE restore_typed_array_latch_instance) >> asm_simp_tac bool_ss [] >> metis_tac[]
QED

Theorem restore_typed_sarray_position_case:
  ~(type_memory_bytes cenv dt = type_memory_bytes cenv sty /\ ~is_abi_dynamic cenv.ce_struct_fields dt) /\
  (!dp sp. ^restore_typed_position_action (compile_store_memory_typed cenv dp dt sp sty) dp sp) ==>
  ^restore_typed_position_action (compile_copy_sarray_typed cenv dst dt src sty n) dst src
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  qspecl_then [`cenv`,`dst`,`dt`,`src`,`sty`,`n`,`st`] mp_tac compile_copy_sarray_loop_result >>
  asm_simp_tac bool_ss [LET_THM,pairTheory.PAIR_EQ] >> impl_tac >- metis_tac[] >>
  qabbrev_tac `child = typed_array_loop_start st
    (fresh_label_output "typed_sa_cond" st.cs_next_label)
    (fresh_label_output "typed_sa_body" (st.cs_next_label + 1))
    (fresh_label_output "typed_sa_exit" (st.cs_next_label + 2))
    (Lit (n2w n)) dst src (type_memory_bytes cenv dt) (type_memory_bytes cenv sty)` >>
  Cases_on `compile_store_memory_typed cenv (Var (compiler_var_name st.cs_next_var 6))
    dt (Var (compiler_var_name st.cs_next_var 5)) sty child` >>
  rename1 `_ = (u,after)` >> Cases_on `u` >> simp[] >> strip_tac >>
  qpat_x_assum `!dp sp st st' fn closing r v. _`
    (qspecl_then [`Var (compiler_var_name st.cs_next_var 6)`,`Var (compiler_var_name st.cs_next_var 5)`] assume_tac) >>
  mp_tac (BETA_RULE (Q.INST [`start` |-> `st`, `out_st` |-> `st'`,
    `header` |-> `fresh_label_output "typed_sa_cond" st.cs_next_label`,
    `body_label` |-> `fresh_label_output "typed_sa_body" (st.cs_next_label + 1)`,
    `exit` |-> `fresh_label_output "typed_sa_exit" (st.cs_next_label + 2)`,
    `len_op` |-> `Lit (n2w n)`, `elem` |-> `dt`, `src_ty` |-> `sty`,
    `dsize` |-> `type_memory_bytes cenv dt`, `ssize` |-> `type_memory_bytes cenv sty`]
    restore_typed_array_positions)) >>
  impl_tac >- (asm_simp_tac bool_ss [Abbr `child`, MEM] >> rpt conj_tac >>
    rpt gen_tac >> strip_tac >> gvs[] >> metis_tac[]) >> simp[]
QED

Theorem restore_typed_dynarray_prefix_positions:
  prefix = dyn_copy_prefix_state st dst src cap /\ cs_extends prefix st' /\
  (!x. dst = Var x ==> not_fresh_at st x) /\ (!x. src = Var x ==> not_fresh_at st x) /\
  not_fresh_at prefix v /\ MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\ ^restore_copy_cut fn closing r v st st' ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  `cs_extends st prefix` by (simp[cs_extends_def,IS_PREFIX_APPEND] >> qexists_tac `[]` >> simp[]) >>
  `cs_extends st st' /\ fn_has_code prefix st' fn` by metis_tac[cs_extends_trans,fn_has_code_mid,cs_extends_refl] >>
  mp_tac (Q.SPECL [`prefix`,`st'`,`fn`] fn_has_code_start) >> asm_simp_tac bool_ss [] >> strip_tac >>
  `prefix.cs_next_var = st.cs_next_var+5` by simp[] >>
  `?j. j < 5 /\ v = compiler_var_name st.cs_next_var j` by
    (mp_tac (Q.INST [`st'` |-> `prefix`] restore_copy_fresh_interval) >> asm_simp_tac bool_ss [] >> simp[]) >>
  qabbrev_tac `code = dyn_copy_prefix_insts st.cs_next_id (compiler_var_names st.cs_next_var 5) dst src cap` >>
  qabbrev_tac `p = if j < 3 then j else j+2` >>
  `p < LENGTH code /\ MEM v (EL p code).inst_outputs` by
    (`j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4` by decide_tac >>
     simp[Abbr `code`,Abbr `p`,dyn_copy_prefix_insts_def,compiler_var_names_five,compiler_var_name_def,mk_inst_def]) >>
  `src <> Var v /\ dst <> Var v` by metis_tac[] >>
  `!k. k <= p ==> ~MEM (Var v) (EL k code).inst_operands /\ extend_window_targets (EL k code) = []` by
    (qpat_assum `Abbrev (code = _)` (fn th => rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `Abbrev (p = _)` (fn th => rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `v = _` (fn th => rewrite_tac[th]) >> qpat_assum `src <> Var v` mp_tac >> qpat_assum `dst <> Var v` mp_tac >>
     qpat_assum `v = _` (fn th => rewrite_tac[th]) >> qpat_assum `j < 5` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4` by decide_tac >>
     `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6` by decide_tac >>
     gvs[dyn_copy_prefix_insts_def,compiler_var_names_five,compiler_var_name_def,restore_counter_name_inj,
       mk_inst_def,extend_window_targets_def]) >>
  `prefix.cs_current_bb = st.cs_current_bb /\ prefix.cs_current_insts = st.cs_current_insts ++ code` by simp[Abbr `code`] >>
  `lookup_block st.cs_current_bb fn.fn_blocks = SOME bb /\ isPREFIX (st.cs_current_insts ++ code) bb.bb_instructions` by metis_tac[] >>
  qabbrev_tac `w = LENGTH st.cs_current_insts + p` >>
  `get_instruction bb w = SOME (EL p code)` by fs[IS_PREFIX_APPEND,Abbr `w`,get_instruction_def,EL_APPEND_EQN] >>
  `!lbl k b i. lookup_block lbl fn.fn_blocks = SOME b /\ get_instruction b k = SOME i /\
    MEM i (added_insts st st') /\ (MEM (Var v) i.inst_operands \/ extend_window_targets i <> []) ==>
    (lbl = st.cs_current_bb \/ MEM lbl (added_labels st st')) /\ (lbl = st.cs_current_bb ==> w < k)` by
    (rpt gen_tac >> strip_tac >> `run_position st st' lbl k` by metis_tac[restore_run_position_read] >>
     (conj_tac >- metis_tac[restore_position_label_inventory] >> strip_tac >>
      `LENGTH st.cs_current_insts <= k` by metis_tac[run_position_def] >>
      CCONTR_TAC >> `k-LENGTH st.cs_current_insts <= p` by (fs[Abbr `w`] >> decide_tac) >>
      `i = EL (k-LENGTH st.cs_current_insts) code` by
        (`b = bb` by metis_tac[optionTheory.SOME_11] >> fs[IS_PREFIX_APPEND,get_instruction_def,AllCaseEqs()] >>
         qpat_assum `EL k bb.bb_instructions = i` mp_tac >>
         qpat_assum `bb.bb_instructions = _` (fn th => rewrite_tac[th,EL_APPEND_EQN]) >>
         `k - LENGTH st.cs_current_insts < LENGTH code` by decide_tac >> simp[]) >>
      metis_tac[])) >>
  mp_tac (BETA_RULE (Q.INST [`entry` |-> `st.cs_current_bb`,`writer_bb` |-> `bb`,`writer` |-> `EL p code`,
    `region` |-> `\lbl. lbl = st.cs_current_bb \/ MEM lbl (added_labels st st')`] restore_copy_region_reads_after_writer)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >- simp[Abbr `w`] >- metis_tac[] >>
    rpt gen_tac >> strip_tac >> rename1 `get_instruction b k = SOME ins` >>
    `MEM ins (fn_insts fn)` by (fs[get_instruction_def,AllCaseEqs()] >> metis_tac[lookup_block_fn_insts,EL_MEM]) >>
    metis_tac[MEM]) >> simp[]
QED

Theorem restore_typed_dynarray_loop_positions:
  prefix = dyn_copy_prefix_state st dst src cap /\ child = dynarray_copy_start cenv dst dt cap src sty st /\
  st' = dynarray_copy_finish st after /\
  compile_store_memory_typed cenv (Var (compiler_var_name st.cs_next_var 11)) dt
    (Var (compiler_var_name st.cs_next_var 10)) sty child = ((),after) /\
  (!dp sp. ^restore_typed_position_action (compile_store_memory_typed cenv dp dt sp sty) dp sp) /\
  (!x. dst = Var x ==> not_fresh_at st x) /\ (!x. src = Var x ==> not_fresh_at st x) /\
  ~not_fresh_at prefix v /\ MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st')) /\ ^restore_copy_cut fn closing r v st st' ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  BETA_TAC >> strip_tac >>
  `cs_extends child after` by metis_tac[ci_mono_def,cj 1 ci_mono_typed_memory_family,pairTheory.SND] >>
  `cs_extends prefix child /\ cs_extends after st'` by
    simp[dynarray_copy_start_def,dynarray_copy_finish_def,typed_array_loop_start_extends,typed_array_loop_finish_extends] >>
  `cs_extends prefix st'` by metis_tac[cs_extends_trans] >>
  drule_all_then strip_assume_tac restore_dynarray_prefix_fence >>
  `^restore_copy_cut fn closing r v prefix st'` by
    (mp_tac (BETA_RULE (Q.INST [`prefix` |-> `prefix`] restore_copy_cut_drop_plain_prefix)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> BETA_TAC >> simp_tac bool_ss []) >>
  `prefix.cs_next_var = st.cs_next_var + 5` by simp[] >>
  `compiler_var_name prefix.cs_next_var 0 = compiler_var_name st.cs_next_var 5 /\
    compiler_var_name prefix.cs_next_var 5 = compiler_var_name st.cs_next_var 10 /\
    compiler_var_name prefix.cs_next_var 6 = compiler_var_name st.cs_next_var 11` by simp[compiler_var_name_def] >>
  `!x. MEM (Var x) [Var (compiler_var_name st.cs_next_var 0);Var (compiler_var_name st.cs_next_var 4);
      Var (compiler_var_name st.cs_next_var 3)] ==> not_fresh_at prefix x` by
    (simp[not_fresh_at_def,compiler_var_name_def,restore_counter_name_inj,DISJ_IMP_THM] >> decide_tac) >>
  qpat_x_assum `^restore_copy_cut fn closing r v prefix st'` (strip_assume_tac o BETA_RULE) >>
  qpat_x_assum `!dp sp st st' fn closing r v. _` (qspecl_then [`Var (compiler_var_name st.cs_next_var 11)`,`Var (compiler_var_name st.cs_next_var 10)`] assume_tac) >>
  mp_tac (BETA_RULE (Q.INST [`start` |-> `prefix`, `out_st` |-> `st'`, `elem` |-> `dt`, `src_ty` |-> `sty`,
    `header` |-> `fresh_label_output "typed_dyn_cond" st.cs_next_label`,
    `body_label` |-> `fresh_label_output "typed_dyn_body" (st.cs_next_label + 1)`,
    `exit` |-> `fresh_label_output "typed_dyn_exit" (st.cs_next_label + 2)`,
    `len_op` |-> `Var (compiler_var_name st.cs_next_var 0)`,
    `dst` |-> `Var (compiler_var_name st.cs_next_var 4)`, `src` |-> `Var (compiler_var_name st.cs_next_var 3)`,
    `dsize` |-> `type_memory_bytes cenv dt`, `ssize` |-> `type_memory_bytes cenv sty`]
    restore_typed_array_positions)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >-
    (qpat_assum `child = _` (fn th => rewrite_tac[th,dynarray_copy_start_def]) >> metis_tac[]) >-
    (qpat_assum `st' = _` (fn th => rewrite_tac[th,dynarray_copy_finish_def]) >> metis_tac[]) >>
    qpat_assum `compiler_var_name prefix.cs_next_var 5 = _` (fn th => rewrite_tac[th]) >>
    qpat_assum `compiler_var_name prefix.cs_next_var 6 = _` (fn th => rewrite_tac[th]) >>
    first_assum ACCEPT_TAC) >> simp[]
QED

Theorem restore_typed_dynarray_position_case:
  dt <> sty /\
  (!dp sp. ^restore_typed_position_action (compile_store_memory_typed cenv dp dt sp sty) dp sp) ==>
  ^restore_typed_position_action (compile_copy_dynarray_typed cenv dst dt cap src sty) dst src
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  qspecl_then [`cenv`,`dst`,`dt`,`cap`,`src`,`sty`,`st`] mp_tac compile_copy_dynarray_loop_result >>
  asm_simp_tac bool_ss [LET_THM,pairTheory.PAIR_EQ] >>
  qabbrev_tac `child = dynarray_copy_start cenv dst dt cap src sty st` >>
  Cases_on `compile_store_memory_typed cenv (Var (compiler_var_name st.cs_next_var 11)) dt
    (Var (compiler_var_name st.cs_next_var 10)) sty child` >>
  rename1 `_ = (u,after)` >> Cases_on `u` >> simp[] >> strip_tac >>
  qabbrev_tac `prefix = dyn_copy_prefix_state st dst src cap` >>
  `cs_extends child after` by metis_tac[ci_mono_def,cj 1 ci_mono_typed_memory_family,pairTheory.SND] >>
  `cs_extends prefix child /\ cs_extends after st'` by
    simp[Abbr `prefix`,Abbr `child`,dynarray_copy_start_def,dynarray_copy_finish_def,typed_array_loop_start_extends,typed_array_loop_finish_extends] >>
  `cs_extends prefix st'` by metis_tac[cs_extends_trans] >>
  `prefix = dyn_copy_prefix_state st dst src cap /\ child = dynarray_copy_start cenv dst dt cap src sty st` by simp[Abbr `prefix`,Abbr `child`] >>
  Cases_on `not_fresh_at prefix v`
  >- (mp_tac (BETA_RULE restore_typed_dynarray_prefix_positions) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  mp_tac (BETA_RULE restore_typed_dynarray_loop_positions) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

fun RESTORE_POSITION_DIRECT th =
  rpt gen_tac >> strip_tac >>
  rpt (WEAKEN_TAC (can (find_term (same_const ``inl_restore_redefined_before_use``)))) >>
  metis_tac[restore_read_normalize th];

fun RESTORE_POSITION_DISPATCH (g as (_,w)) =
  if same_const (fst (strip_comb (restore_read_compiler w))) ``compile_copy_memory`` then
    RESTORE_POSITION_DIRECT restore_copy_memory_positions g
  else (RESTORE_SLOT_IHS >> FIRST_ASSUM MATCH_ACCEPT_TAC) g;

val RESTORE_POSITION_EMPTY = rpt gen_tac >> strip_tac >> gvs[comp_return_def];

Theorem restore_typed_positions_family:
  (!cenv dst dt src sty. ^restore_typed_position_action (compile_store_memory_typed cenv dst dt src sty) dst src) /\
  (!cenv dst src dts sts doff soff. ^restore_typed_position_action (compile_typed_copy_fields cenv dst src dts sts doff soff) dst src) /\
  (!cenv dst dt src sty n. ^restore_typed_position_action (compile_copy_sarray_typed cenv dst dt src sty n) dst src) /\
  (!cenv dst dt cap src sty. ^restore_typed_position_action (compile_copy_dynarray_typed cenv dst dt cap src sty) dst src) /\
  (!cenv dst src dfs sfs doff soff. ^restore_typed_position_action (compile_struct_typed_copy cenv dst src dfs sfs doff soff) dst src)
Proof
  CONV_TAC (REDEPTH_CONV BETA_CONV) >> ho_match_mp_tac compile_store_memory_typed_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> Cases_on `is_word_type dt`
      >- RESTORE_POSITION_DIRECT restore_typed_store_word_positions >>
      Cases_on `is_bytestring_type dt /\ is_bytestring_type sty`
      >- RESTORE_POSITION_DIRECT restore_typed_store_bytes_positions >>
      Cases_on `acyclic_struct_metadata cenv.ce_struct_fields`
      >- (qpat_assum `acyclic_struct_metadata _` (fn th => simp_tac bool_ss [th,compile_store_memory_typed_valid]) >>
          qpat_assum `~is_word_type dt` (fn th => simp_tac bool_ss [th]) >>
          qpat_assum `~(is_bytestring_type dt /\ is_bytestring_type sty)` (fn th => simp_tac bool_ss [th]) >>
          Cases_on `sty` >> simp_tac bool_ss [pairTheory.pair_case_thm,vyperASTTheory.type_case_def]
          >~ [`is_bytestring_type (ArrayT se sb)`]
          >- (Cases_on `dt` >> simp_tac bool_ss [vyperASTTheory.type_case_def]
              >~ [`is_word_type (ArrayT de db)`]
              >- (Cases_on `sb` >> Cases_on `db` >> simp_tac bool_ss [vyperASTTheory.bound_case_def] >> RESTORE_POSITION_DISPATCH) >>
              RESTORE_POSITION_DISPATCH)
          >~ [`is_bytestring_type (TupleT _)`]
          >- (Cases_on `dt` >> simp_tac bool_ss [vyperASTTheory.type_case_def] >> RESTORE_POSITION_DISPATCH)
          >~ [`is_bytestring_type (StructT _)`]
          >- (Cases_on `dt` >> simp_tac bool_ss [vyperASTTheory.type_case_def,LET_THM] >> RESTORE_POSITION_DISPATCH) >>
          RESTORE_POSITION_DISPATCH) >>
      RESTORE_POSITION_DIRECT restore_typed_store_guarded_positions)
  >- (PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >> RESTORE_POSITION_EMPTY)
  >- (PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >> RESTORE_POSITION_EMPTY)
  >- (rpt gen_tac >> strip_tac >> RESTORE_READ_APPLY (restore_read_normalize restore_typed_tuple_position_case) >>
      RESTORE_SLOT_IHS >> rpt conj_tac >> FIRST_ASSUM MATCH_ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >> Cases_on `type_memory_bytes cenv dt = type_memory_bytes cenv sty /\ ~is_abi_dynamic cenv.ce_struct_fields dt`
      >- RESTORE_POSITION_DIRECT restore_typed_sarray_fast_positions >>
      RESTORE_SLOT_IHS >> RESTORE_READ_APPLY (restore_read_normalize restore_typed_sarray_position_case) >>
      rpt conj_tac >> FIRST_ASSUM MATCH_ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >> Cases_on `dt = sty`
      >- RESTORE_POSITION_DIRECT restore_typed_dynarray_fast_positions >>
      RESTORE_SLOT_IHS >> RESTORE_READ_APPLY (restore_read_normalize restore_typed_dynarray_position_case) >>
      rpt conj_tac >> FIRST_ASSUM MATCH_ACCEPT_TAC)
  >- (PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >> RESTORE_POSITION_EMPTY) >>
  rpt gen_tac >> strip_tac >> Cases_on `ALOOKUP sfs name`
  >- (RESTORE_SLOT_IHS >> RESTORE_READ_APPLY (restore_read_normalize (Q.INST [`sty` |-> `dt`,`ssz` |-> `dst_sz`] restore_typed_struct_position_case)) >>
      rpt conj_tac >> FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC, simp[] >> NO_TAC]) >>
  PairCases_on `x` >> RESTORE_SLOT_IHS >>
  RESTORE_READ_APPLY (restore_read_normalize (Q.INST [`sty` |-> `x0`,`ssz` |-> `x1`] restore_typed_struct_position_case)) >>
  rpt conj_tac >> FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC, simp[] >> NO_TAC]
QED

(* Instance (1), temporary text for assembly. *)
Theorem restore_typed_store_positions:
  compile_store_memory_typed cenv dst elem src src_ty st = ((),st') /\
  (!x. dst = Var x ==> not_fresh_at st x) /\
  (!x. src = Var x ==> not_fresh_at st x) /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  compile_state_ok st' /\
  ^restore_copy_cut fn closing r v st st' ==>
  inl_restore_redefined_before_use fn closing r {v}
Proof
  CONV_TAC (REDEPTH_CONV BETA_CONV) >> strip_tac >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks st'))` by metis_tac[externalEntryShapeTheory.compile_state_ok_all_blocks_distinct] >>
  mp_tac (cj 1 restore_typed_positions_family) >>
  simp_tac bool_ss [] >> metis_tac[]
QED

Theorem restore_derived_writer_in_window:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  inl_restore_confined fn opening a mids closing r /\
  v IN pointer_derived_vars fn {root} DELETE root ==>
  ?i. MEM i (inl_restore_interior opening a mids closing r) /\
      MEM i.inst_opcode [ADD; SUB; ASSIGN] /\ MEM v i.inst_outputs
Proof
  strip_tac >>
  `(EL r closing.bb_instructions).inst_opcode = SETFMP /\
    !i. MEM i (inl_restore_interior opening a mids closing r) ==>
        i.inst_opcode <> PHI` by
    fs[extend_restore_ok_def, LET_THM, inl_restore_interior_def, EVERY_MEM] >>
  `!i u. MEM i (fn_insts fn) /\ u IN pointer_derived_vars fn {root} /\
       MEM (Var u) i.inst_operands /\ is_pointer_preserving_op i.inst_opcode ==>
       MEM i (inl_restore_interior opening a mids closing r) /\
       MEM i.inst_opcode [ADD; SUB; ASSIGN]` by
    (rpt strip_tac >>
     gvs[inl_restore_confined_def] >>
     `i <> EL r closing.bb_instructions` by
       (strip_tac >> gvs[is_pointer_preserving_op_def]) >>
     `MEM i (inl_restore_interior opening a mids closing r)` by metis_tac[] >>
     simp[] >> Cases_on `i.inst_opcode` >> gvs[is_pointer_preserving_op_def]) >>
  `!u. u IN pointer_derived_vars fn {root} ==>
    u IN pointer_derived_vars fn {root} /\
    (u = root \/ ?i. MEM i (inl_restore_interior opening a mids closing r) /\
        MEM i.inst_opcode [ADD; SUB; ASSIGN] /\ MEM u i.inst_outputs)` by
    (ho_match_mp_tac pointer_derived_vars_induction >>
     simp_tac bool_ss [FINITE_SING, IN_SING] >> conj_tac
     >- metis_tac[pointer_derived_vars_roots, FINITE_SING, IN_SING, SUBSET_DEF] >>
     rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> conj_tac
     >- metis_tac[pointer_derived_vars_edge, FINITE_SING] >>
     disj2_tac >> qexists_tac `i` >> metis_tac[]) >>
  fs[IN_DELETE] >> metis_tac[]
QED

Overload restore_extend_instruction_scope =
``
  \fn st st'.
    (!i. MEM i (added_insts st st') ==> MEM i (fn_insts fn)) /\
    (!i. MEM i (fn_insts fn) /\ ~MEM i (added_insts st st') ==>
      shape_inst_names (\v. not_fresh_at st v \/ ~not_fresh_at st' v) i)
``

val restore_extend_cut = ``
  \fn opening a closing r st st'.
    compile_state_ok st /\ fn_has_code st st' fn /\
    MEM (EL a opening.bb_instructions) (added_insts st st') /\
    MEM (EL r closing.bb_instructions) (added_insts st st') /\
    restore_extend_instruction_scope fn st st'
``;

Triviality restore_extend_run_critical_unique:
  compile_state_ok st /\
  compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') /\
  (opc = DALLOCA \/ opc = SETFMP) /\
  MEM i (added_insts st st') /\ i.inst_opcode = opc /\
  MEM j (added_insts st st') /\ j.inst_opcode = opc ==>
  i = j
Proof
  strip_tac >> drule_all_then strip_assume_tac peak_extend_run_boundaries >>
  rename1 `emit_op ADD [Lit 32w; _] _ = (total_op,before_alloc)` >>
  `!u. MEM u (added_insts st before_alloc ++ added_insts after_alloc before_restore) ==>
       u.inst_opcode <> DALLOCA /\ u.inst_opcode <> SETFMP` by
    (fs[peak_copy_step_def, EVERY_MEM, MEM_APPEND] >> metis_tac[]) >>
  `!u. MEM u (added_insts st st') /\ u.inst_opcode = opc ==>
       u = if opc = DALLOCA then
         mk_inst before_alloc.cs_next_id DALLOCA [total_op]
           [STRING #"%" (toString before_alloc.cs_next_var)]
       else mk_inst before_restore.cs_next_id SETFMP
              [Var (STRING #"%" (toString before_alloc.cs_next_var))] []` by
    (gen_tac >> qpat_x_assum `!u. MEM u _ ==> _` (qspec_then `u` mp_tac) >>
     qpat_assum `added_insts st st' = _` (fn eq => simp[eq, MEM_APPEND, MEM]) >>
     strip_tac >> strip_tac >> gvs[mk_inst_def] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem restore_extend_opening_unique:
  compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') /\
  ^restore_extend_cut fn opening a closing r st st' /\ wf_function fn /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  extend_restore_ok fn.fn_blocks other b extra closing r ==>
  other = opening /\ b = a
Proof
  BETA_TAC >> strip_tac >>
  `?root.
    (EL a opening.bb_instructions).inst_outputs = [root] /\
    (EL b other.bb_instructions).inst_outputs = [root] /\
    (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
    (EL b other.bb_instructions).inst_opcode = DALLOCA /\
    MEM opening fn.fn_blocks /\ MEM other fn.fn_blocks /\
    a < LENGTH opening.bb_instructions /\ b < LENGTH other.bb_instructions` by
    (fs[extend_restore_ok_def, LET_THM] >> metis_tac[CONS_11, venomStateTheory.operand_11]) >>
  pop_assum strip_assume_tac >>
  `~not_fresh_at st root /\ not_fresh_at st' root` by
    (drule_all peak_extend_root_interval >> simp[]) >>
  `MEM (EL b other.bb_instructions) (fn_insts fn)` by
    (simp_tac bool_ss [fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat,
                       MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[EL_MEM]) >>
  `MEM (EL b other.bb_instructions) (added_insts st st')` by
    (CCONTR_TAC >>
     qpat_assum `!i. MEM i (fn_insts fn) /\ ~MEM i (added_insts st st') ==> _`
       (qspec_then `EL b other.bb_instructions` mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (mp_tac o CONJUNCT2 o REWRITE_RULE [shape_inst_names_def]) >>
     fs[]) >>
  `EL b other.bb_instructions = EL a opening.bb_instructions` by
    (irule (Q.INST [`opc` |-> `DALLOCA`] restore_extend_run_critical_unique) >>
     asm_rewrite_tac[] >>
     qexistsl_tac [`cap`,`cenv`,`dst`,`elem`,`loc`,`src_ty`,`src_vv`,`st`,`st'`] >>
     asm_rewrite_tac[]) >>
  irule fn_inst_ids_distinct_position_unique >> asm_rewrite_tac[] >>
  qexists_tac `fn` >>
  fs[wf_function_def]
QED

Triviality restore_word_copy_path:
  compile_word_copy_loop_base src dst cnt ld sd ctor imm st = (out,st') /\
  fn_has_code st st' fn ==>
  RTC (fn_succ fn) st.cs_current_bb st'.cs_current_bb
Proof
  strip_tac >> drule_then strip_assume_tac word_copy_emitted_edges >>
  `!entry next succs.
    MEM (entry,succs) (MAP (\bb. (bb.bb_label,bb_succs bb)) (REVERSE (emitted_blocks st st'))) /\
    MEM next succs ==> fn_succ fn entry next` by
    (simp[MEM_MAP, fn_succ_def, PULL_EXISTS] >> fs[fn_has_code_def] >> metis_tac[]) >>
  qabbrev_tac `header = fresh_label_output "wcopy_cond" st.cs_next_label` >>
  `fn_succ fn st.cs_current_bb header /\ fn_succ fn header st'.cs_current_bb` by
    (conj_tac >> first_x_assum irule >| [qexists_tac `[header]`,
       qexists_tac `[fresh_label_output "wcopy_body" (st.cs_next_label + 1);st'.cs_current_bb]`] >>
     simp[Abbr `header`]) >>
  metis_tac[RTC_SINGLE, RTC_TRANS]
QED

Triviality restore_extend_stage_path:
  stage_extend_source cenv src src_ty elem st = (scratch,st') /\ fn_has_code st st' fn ==>
  RTC (fn_succ fn) st.cs_current_bb st'.cs_current_bb
Proof
  Cases_on `src_ty = elem`
  >- (simp[stage_extend_source_def, LET_THM, compile_alloc_dynamic_def,
           compile_copy_memory_dynamic_def, emit_op_def, emit_void_def, emit_def,
           comp_bind_def, comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def] >>
      strip_tac >> gvs[]) >>
  strip_tac >> drule_all_then strip_assume_tac extend_stage_widened_cuts >>
  rename1 `begin_slot_loop _ _ before_loop = (slot_loop,body_st)` >>
  PairCases_on `slot_loop` >> gvs[] >>
  `st.cs_current_bb = before_loop.cs_current_bb` by
    (qpat_assum `emit_op MLOAD [src] st = _` (assume_tac o MATCH_MP emit_op_same_blocks) >>
     imp_res_tac emit_op_same_blocks >> imp_res_tac emit_void_same_blocks >>
     qpat_assum `compile_alloc_dynamic _ _ = _`
       (assume_tac o MATCH_MP emit_op_same_blocks o REWRITE_RULE [compile_alloc_dynamic_def]) >>
     fs[same_blocks_def] >> metis_tac[]) >>
  `cs_extends before_loop body_st /\ cs_extends after_copy st'` by
    metis_tac[ci_mono_slot_loops, ci_mono_def, pairTheory.SND] >>
  `cs_extends body_st after_src_off /\ cs_extends after_src_off after_dst_off /\
   cs_extends after_dst_off after_src_elem /\ cs_extends after_src_elem before_copy` by
    metis_tac[ci_mono_emit_op, ci_mono_def, pairTheory.SND] >>
  `cs_extends before_copy after_copy` by
    metis_tac[cj 1 ci_mono_typed_memory_family, ci_mono_def, pairTheory.SND] >>
  `cs_extends body_st st'` by metis_tac[cs_extends_trans] >>
  drule_all slot_loop_exit_path >> simp[]
QED

Triviality restore_extend_emits_hold_block:
  (emit_op opc ops st = (val_op,st') ==> st'.cs_current_bb = st.cs_current_bb) /\
  (emit_void opc ops st = ((),st') ==> st'.cs_current_bb = st.cs_current_bb) /\
  (compile_ptr_load ctor imm loc addr st = (val_op,st') ==> st'.cs_current_bb = st.cs_current_bb) /\
  (compile_ptr_store ctor imm loc addr val_op st = ((),st') ==> st'.cs_current_bb = st.cs_current_bb)
Proof
  rpt conj_tac
  >- metis_tac[emit_op_same_blocks, same_blocks_def]
  >- metis_tac[emit_void_same_blocks, same_blocks_def]
  >- metis_tac[compile_ptr_load_same_blocks, same_blocks_def] >>
  Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_ptr_store_def, compile_imm_store_word_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_op_def, emit_void_def, emit_def, fresh_id_def, fresh_var_def] >>
  strip_tac >> gvs[]
QED

Triviality restore_extend_run_exit_path:
  compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') /\
  fn_has_code st st' fn /\ unwrap_value cenv src_vv st = (src,raised) ==>
  RTC (fn_succ fn) raised.cs_current_bb st'.cs_current_bb
Proof
  strip_tac >> drule_all_then strip_assume_tac extend_array_code_cuts >>
  rename1 `stage_extend_source _ _ _ _ after_unwrap = _` >>
  `after_unwrap = raised` by metis_tac[pairTheory.PAIR_EQ] >>
  qpat_x_assum `after_unwrap = raised` SUBST_ALL_TAC >>
  `RTC (fn_succ fn) raised.cs_current_bb after_stage.cs_current_bb` by
    (drule_all restore_extend_stage_path >> simp[]) >>
  `RTC (fn_succ fn) after_dst_start.cs_current_bb after_copy.cs_current_bb` by
    (Cases_on `loc` >> gvs[] >-
       (drule_all_then strip_assume_tac extend_memory_copy_code_cuts >>
        imp_res_tac (cj 1 restore_extend_emits_hold_block) >>
        fs[compile_copy_memory_dynamic_def] >>
        imp_res_tac (cj 2 restore_extend_emits_hold_block) >> gvs[]) >>
     FIRST [drule_all copy_elements_to_slots_exit_path >> simp[],
       qpat_x_assum `emit_void INVALID _ _ = _`
         (fn th => simp[MATCH_MP (cj 2 restore_extend_emits_hold_block) th]),
       qpat_x_assum `comp_bind _ _ _ = _` mp_tac >>
       simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
       rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[] >>
       rename1 `compile_word_copy_loop_base _ _ _ _ _ _ _ loop_st = (_,after_copy)` >>
       `fn_has_code loop_st after_copy fn` by
         metis_tac[fn_has_code_split, ci_mono_emit_op, ci_mono_word_copy, ci_mono_def, pairTheory.SND] >>
       drule_all restore_word_copy_path >>
       imp_res_tac (cj 1 restore_extend_emits_hold_block) >> simp[]]) >>
  imp_res_tac (cj 1 restore_extend_emits_hold_block) >>
  imp_res_tac (cj 2 restore_extend_emits_hold_block) >>
  imp_res_tac (cj 3 restore_extend_emits_hold_block) >>
  imp_res_tac (cj 4 restore_extend_emits_hold_block) >>
  gvs[] >> metis_tac[RTC_TRANS]
QED

Triviality restore_extend_run_label_path:
  compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') /\
  compile_state_ok st /\ fn_has_code st st' fn /\ wf_function fn /\
  MEM (EL a opening.bb_instructions) (added_insts st st') /\ MEM (EL r closing.bb_instructions) (added_insts st st') /\
  extend_restore_ok fn.fn_blocks opening a mids closing r ==>
  RTC (fn_succ fn) opening.bb_label closing.bb_label
Proof
  BETA_TAC >> strip_tac >>
  drule_all_then strip_assume_tac peak_extend_run_code_endpoints >>
  rename1 `lookup_block raised.cs_current_bb fn.fn_blocks = SOME open_bb` >>
  rename1 `lookup_block st'.cs_current_bb fn.fn_blocks = SOME close_bb` >>
  rename1 `x < LENGTH open_bb.bb_instructions` >>
  rename1 `y < LENGTH close_bb.bb_instructions` >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
   a < LENGTH opening.bb_instructions /\ r < LENGTH closing.bb_instructions /\
   (EL a opening.bb_instructions).inst_opcode = DALLOCA /\
   (EL r closing.bb_instructions).inst_opcode = SETFMP` by
    fs[extend_restore_ok_def, LET_THM] >>
  `EL x open_bb.bb_instructions = EL a opening.bb_instructions /\
   EL y close_bb.bb_instructions = EL r closing.bb_instructions` by
    (conj_tac
     >| [irule (Q.INST [`opc` |-> `DALLOCA`] restore_extend_run_critical_unique),
         irule (Q.INST [`opc` |-> `SETFMP`] restore_extend_run_critical_unique)] >> simp[] >>
     qexistsl_tac [`cap`,`cenv`,`dst`,`elem`,`loc`,`src_ty`,`src_vv`,`st`,`st'`] >>
     simp[]) >>
  `open_bb = opening /\ close_bb = closing` by
    (imp_res_tac lookup_block_MEM >> fs[wf_function_def] >>
     metis_tac[fn_inst_ids_distinct_position_unique]) >>
  imp_res_tac lookup_block_label >> gvs[] >>
  drule_all restore_extend_run_exit_path >> simp[]
QED

Theorem lowered_unit_setfmp_extend_run:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bytecode
   else lower_vyper_runtime_unit_mods mods exps rpolicy) = SOME unit /\
  MEM fn unit.cu_context.ctx_functions /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
  ?opening a mids ce dst loc elem cap sty vv st st'.
    extend_restore_ok fn.fn_blocks opening a mids closing r /\
    compile_state_ok st /\ fn_has_code st st' fn /\
    compile_extend_array ce dst loc elem cap sty vv st = ((),st') /\
    MEM (EL a opening.bb_instructions) (added_insts st st') /\
    MEM (EL r closing.bb_instructions) (added_insts st st')
Proof
  strip_tac >>
  `function_dalloca_windows_with_extend_runs (K (K T)) fn` by
    (Cases_on `deploy` >> gvs[]
     >- (irule (SIMP_RULE bool_ss [] (Q.INST [`window` |-> `K (K T)`, `track` |-> `T`]
           linkedDeployDallocaWindowsTheory.lower_vyper_deploy_unit_dalloca_windows_mods_with_runs)) >>
         simp[] >> metis_tac[])
     >- (irule (SIMP_RULE bool_ss [] (Q.INST [`window` |-> `K (K T)`, `track` |-> `T`]
           linkedRuntimeDallocaWindowsTheory.lower_vyper_runtime_unit_dalloca_windows_mods_with_runs)) >>
         simp[] >> metis_tac[])) >>
  fs[] >> metis_tac[]
QED

Theorem lowered_unit_restore_extend_opening_path:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bytecode
   else lower_vyper_runtime_unit_mods mods exps rpolicy) = SOME unit /\
  (!fn. MEM fn unit.cu_context.ctx_functions ==> wf_function fn) ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==>
    !opening a mids closing r. extend_restore_ok fn.fn_blocks opening a mids closing r ==>
      RTC (fn_succ fn) opening.bb_label closing.bb_label
Proof
  rpt strip_tac >>
  `wf_function fn` by (first_x_assum drule >> simp[]) >>
  `MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
   (EL r closing.bb_instructions).inst_opcode = SETFMP` by
    fs[extend_restore_ok_def, LET_THM] >>
  drule_all_then strip_assume_tac lowered_unit_setfmp_extend_run >>
  rename1 `extend_restore_ok fn.fn_blocks run_open run_a run_mids closing r` >>
  `opening = run_open` by
    (fs[extend_restore_ok_def, LET_THM, wf_function_def] >>
     `?v. (EL a opening.bb_instructions).inst_outputs = [v] /\
          (EL run_a run_open.bb_instructions).inst_outputs = [v]` by
       metis_tac[CONS_11, venomStateTheory.operand_11] >>
     pop_assum strip_assume_tac >>
     `MEM (EL a opening.bb_instructions) (fn_insts fn) /\
      MEM (EL run_a run_open.bb_instructions) (fn_insts fn)` by
       metis_tac[venomFnInstsProofsTheory.MEM_fn_insts, EL_MEM] >>
     `FILTER (\i. MEM v i.inst_outputs) (fn_insts fn) = [EL a opening.bb_instructions]` by
       (Cases_on `deploy` >> fs[] >>
        FIRST (map (drule o BETA_RULE)
          [lowering_runtime_unique_nonassign_outputs, lowering_deploy_unique_nonassign_outputs]) >>
        disch_then (qspecl_then [`fn`, `EL a opening.bb_instructions`, `v`] mp_tac) >> simp[]) >>
     qpat_x_assum `FILTER _ _ = _` (mp_tac o Q.AP_TERM `MEM (EL run_a run_open.bb_instructions)`) >>
     gvs[MEM_FILTER] >> metis_tac[fn_inst_ids_distinct_position_unique]) >>
  asm_rewrite_tac[] >> drule_all restore_extend_run_label_path >> simp[]
QED

Triviality restore_extend_derived_after_alloc_with_use_order:
  compile_state_ok st /\
  compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') /\
  value_shape_ok (not_fresh_at st) st src_vv /\
  (!b. cenv.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  inl_restore_confined fn opening a mids closing r /\
  added_insts st st' = prefix ++ [EL a opening.bb_instructions] ++
    inl_restore_interior opening a mids closing r ++ [EL r closing.bb_instructions] ++ suffix ==>
  ?before_alloc after_alloc before_restore.
    prefix = added_insts st before_alloc /\ suffix = [] /\
    inl_restore_interior opening a mids closing r = added_insts after_alloc before_restore /\
    peak_copy_step after_alloc before_restore /\
    (!v. v IN pointer_derived_vars fn {root} DELETE root ==> ~not_fresh_at after_alloc v) /\
    (loc = LocMemory /\ src_ty = elem /\ plain_operand (not_fresh_at st) st dst ==>
     !k v. k < LENGTH (inl_restore_interior opening a mids closing r) /\
       MEM (Var v) (EL k (inl_restore_interior opening a mids closing r)).inst_operands /\
       ~not_fresh_at after_alloc v ==>
       ?j. j < k /\ MEM v (EL j (inl_restore_interior opening a mids closing r)).inst_outputs)
Proof
  strip_tac >>
  `(EL a opening.bb_instructions).inst_opcode = DALLOCA /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP` by
    fs[extend_restore_ok_def, LET_THM] >>
  qpat_x_assum `added_insts st st' = _`
    (assume_tac o SIMP_RULE bool_ss [GSYM APPEND_ASSOC, APPEND]) >>
  drule_all_then strip_assume_tac peak_extend_window_bounds_with_use_order >>
  qexistsl_tac [`before_alloc`, `after_alloc`, `before_restore`] >> simp[] >>
  gen_tac >> disch_tac >>
  mp_tac (Q.INST [`v` |-> `v`] restore_derived_writer_in_window) >>
  asm_simp_tac bool_ss [IN_DELETE, IN_SING] >> strip_tac >>
  qpat_x_assum `peak_copy_step _ _` mp_tac >>
  simp[peak_copy_step_def, EVERY_MEM, not_fresh_at_def] >> metis_tac[]
QED

Theorem restore_extend_derived_after_alloc:
  compile_state_ok st /\
  compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') /\
  value_shape_ok (not_fresh_at st) st src_vv /\
  (!b. cenv.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  inl_restore_confined fn opening a mids closing r /\
  added_insts st st' = prefix ++ [EL a opening.bb_instructions] ++
    inl_restore_interior opening a mids closing r ++ [EL r closing.bb_instructions] ++ suffix ==>
  ?before_alloc after_alloc before_restore.
    prefix = added_insts st before_alloc /\ suffix = [] /\
    inl_restore_interior opening a mids closing r = added_insts after_alloc before_restore /\
    peak_copy_step after_alloc before_restore /\
    (!v. v IN pointer_derived_vars fn {root} DELETE root ==> ~not_fresh_at after_alloc v)
Proof
  metis_tac[restore_extend_derived_after_alloc_with_use_order]
QED

Theorem restore_extend_memory_same_block_live:
  compile_state_ok st /\
  compile_extend_array cenv dst LocMemory elem cap elem src_vv st = ((),st') /\
  plain_operand (not_fresh_at st) st dst /\
  value_shape_ok (not_fresh_at st) st src_vv /\
  (!b. cenv.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  wf_function fn /\ extend_restore_ok fn.fn_blocks closing a mids closing r /\
  (EL a closing.bb_instructions).inst_outputs = [root] /\
  inl_restore_confined fn closing a mids closing r /\
  added_insts st st' = prefix ++ [EL a closing.bb_instructions] ++
    inl_restore_interior closing a mids closing r ++ [EL r closing.bb_instructions] ++ suffix /\
  v IN pointer_derived_vars fn {root} DELETE root ==>
  ^restore_live_positions fn closing r v
Proof
  strip_tac >> drule_all_then strip_assume_tac restore_extend_derived_after_alloc_with_use_order >>
  qpat_x_assum `inl_restore_interior _ _ _ _ _ = added_insts _ _` (K all_tac) >>
  qabbrev_tac `inside = inl_restore_interior closing a mids closing r` >>
  `inside = TAKE (r - SUC a) (DROP (SUC a) closing.bb_instructions)` by
    simp[Abbr `inside`, inl_restore_interior_def] >>
  `r < LENGTH closing.bb_instructions` by fs[extend_restore_ok_def, LET_THM] >>
  `lookup_block closing.bb_label fn.fn_blocks = SOME closing` by
    (irule venomExecProofsTheory.wf_lookup_block >> fs[extend_restore_ok_def]) >>
  qpat_assum `plain_operand _ st dst` (fn th =>
    qpat_x_assum `LocMemory = LocMemory /\ _ ==> !k v. _`
      (assume_tac o SIMP_RULE bool_ss [th])) >>
  `!k. a < k /\ k < r ==> k - SUC a < LENGTH inside /\
       EL (k - SUC a) inside = EL k closing.bb_instructions` by
    (rpt strip_tac >> simp[LENGTH_TAKE_EQ, LENGTH_DROP, MIN_DEF, EL_TAKE, EL_DROP] >>
     `k - SUC a + SUC a = k` by decide_tac >> simp[] >> decide_tac) >>
  qpat_x_assum `inside = TAKE _ _` (K all_tac) >>
  BETA_TAC >> qexists_tac `{(lbl,k) | lbl = closing.bb_label /\ k <= r /\
    ?j writer. j < k /\ get_instruction closing j = SOME writer /\ MEM v writer.inst_outputs}` >>
  simp[pairTheory.FORALL_PROD] >> conj_tac
  >- (simp[inl_restore_unwritten_edge_def] >> rpt strip_tac >>
      rename1 `get_instruction bb k = SOME i` >>
      Cases_on `is_terminator i.inst_opcode` >> gvs[] >>
      `j <> k` by metis_tac[optionTheory.SOME_11] >>
      goal_assum (drule_at Any) >>
      goal_assum (drule_at Any) >> decide_tac) >>
  rpt gen_tac >> disch_then strip_assume_tac >>
  drule_all restore_derived_uses_inside_window >>
  rewrite_tac[inl_restore_inside_def] >> disch_then strip_assume_tac >>
  qpat_x_assum `bb = closing` SUBST_ALL_TAC >>
  qpat_assum `lookup_block lbl fn.fn_blocks = SOME closing`
    (assume_tac o MATCH_MP venomExecProofsTheory.lookup_block_label) >>
  conj_tac >- simp[] >> conj_tac >- decide_tac >>
  qpat_assum `!k. a < k /\ k < r ==> _` (drule_all_then strip_assume_tac) >>
  `~not_fresh_at after_alloc v` by metis_tac[] >>
  `MEM (Var v) (EL (k - SUC a) inside).inst_operands` by fs[get_instruction_def] >>
  qpat_x_assum `!k v. _ ==> ?j. _` (drule_all_then strip_assume_tac) >>
  `a < j + SUC a /\ j + SUC a < k /\ j + SUC a < r` by decide_tac >>
  qexistsl_tac [`j + SUC a`, `EL j inside`] >>
  simp[get_instruction_def] >> sym_tac >>
  qpat_assum `!k. a < k /\ k < r ==> _`
    (qspec_then `j + SUC a` (fn th =>
      qpat_assum `a < j + SUC a` (fn low =>
        qpat_assum `j + SUC a < r` (fn high =>
          ACCEPT_TAC (REWRITE_RULE [arithmeticTheory.ADD_SUB]
            (CONJUNCT2 (MP th (CONJ low high))))))))
QED

val restore_extend_window_cut = ``
  \fn opening a mids closing r st st'.
    compile_state_ok st /\ fn_has_code st st' fn /\
    (?before_window after_window.
      added_insts st st' =
        before_window ++ [EL a opening.bb_instructions] ++
        inl_restore_interior opening a mids closing r ++
        [EL r closing.bb_instructions] ++ after_window) /\
    (!i. MEM i (fn_insts fn) /\ ~MEM i (added_insts st st') ==>
      shape_inst_names (\v. not_fresh_at st v \/ ~not_fresh_at st' v) i)
``;

val restore_mcopy_origin = ``\args st st' v. MEM (Var v) args \/
  ?w. MEM w (added_insts st st') /\ MEM v w.inst_outputs /\ w.inst_opcode = ADD``;
val restore_mcopy_action = ``\args (m:'a compiler) (out:'a -> operand list). !st x st'.
  m st = (x,st') ==> ci_mono st st' /\
  (!v. MEM (Var v) (out x) ==> ^restore_mcopy_origin args st st' v) /\
  !i v src len. MEM i (added_insts st st') /\ i.inst_opcode = MCOPY /\
    i.inst_operands = [Var v;src;len] ==> ^restore_mcopy_origin args st st' v``;
val restore_mcopy_action_b = inst [alpha |-> beta] restore_mcopy_action;
val restore_mcopy_operand = inst [alpha |-> ``:operand``] restore_mcopy_action;
val restore_mcopy_string = inst [alpha |-> ``:string``] restore_mcopy_action;
val restore_mcopy_unit = inst [alpha |-> ``:unit``] restore_mcopy_action;

Triviality restore_mcopy_bind:
  ^restore_mcopy_action args m out /\
  (!a. ^restore_mcopy_action_b (args ++ out a) (k a) res) ==>
  ^restore_mcopy_action_b args (comp_bind m k) res
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> Cases_on `m st` >>
  simp_tac bool_ss [comp_bind_def,pairTheory.UNCURRY] >> strip_tac >> rename1 `m st = (a,mid)` >>
  `k a mid = (x,st')` by
    (qpat_x_assum `(let (a,cs') = (m:'a compiler) st in (k:'a -> 'b compiler) a cs') = (x,st')` mp_tac >>
     asm_simp_tac bool_ss [pairTheory.UNCURRY,pairTheory.FST,pairTheory.SND,LET_THM]) >>
  qpat_x_assum `!st x st'. m st = _ ==> _` (qspecl_then [`st`,`a`,`mid`] mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum `!a st x st'. k a st = _ ==> _`
    (qspecl_then [`a`,`mid`,`x`,`st'`] mp_tac) >> simp[MEM_APPEND] >> strip_tac >>
  conj_tac >- metis_tac[ci_mono_trans] >>
  `added_insts st st' = added_insts st mid ++ added_insts mid st'`
    by metis_tac[ci_mono_def,compilerInstructionSuffixTheory.added_insts_append] >>
  asm_simp_tac bool_ss [MEM_APPEND] >> rpt strip_tac >>
  metis_tac[]
QED

Triviality restore_mcopy_emit_op:
  ^restore_mcopy_operand args (emit_op ADD ops) (\x. [x]) /\
  (opc <> MCOPY ==>
   ^restore_mcopy_operand args (emit_op opc ops) (K []))
Proof
  BETA_TAC >> conj_tac >> rpt strip_tac >>
  drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_op >>
  gvs[mk_inst_def] >> metis_tac[]
QED

Triviality restore_mcopy_emit_void_inst:
  (!v src len. opc = MCOPY /\ ops = [Var v;src;len] ==> MEM (Var v) args) ==>
  ^restore_mcopy_unit args (emit_void opc ops) (K []) /\
  ^restore_mcopy_unit args (emit_inst opc ops outs) (K [])
Proof
  BETA_TAC >> strip_tac >> conj_tac >> rpt gen_tac >> strip_tac
  >- (drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_void >> gvs[mk_inst_def] >> metis_tac[]) >>
  drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_inst >> gvs[mk_inst_def] >> metis_tac[]
QED

Triviality restore_mcopy_empty:
  ^restore_mcopy_string args fresh_var (K []) /\
  ^restore_mcopy_string args (fresh_label tag) (K []) /\
  ^restore_mcopy_string args (new_block lbl) (K [])
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (`ci_mono st st'` by metis_tac[ci_mono_fresh_var,pairTheory.SND] >>
      gvs[fresh_var_def,added_insts_def,state_insts_def,all_blocks_def,DROP_LENGTH_TOO_LONG])
  >- (drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_fresh_label >> simp[]) >>
  drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_new_block >> simp[]
QED

Triviality restore_mcopy_return:
  (!v. MEM (Var v) (out a) ==> MEM (Var v) args) ==>
  ^restore_mcopy_action args (comp_return a) out
Proof
  BETA_TAC >> rpt strip_tac >> gvs[comp_return_def,ci_mono_refl,added_insts_def] >> metis_tac[]
QED

val restore_mcopy_rules = map restore_read_normalize
  (CONJUNCTS restore_mcopy_emit_op @ map (DISCH (lhand (concl restore_mcopy_emit_void_inst)))
   (CONJUNCTS (UNDISCH restore_mcopy_emit_void_inst)) @
   CONJUNCTS restore_mcopy_empty @
   [Q.INST [`out` |-> `\x. [x]`] (INST_TYPE [alpha |-> ``:operand``] restore_mcopy_return),
    Q.INST [`out` |-> `K []`] restore_mcopy_return]);

fun RESTORE_MCOPY_SEQUENCE rules g =
  (CONV_TAC (REDEPTH_CONV BETA_CONV) >> RESTORE_MCOPY_NORMAL rules) g
and RESTORE_MCOPY_NORMAL rules (g as (_,w)) =
  let val (head,args) = strip_comb (restore_read_compiler w)
  in if same_const head ``comp_bind`` then
       let val m = hd args
           val (h,as') = strip_comb m
           val out = if (same_const h ``compile_with_byte_offset`` andalso aconv (hd as') ``dst:operand``) orelse
                        (same_const h ``emit_op`` andalso aconv (hd as') ``ADD``)
                     then `\x:operand. [x]` else `K []`
           val matched = HO_PART_MATCH (snd o dest_imp) (restore_read_normalize restore_mcopy_bind) w
           val instantiated = restore_read_normalize (Q.INST [`out` |-> out] matched)
       in (mp_tac instantiated >> impl_tac >|
           [conj_tac >| [RESTORE_MCOPY_SEQUENCE rules, gen_tac >> RESTORE_MCOPY_SEQUENCE rules],
            disch_then ACCEPT_TAC]) g end
     else (FIRST (map RESTORE_READ_APPLY (rules @ restore_mcopy_rules) @
           [FIRST_ASSUM (RESTORE_READ_APPLY o restore_read_normalize o SPEC_ALL)]) >>
           rpt (WEAKEN_TAC (can (find_term (same_const ``ci_mono``)))) >>
           simp[MEM_APPEND] >> metis_tac[]) g
  end;

Triviality restore_mcopy_offset:
  (!v. dst = Var v ==> MEM (Var v) args) ==>
  ^restore_mcopy_operand args (compile_with_byte_offset dst n) (\x. [x])
Proof
  strip_tac >> Cases_on `n = 0` >> asm_simp_tac bool_ss [compile_with_byte_offset_def,COND_CLAUSES] >>
  RESTORE_MCOPY_SEQUENCE []
QED

Triviality restore_mcopy_offset_unused:
  ^restore_mcopy_operand args (compile_with_byte_offset src n) (K [])
Proof
  Cases_on `n = 0` >> asm_simp_tac bool_ss [compile_with_byte_offset_def,COND_CLAUSES] >>
  RESTORE_MCOPY_SEQUENCE []
QED

Triviality restore_mcopy_memory:
  (!v. dst = Var v ==> MEM (Var v) args) ==>
  ^restore_mcopy_unit args (compile_copy_memory dst src n) (K [])
Proof
  strip_tac >> Cases_on `n` >> simp_tac bool_ss [compile_copy_memory_def] >>
  RESTORE_MCOPY_SEQUENCE []
QED

Triviality restore_mcopy_bytes:
  (!v. dst = Var v ==> MEM (Var v) args) ==>
  ^restore_mcopy_unit args (compile_store_bytestring src dst) (K [])
Proof
  strip_tac >> simp_tac bool_ss [compile_store_bytestring_def,flat_bytestring_copy_len] >>
  RESTORE_MCOPY_SEQUENCE []
QED

val restore_mcopy_copy_rules = map restore_read_normalize [restore_mcopy_offset,restore_mcopy_offset_unused,restore_mcopy_memory];

Triviality restore_mcopy_family:
  (!cenv dst dt src sty args. (!v. dst = Var v ==> MEM (Var v) args) ==>
    ^restore_mcopy_unit args (compile_store_memory_typed cenv dst dt src sty) (K [])) /\
  (!cenv dst src dts sts doff soff args. (!v. dst = Var v ==> MEM (Var v) args) ==>
    ^restore_mcopy_unit args (compile_typed_copy_fields cenv dst src dts sts doff soff) (K [])) /\
  (!cenv dst dt src sty n args. (!v. dst = Var v ==> MEM (Var v) args) ==>
    ^restore_mcopy_unit args (compile_copy_sarray_typed cenv dst dt src sty n) (K [])) /\
  (!cenv dst dt cap src sty args. (!v. dst = Var v ==> MEM (Var v) args) ==>
    ^restore_mcopy_unit args (compile_copy_dynarray_typed cenv dst dt cap src sty) (K [])) /\
  (!cenv dst src dfs sfs doff soff args. (!v. dst = Var v ==> MEM (Var v) args) ==>
    ^restore_mcopy_unit args (compile_struct_typed_copy cenv dst src dfs sfs doff soff) (K []))
Proof
  BETA_TAC >> ho_match_mp_tac compile_store_memory_typed_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      Cases_on `is_word_type dt`
      >- (qpat_assum `is_word_type dt` (fn th => simp_tac bool_ss [th,compile_store_memory_typed_word]) >> RESTORE_MCOPY_SEQUENCE []) >>
      Cases_on `is_bytestring_type dt /\ is_bytestring_type sty`
      >- (qpat_assum `is_bytestring_type dt /\ is_bytestring_type sty`
          (fn th => simp_tac bool_ss [th,compile_store_memory_typed_bytes]) >> RESTORE_MCOPY_SEQUENCE [restore_read_normalize restore_mcopy_bytes]) >>
      Cases_on `acyclic_struct_metadata cenv.ce_struct_fields`
      >- (qpat_assum `acyclic_struct_metadata _` (fn th => simp_tac bool_ss [th,compile_store_memory_typed_valid]) >>
          qpat_assum `~is_word_type dt` (fn th => simp_tac bool_ss [th]) >>
          qpat_assum `~(is_bytestring_type dt /\ is_bytestring_type sty)` (fn th => simp_tac bool_ss [th]) >>
          Cases_on `sty` >> simp_tac bool_ss [pairTheory.pair_case_thm,vyperASTTheory.type_case_def]
          >~ [`is_bytestring_type (ArrayT se sb)`]
          >- (Cases_on `dt` >> simp_tac bool_ss [vyperASTTheory.type_case_def]
              >~ [`is_word_type (ArrayT de db)`]
              >- (Cases_on `sb` >> Cases_on `db` >> simp_tac bool_ss [vyperASTTheory.bound_case_def] >>
                  RESTORE_SLOT_IHS >> RESTORE_MCOPY_SEQUENCE restore_mcopy_copy_rules) >> RESTORE_MCOPY_SEQUENCE restore_mcopy_copy_rules)
          >~ [`is_bytestring_type (TupleT _)`]
          >- (Cases_on `dt` >> simp_tac bool_ss [vyperASTTheory.type_case_def] >> RESTORE_SLOT_IHS >> RESTORE_MCOPY_SEQUENCE restore_mcopy_copy_rules)
          >~ [`is_bytestring_type (StructT _)`]
          >- (Cases_on `dt` >> simp_tac bool_ss [vyperASTTheory.type_case_def,LET_THM] >> RESTORE_SLOT_IHS >> RESTORE_MCOPY_SEQUENCE restore_mcopy_copy_rules) >>
          RESTORE_MCOPY_SEQUENCE restore_mcopy_copy_rules) >>
      `compile_store_memory_typed cenv dst dt src sty = emit_void INVALID []`
        by metis_tac[compile_store_memory_typed_invalid] >>
      pop_assum (fn th => PURE_REWRITE_TAC [th]) >> RESTORE_MCOPY_SEQUENCE [])
  >- (rpt gen_tac >> strip_tac >> PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >> RESTORE_MCOPY_SEQUENCE [])
  >- (rpt gen_tac >> strip_tac >> PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >> RESTORE_MCOPY_SEQUENCE [])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      simp_tac bool_ss [Once compile_store_memory_typed_def,LET_THM,comp_ignore_bind_def] >> RESTORE_SLOT_IHS >> RESTORE_MCOPY_SEQUENCE restore_mcopy_copy_rules)
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      simp_tac bool_ss [Once compile_store_memory_typed_def,LET_THM,comp_ignore_bind_def] >> IF_CASES_TAC >>
      RESTORE_SLOT_IHS >> RESTORE_MCOPY_SEQUENCE restore_mcopy_copy_rules)
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      simp_tac bool_ss [Once compile_store_memory_typed_def,LET_THM,comp_ignore_bind_def,compile_copy_memory_dynamic_def] >>
      Cases_on `type_memory_bytes cenv dt = type_memory_bytes cenv sty /\ dt = sty` >>
      first_assum (fn th => CHANGED_TAC (simp_tac bool_ss [th])) >>
      RESTORE_SLOT_IHS >> RESTORE_MCOPY_SEQUENCE restore_mcopy_copy_rules)
  >- (rpt gen_tac >> strip_tac >> PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >> RESTORE_MCOPY_SEQUENCE []) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  simp_tac bool_ss [Once compile_store_memory_typed_def,LET_THM,comp_ignore_bind_def] >>
  Cases_on `ALOOKUP sfs name` >> simp_tac bool_ss [optionTheory.option_case_def] >>
  TRY (PairCases_on `x`) >> simp_tac bool_ss [pairTheory.pair_case_thm,pairTheory.UNCURRY,pairTheory.FST,pairTheory.SND] >>
  RESTORE_SLOT_IHS >> RESTORE_MCOPY_SEQUENCE restore_mcopy_copy_rules
QED

Theorem restore_typed_store_emitted_mcopy_destinations:
  compile_state_ok st /\ acyclic_struct_metadata cenv.ce_struct_fields /\
  compile_store_memory_typed cenv dst dty src sty st = ((),st') ==>
  !i to from size.
    MEM i (added_insts st st') /\ i.inst_opcode = MCOPY /\
    i.inst_operands = [Var to;from;size] ==>
    Var to = dst \/
    ?w. MEM w (added_insts st st') /\ MEM to w.inst_outputs /\ w.inst_opcode = ADD
Proof
  strip_tac >> mp_tac (cj 1 restore_mcopy_family) >>
  disch_then (qspecl_then [`cenv`,`dst`,`dty`,`src`,`sty`,`[dst]`] mp_tac) >>
  simp[] >> metis_tac[]
QED

val restore_opcode_action = ``\P (m:'a compiler). !st x st'. m st = (x,st') ==>
  ci_mono st st' /\ EVERY (\i. P i.inst_opcode) (added_insts st st')``;
val restore_opcode_b = inst [alpha |-> beta] restore_opcode_action;
val restore_opcode_unit = inst [alpha |-> ``:unit``] restore_opcode_action;
val restore_opcode_operand = inst [alpha |-> ``:operand``] restore_opcode_action;
val restore_opcode_string = inst [alpha |-> ``:string``] restore_opcode_action;
val restore_noncopy = ``\opc. opc <> NOP /\ opc <> MCOPY``;
val restore_nonnop = ``\opc. opc <> NOP``;

Triviality restore_opcode_bind:
  ^restore_opcode_action P m /\ (!a. ^restore_opcode_b P (k a)) ==>
  ^restore_opcode_b P (comp_bind m k)
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> Cases_on `m st` >>
  simp_tac bool_ss [comp_bind_def,pairTheory.UNCURRY] >> strip_tac >> rename1 `m st = (a,mid)` >>
  `k a mid = (x,st')` by
    (qpat_x_assum `(let (a,cs') = (m:'a compiler) st in (k:'a -> 'b compiler) a cs') = (x,st')` mp_tac >>
     asm_simp_tac bool_ss [pairTheory.UNCURRY,pairTheory.FST,pairTheory.SND,LET_THM]) >>
  qpat_x_assum `!st x st'. m st = _ ==> _` (qspecl_then [`st`,`a`,`mid`] mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum `!a st x st'. k a st = _ ==> _` (qspecl_then [`a`,`mid`,`x`,`st'`] mp_tac) >> simp[] >> strip_tac >>
  `added_insts st st' = added_insts st mid ++ added_insts mid st'`
    by metis_tac[ci_mono_def,compilerInstructionSuffixTheory.added_insts_append] >>
  simp[EVERY_APPEND] >> metis_tac[ci_mono_trans]
QED

Triviality restore_opcode_primitives:
  (P opc ==> ^restore_opcode_operand P (emit_op opc ops)) /\
  (P opc ==> ^restore_opcode_unit P (emit_void opc ops)) /\
  (P opc ==> ^restore_opcode_unit P (emit_inst opc ops outs)) /\
  ^restore_opcode_string P (fresh_label tag) /\ ^restore_opcode_string P fresh_var /\
  ^restore_opcode_string P (new_block lbl) /\ ^restore_opcode_action P (comp_return a)
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (rpt strip_tac >> drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_op >> simp[mk_inst_def])
  >- (rpt strip_tac >> drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_void >> simp[mk_inst_def])
  >- (rpt strip_tac >> drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_inst >> simp[mk_inst_def])
  >- (drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_fresh_label >> simp[])
  >- (`ci_mono st st'` by metis_tac[ci_mono_fresh_var,pairTheory.SND] >>
      gvs[fresh_var_def,added_insts_def,state_insts_def,all_blocks_def,DROP_LENGTH_TOO_LONG])
  >- (drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_new_block >> simp[]) >>
  gvs[comp_return_def,ci_mono_refl,added_insts_def]
QED

(* Normalize the action view before registering the rules. *)
fun restore_opcode_inst p = restore_read_normalize o INST [``P:opcode -> bool`` |-> p];
fun restore_opcode_rules p = map (restore_opcode_inst p) (CONJUNCTS restore_opcode_primitives);
fun RESTORE_OPCODE_TAC p rules g =
  (CONV_TAC (REDEPTH_CONV BETA_CONV) >> RESTORE_OPCODE_NORMAL p rules) g
and RESTORE_OPCODE_NORMAL p rules (g as (_,w)) =
  if same_const (fst (strip_comb (restore_read_compiler w))) ``comp_bind`` then
    let val th = HO_PART_MATCH (snd o dest_imp) (restore_opcode_inst p restore_opcode_bind) w
    in (mp_tac th >> impl_tac >|
        [conj_tac >| [RESTORE_OPCODE_TAC p rules, gen_tac >> RESTORE_OPCODE_TAC p rules],
         disch_then ACCEPT_TAC]) g end
  else (FIRST (map RESTORE_READ_APPLY (map (restore_opcode_inst p) rules @ restore_opcode_rules p) @
        [FIRST_ASSUM (MATCH_ACCEPT_TAC o restore_read_normalize),
         FIRST_ASSUM (RESTORE_READ_APPLY o restore_read_normalize o SPEC_ALL)]) >> simp[]) g;

Triviality restore_opcode_ptr:
  (P ADD /\ P MLOAD /\ P SLOAD /\ P TLOAD /\ P CALLDATALOAD /\ P ILOAD /\ P DLOAD) ==>
  ^restore_opcode_operand P (compile_ptr_load ctor imm loc src)
Proof
  strip_tac >> Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
  simp_tac bool_ss [compile_ptr_load_def,compile_imm_load_word_def,COND_CLAUSES,optionTheory.option_case_def] >>
  RESTORE_OPCODE_TAC ``P:opcode -> bool`` []
QED

Triviality restore_opcode_store:
  (P ADD /\ P MSTORE /\ P SSTORE /\ P TSTORE /\ P ISTORE /\ P INVALID) ==>
  ^restore_opcode_unit P (compile_ptr_store ctor imm loc dst v)
Proof
  strip_tac >> Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
  simp_tac bool_ss [compile_ptr_store_def,compile_imm_store_word_def,COND_CLAUSES,optionTheory.option_case_def] >>
  RESTORE_OPCODE_TAC ``P:opcode -> bool`` []
QED

Theorem restore_noncopy_word_loop:
  ^restore_opcode_string ^restore_noncopy (compile_word_copy_loop_base src dst cnt dl sl ctor imm)
Proof
  Cases_on `word_scale dl = 1` >> Cases_on `word_scale sl = 1` >>
  asm_simp_tac bool_ss [compile_word_copy_loop_base_def,LET_THM,COND_CLAUSES,comp_ignore_bind_def] >>
  RESTORE_OPCODE_TAC restore_noncopy (map restore_read_normalize [restore_opcode_ptr,restore_opcode_store])
QED

Triviality restore_noncopy_basic:
  ^restore_opcode_operand ^restore_noncopy (compile_lit_byte_offset src n) /\
  ^restore_opcode_operand ^restore_noncopy (compile_bytestring_word_count src) /\
  ^restore_opcode_operand ^restore_noncopy (compile_with_byte_offset src n) /\
  ^(inst [alpha |-> ``:string # string # string``] restore_opcode_action) ^restore_noncopy (begin_slot_loop tag cnt) /\
  ^restore_opcode_unit ^restore_noncopy (end_slot_loop (counter,header,exit))
Proof
  rpt conj_tac
  >- (Cases_on `n = 0` >> Cases_on `src` >>
      asm_simp_tac bool_ss [compile_lit_byte_offset_def,COND_CLAUSES,venomStateTheory.operand_case_def] >>
      RESTORE_OPCODE_TAC restore_noncopy [])
  >- (asm_simp_tac bool_ss [compile_bytestring_word_count_def] >> RESTORE_OPCODE_TAC restore_noncopy [])
  >- (Cases_on `n = 0` >> asm_simp_tac bool_ss [compile_with_byte_offset_def,COND_CLAUSES] >>
      RESTORE_OPCODE_TAC restore_noncopy []) >>
  asm_simp_tac bool_ss [begin_slot_loop_def,end_slot_loop_def,comp_ignore_bind_def,pairTheory.pair_case_thm] >>
  RESTORE_OPCODE_TAC restore_noncopy []
QED

val restore_opcode_slot_rules = map restore_read_normalize
  (restore_noncopy_word_loop :: CONJUNCTS restore_noncopy_basic);

Theorem restore_noncopy_slots:
  (!cenv src dst ty tr. ^restore_opcode_unit ^restore_noncopy (compile_store_slots cenv src dst ty tr)) /\
  (!cenv src dst members mo so tr. ^restore_opcode_unit ^restore_noncopy (compile_store_slots_members cenv src dst members mo so tr)) /\
  (!cenv src dst ty cnt tr. ^restore_opcode_unit ^restore_noncopy (compile_copy_elements_to_slots cenv src dst ty cnt tr))
Proof
  BETA_TAC >> ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> simp_tac bool_ss [Once compile_store_slots_def,LET_THM,comp_ignore_bind_def] >>
      IF_CASES_TAC
      >- (IF_CASES_TAC >> Cases_on `tr` >> simp_tac bool_ss [COND_CLAUSES,
            compile_memory_to_storage_def,compile_memory_to_transient_def,
            compile_word_copy_loop_def,compile_word_copy_loop_op_def,comp_ignore_bind_def] >>
          RESTORE_OPCODE_TAC restore_noncopy restore_opcode_slot_rules) >>
      IF_CASES_TAC
      >- (Cases_on `tr` >> simp_tac bool_ss [COND_CLAUSES,compile_word_copy_loop_op_def] >>
          RESTORE_OPCODE_TAC restore_noncopy restore_opcode_slot_rules) >>
      IF_CASES_TAC >- RESTORE_OPCODE_TAC restore_noncopy restore_opcode_slot_rules >>
      Cases_on `ty` >> simp_tac bool_ss [vyperASTTheory.type_case_def]
      >~ [`is_abi_dynamic _ (ArrayT elem bd)`]
      >- (Cases_on `bd` >> Cases_on `tr` >> simp_tac bool_ss [vyperASTTheory.bound_case_def,comp_ignore_bind_def,COND_CLAUSES] >>
          RESTORE_SLOT_IHS >> RESTORE_OPCODE_TAC restore_noncopy restore_opcode_slot_rules) >>
      RESTORE_SLOT_IHS >> RESTORE_OPCODE_TAC restore_noncopy restore_opcode_slot_rules)
  >- (simp_tac bool_ss [Once compile_store_slots_def] >> RESTORE_OPCODE_TAC restore_noncopy [])
  >- (rpt gen_tac >> strip_tac >> simp_tac bool_ss [Once compile_store_slots_def,comp_ignore_bind_def] >>
      RESTORE_OPCODE_TAC restore_noncopy restore_opcode_slot_rules) >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (fn th =>
    case strip_forall (concl th) of
      ([mem,_,_,loop,_,_],body) =>
        (case strip_conj (lhand body) of
           [eq1,eq2,eq3] =>
             let val size = rhs eq1
             in assume_tac (SIMP_RULE bool_ss []
               (SPECL [size,subst [mem |-> size] (rhs eq2),rhs eq3,loop] th)) end
         | _ => NO_TAC)
    | _ => NO_TAC) >>
  simp_tac bool_ss [Once compile_store_slots_def,begin_slot_loop_def,end_slot_loop_def,
    LET_THM,comp_ignore_bind_def,comp_bind_assoc,fragFuelTheory.comp_bind_return,pairTheory.UNCURRY,pairTheory.FST] >>
  RESTORE_OPCODE_TAC restore_noncopy restore_opcode_slot_rules
QED

Triviality restore_noncopy_imm_copy:
  !n src dst off. ^restore_opcode_unit ^restore_noncopy (compile_imm_copy_to_memory ctor imm src dst n off)
Proof
  Induct >> rpt gen_tac >> simp_tac bool_ss [compile_imm_copy_to_memory_def,comp_ignore_bind_def] >>
  PURE_REWRITE_TAC [GSYM (cj 5 compile_ptr_load_def)] >>
  RESTORE_OPCODE_TAC restore_noncopy (restore_opcode_ptr :: restore_opcode_slot_rules)
QED

Triviality restore_noncopy_ensure_memory:
  ^restore_opcode_operand ^restore_noncopy (compile_ensure_in_memory src loc bytes words ctor imm)
Proof
  Cases_on `loc` >> Cases_on `words = 1` >>
  asm_simp_tac bool_ss [compile_ensure_in_memory_def,compile_alloc_buffer_def,
    compile_storage_to_memory_def,compile_transient_to_memory_def,
    compile_word_copy_loop_def,compile_word_copy_loop_op_def,LET_THM,COND_CLAUSES,
    compileEnvTheory.data_location_case_def,comp_ignore_bind_def] >>
  RESTORE_OPCODE_TAC restore_noncopy (restore_noncopy_imm_copy :: restore_opcode_slot_rules)
QED

Theorem restore_noncopy_unwrap:
  ^restore_opcode_operand ^restore_noncopy (unwrap_value ce vv)
Proof
  Cases_on `vv` >> simp_tac bool_ss [exprLoweringTheory.unwrap_value_def]
  >- RESTORE_OPCODE_TAC restore_noncopy [] >>
  IF_CASES_TAC >- RESTORE_OPCODE_TAC restore_noncopy [restore_opcode_ptr] >>
  Cases_on `p.ptr_location` >> simp_tac bool_ss [compileEnvTheory.data_location_case_def,LET_THM] >>
  RESTORE_OPCODE_TAC restore_noncopy [restore_noncopy_ensure_memory]
QED

Theorem restore_noncopy_mcopy_action:
  ^restore_opcode_action ^restore_noncopy m ==> ^restore_mcopy_action args m (K [])
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >> fs[EVERY_MEM] >> metis_tac[]
QED

Theorem restore_noncopy_nonnop_action:
  ^restore_opcode_action ^restore_noncopy m ==> ^restore_opcode_action ^restore_nonnop m
Proof
  BETA_TAC >> simp[EVERY_MEM] >> metis_tac[]
QED


Triviality restore_nonnop_memory:
  ^restore_opcode_unit ^restore_nonnop (compile_copy_memory dst src n) /\
  ^restore_opcode_unit ^restore_nonnop (compile_copy_memory_dynamic dst src len) /\
  ^restore_opcode_unit ^restore_nonnop (compile_store_bytestring src dst)
Proof
  rpt conj_tac
  >- (Cases_on `n` >> simp_tac bool_ss [compile_copy_memory_def] >> RESTORE_OPCODE_TAC restore_nonnop [])
  >- (simp_tac bool_ss [compile_copy_memory_dynamic_def] >> RESTORE_OPCODE_TAC restore_nonnop []) >>
  simp_tac bool_ss [compile_store_bytestring_def,flat_bytestring_copy_len] >> RESTORE_OPCODE_TAC restore_nonnop []
QED

Triviality restore_noncopy_latch:
  ^restore_opcode_unit ^restore_noncopy (end_slot_loop (l:string # string # string))
Proof
  PairCases_on `l` >> MATCH_ACCEPT_TAC (cj 5 restore_noncopy_basic)
QED

val restore_nonnop_rules = map restore_read_normalize (CONJUNCTS restore_nonnop_memory @
  map (MATCH_MP (restore_read_normalize restore_noncopy_nonnop_action) o restore_read_normalize o SPEC_ALL)
    (CONJUNCTS restore_noncopy_basic @ CONJUNCTS restore_noncopy_slots @
     [restore_noncopy_word_loop,restore_noncopy_unwrap,restore_noncopy_latch]));

Triviality restore_nonnop_typed_family:
  (!cenv dst dt src sty.
    ^restore_opcode_unit ^restore_nonnop (compile_store_memory_typed cenv dst dt src sty)) /\
  (!cenv dst src dts sts doff soff.
    ^restore_opcode_unit ^restore_nonnop (compile_typed_copy_fields cenv dst src dts sts doff soff)) /\
  (!cenv dst dt src sty n.
    ^restore_opcode_unit ^restore_nonnop (compile_copy_sarray_typed cenv dst dt src sty n)) /\
  (!cenv dst dt cap src sty.
    ^restore_opcode_unit ^restore_nonnop (compile_copy_dynarray_typed cenv dst dt cap src sty)) /\
  (!cenv dst src dfs sfs doff soff.
    ^restore_opcode_unit ^restore_nonnop (compile_struct_typed_copy cenv dst src dfs sfs doff soff))
Proof
  BETA_TAC >> ho_match_mp_tac compile_store_memory_typed_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >>
      Cases_on `is_word_type dt`
      >- (qpat_assum `is_word_type dt` (fn th => simp_tac bool_ss [th,compile_store_memory_typed_word]) >> RESTORE_OPCODE_TAC restore_nonnop restore_nonnop_rules) >>
      Cases_on `is_bytestring_type dt /\ is_bytestring_type sty`
      >- (qpat_assum `is_bytestring_type dt /\ is_bytestring_type sty`
          (fn th => simp_tac bool_ss [th,compile_store_memory_typed_bytes]) >> RESTORE_OPCODE_TAC restore_nonnop restore_nonnop_rules) >>
      Cases_on `acyclic_struct_metadata cenv.ce_struct_fields`
      >- (qpat_assum `acyclic_struct_metadata _` (fn th => simp_tac bool_ss [th,compile_store_memory_typed_valid]) >>
          qpat_assum `~is_word_type dt` (fn th => simp_tac bool_ss [th]) >>
          qpat_assum `~(is_bytestring_type dt /\ is_bytestring_type sty)` (fn th => simp_tac bool_ss [th]) >>
          Cases_on `sty` >> simp_tac bool_ss [pairTheory.pair_case_thm,vyperASTTheory.type_case_def]
          >~ [`is_bytestring_type (ArrayT se sb)`]
          >- (Cases_on `dt` >> simp_tac bool_ss [vyperASTTheory.type_case_def]
              >~ [`is_word_type (ArrayT de db)`]
              >- (Cases_on `sb` >> Cases_on `db` >> simp_tac bool_ss [vyperASTTheory.bound_case_def] >>
                  RESTORE_SLOT_IHS >> RESTORE_OPCODE_TAC restore_nonnop restore_nonnop_rules) >> RESTORE_OPCODE_TAC restore_nonnop restore_nonnop_rules)
          >~ [`is_bytestring_type (TupleT _)`]
          >- (Cases_on `dt` >> simp_tac bool_ss [vyperASTTheory.type_case_def] >> RESTORE_SLOT_IHS >> RESTORE_OPCODE_TAC restore_nonnop restore_nonnop_rules)
          >~ [`is_bytestring_type (StructT _)`]
          >- (Cases_on `dt` >> simp_tac bool_ss [vyperASTTheory.type_case_def,LET_THM] >> RESTORE_SLOT_IHS >> RESTORE_OPCODE_TAC restore_nonnop restore_nonnop_rules) >>
          RESTORE_OPCODE_TAC restore_nonnop restore_nonnop_rules) >>
      `compile_store_memory_typed cenv dst dt src sty = emit_void INVALID []`
        by metis_tac[compile_store_memory_typed_invalid] >>
      pop_assum (fn th => PURE_REWRITE_TAC [th]) >> RESTORE_OPCODE_TAC restore_nonnop restore_nonnop_rules)
  >- (PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >> RESTORE_OPCODE_TAC restore_nonnop restore_nonnop_rules)
  >- (PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >> RESTORE_OPCODE_TAC restore_nonnop restore_nonnop_rules)
  >- (rpt gen_tac >> strip_tac >>
      simp_tac bool_ss [Once compile_store_memory_typed_def,LET_THM,comp_ignore_bind_def] >> RESTORE_SLOT_IHS >> RESTORE_OPCODE_TAC restore_nonnop restore_nonnop_rules)
  >- (rpt gen_tac >> strip_tac >>
      simp_tac bool_ss [Once compile_store_memory_typed_def,LET_THM,comp_ignore_bind_def] >> IF_CASES_TAC >>
      RESTORE_SLOT_IHS >> RESTORE_OPCODE_TAC restore_nonnop restore_nonnop_rules)
  >- (rpt gen_tac >> strip_tac >>
      simp_tac bool_ss [Once compile_store_memory_typed_def,LET_THM,comp_ignore_bind_def,compile_copy_memory_dynamic_def] >>
      Cases_on `type_memory_bytes cenv dt = type_memory_bytes cenv sty /\ dt = sty` >>
      first_assum (fn th => CHANGED_TAC (simp_tac bool_ss [th])) >>
      RESTORE_SLOT_IHS >> RESTORE_OPCODE_TAC restore_nonnop restore_nonnop_rules)
  >- (PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >> RESTORE_OPCODE_TAC restore_nonnop restore_nonnop_rules) >>
  rpt gen_tac >> strip_tac >>
  simp_tac bool_ss [Once compile_store_memory_typed_def,LET_THM,comp_ignore_bind_def] >>
  Cases_on `ALOOKUP sfs name` >> simp_tac bool_ss [optionTheory.option_case_def] >>
  TRY (PairCases_on `x`) >> simp_tac bool_ss [pairTheory.pair_case_thm,pairTheory.UNCURRY,pairTheory.FST,pairTheory.SND] >>
  RESTORE_SLOT_IHS >> RESTORE_OPCODE_TAC restore_nonnop restore_nonnop_rules
QED


Triviality restore_extend_nonnop:
  ^restore_opcode_unit ^restore_nonnop (compile_extend_array ce dst loc elem cap sty vv)
Proof
  Cases_on `loc` >> Cases_on `sty = elem` >>
  asm_simp_tac bool_ss [compile_extend_array_def,stage_extend_source_def,compile_alloc_dynamic_def,
    LET_THM,COND_CLAUSES,compileEnvTheory.data_location_case_def,comp_ignore_bind_def,
    comp_bind_assoc,fragFuelTheory.comp_bind_return,pairTheory.UNCURRY] >>
  RESTORE_OPCODE_TAC restore_nonnop (restore_nonnop_rules @ CONJUNCTS restore_nonnop_typed_family @
    [restore_opcode_ptr,restore_opcode_store])
QED

val restore_extend_mcopy_origin = ``\args st st' v. MEM (Var v) args \/
  ?w. MEM w (added_insts st st') /\ MEM v w.inst_outputs /\
    (w.inst_opcode = ADD \/ w.inst_opcode = DALLOCA)``;
val restore_extend_mcopy_action = ``\args (m:'a compiler) (out:'a -> operand list). !st x st'.
  m st = (x,st') ==> ci_mono st st' /\
  (!v. MEM (Var v) (out x) ==> ^restore_extend_mcopy_origin args st st' v) /\
  !i v src len. MEM i (added_insts st st') /\ i.inst_opcode = MCOPY /\
    i.inst_operands = [Var v;src;len] ==> ^restore_extend_mcopy_origin args st st' v``;
val restore_extend_mcopy_b = inst [alpha |-> beta] restore_extend_mcopy_action;
val restore_extend_mcopy_unit = inst [alpha |-> ``:unit``] restore_extend_mcopy_action;
val restore_extend_mcopy_operand = inst [alpha |-> ``:operand``] restore_extend_mcopy_action;

Triviality restore_extend_mcopy_lift:
  ^restore_mcopy_action args m out ==> ^restore_extend_mcopy_action args m out
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >> metis_tac[]
QED

Triviality restore_extend_mcopy_alloc:
  ^restore_extend_mcopy_operand args (emit_op DALLOCA ops) (\x. [x])
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac compilerInstructionSuffixTheory.added_insts_emit_op >>
  gvs[mk_inst_def] >> metis_tac[]
QED

Triviality restore_extend_mcopy_bind:
  ^restore_extend_mcopy_action args m out /\
  (!a. ^restore_extend_mcopy_b (args ++ out a) (k a) res) ==>
  ^restore_extend_mcopy_b args (comp_bind m k) res
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> Cases_on `m st` >>
  simp_tac bool_ss [comp_bind_def,pairTheory.UNCURRY] >> strip_tac >> rename1 `m st = (a,mid)` >>
  `k a mid = (x,st')` by
    (qpat_x_assum `(let (a,cs') = (m:'a compiler) st in (k:'a -> 'b compiler) a cs') = (x,st')` mp_tac >>
     asm_simp_tac bool_ss [pairTheory.UNCURRY,pairTheory.FST,pairTheory.SND,LET_THM]) >>
  qpat_x_assum `!st x st'. m st = _ ==> _` (qspecl_then [`st`,`a`,`mid`] mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum `!a st x st'. k a st = _ ==> _`
    (qspecl_then [`a`,`mid`,`x`,`st'`] mp_tac) >> simp[MEM_APPEND] >> strip_tac >>
  conj_tac >- metis_tac[ci_mono_trans] >>
  `added_insts st st' = added_insts st mid ++ added_insts mid st'`
    by metis_tac[ci_mono_def,compilerInstructionSuffixTheory.added_insts_append] >>
  asm_simp_tac bool_ss [MEM_APPEND] >> rpt strip_tac >>
  metis_tac[]
QED

val restore_extend_mcopy_rules = map restore_read_normalize [restore_extend_mcopy_alloc,
  Q.INST [`out` |-> `K []`] restore_extend_mcopy_lift,
  Q.INST [`out` |-> `\x. [x]`] (INST_TYPE [alpha |-> ``:operand``] restore_extend_mcopy_lift)];
fun RESTORE_EXTEND_MCOPY_TAC rules g =
  (CONV_TAC (REDEPTH_CONV BETA_CONV) >> RESTORE_EXTEND_MCOPY_NORMAL rules) g
and RESTORE_EXTEND_MCOPY_NORMAL rules (g as (_,w)) =
  let val (head,args) = strip_comb (restore_read_compiler w)
  in if same_const head ``comp_bind`` then
       let val (h,as') = strip_comb (hd args)
           val out = if same_const h ``emit_op`` andalso
                        (aconv (hd as') ``ADD`` orelse aconv (hd as') ``DALLOCA``)
                     then `\x:operand. [x]` else `K []`
           val matched = HO_PART_MATCH (snd o dest_imp) (restore_read_normalize restore_extend_mcopy_bind) w
           val instantiated = restore_read_normalize (Q.INST [`out` |-> out] matched)
       in (mp_tac instantiated >> impl_tac >|
           [conj_tac >| [RESTORE_EXTEND_MCOPY_TAC rules, gen_tac >> RESTORE_EXTEND_MCOPY_TAC rules],
            disch_then ACCEPT_TAC]) g end
     else (FIRST [MATCH_ACCEPT_TAC (hd restore_extend_mcopy_rules),
           FIRST (map RESTORE_READ_APPLY (tl restore_extend_mcopy_rules)) >> RESTORE_MCOPY_SEQUENCE rules]) g
  end;

Triviality restore_mcopy_dynamic:
  (!v. dst = Var v ==> MEM (Var v) args) ==>
  ^restore_mcopy_unit args (compile_copy_memory_dynamic dst src len) (K [])
Proof
  strip_tac >> simp_tac bool_ss [compile_copy_memory_dynamic_def] >> RESTORE_MCOPY_SEQUENCE []
QED

Triviality restore_extend_mcopy_ptrs:
  ^restore_mcopy_operand args (compile_ptr_load ctor imm loc src) (K []) /\
  ^restore_mcopy_unit args (compile_ptr_store ctor imm loc dst v) (K [])
Proof
  CONV_TAC (REDEPTH_CONV BETA_CONV) >> conj_tac >>
  RESTORE_READ_APPLY (restore_read_normalize restore_noncopy_mcopy_action) >>
  RESTORE_OPCODE_TAC restore_noncopy [restore_opcode_ptr,restore_opcode_store]
QED

val restore_extend_copy_rules = map restore_read_normalize
  (map SPEC_ALL (CONJUNCTS restore_mcopy_family) @ CONJUNCTS restore_extend_mcopy_ptrs @ [restore_mcopy_dynamic] @
   map (MATCH_MP (restore_read_normalize restore_noncopy_mcopy_action) o restore_read_normalize o SPEC_ALL)
      (CONJUNCTS restore_noncopy_basic @ CONJUNCTS restore_noncopy_slots @
       [restore_noncopy_word_loop,restore_noncopy_unwrap,restore_noncopy_latch]));

Triviality restore_extend_mcopy_all:
  ^restore_extend_mcopy_unit [] (compile_extend_array ce dst loc elem cap sty vv) (K [])
Proof
  Cases_on `loc` >> Cases_on `sty = elem` >>
  asm_simp_tac bool_ss [compile_extend_array_def,stage_extend_source_def,compile_alloc_dynamic_def,
    LET_THM,COND_CLAUSES,compileEnvTheory.data_location_case_def,comp_ignore_bind_def,
    comp_bind_assoc,fragFuelTheory.comp_bind_return,pairTheory.UNCURRY] >>
  RESTORE_EXTEND_MCOPY_TAC restore_extend_copy_rules
QED

Theorem restore_extend_emitted_mcopy_writers:
  compile_state_ok st /\ acyclic_struct_metadata cenv.ce_struct_fields /\
  compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') ==>
  EVERY (\i. i.inst_opcode <> NOP /\
    (i.inst_opcode = MCOPY ==>
      !to from size. i.inst_operands = [Var to;from;size] ==>
        ?w. MEM w (added_insts st st') /\ MEM to w.inst_outputs /\
          (w.inst_opcode = ADD \/ w.inst_opcode = DALLOCA))) (added_insts st st')
Proof
  strip_tac >>
  qpat_assum `compile_extend_array _ _ _ _ _ _ _ _ = _` (fn run =>
    mp_tac (MATCH_MP (SPEC_ALL (restore_read_normalize restore_extend_mcopy_all)) run) >>
    mp_tac (MATCH_MP (SPEC_ALL (restore_read_normalize restore_extend_nonnop)) run)) >>
  simp[EVERY_MEM] >> rpt strip_tac >> metis_tac[]
QED

Theorem restore_extend_confined_by_names:
  compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') /\
  plain_operand (not_fresh_at st) st dst /\
  value_shape_ok (not_fresh_at st) st src_vv /\
  (!b. cenv.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
  ^restore_extend_window_cut fn opening a mids closing r st st' /\
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] ==>
  inl_restore_confined fn opening a mids closing r
Proof
  BETA_TAC >> strip_tac >>
  `(EL a opening.bb_instructions).inst_opcode = DALLOCA /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP` by
    fs[extend_restore_ok_def, LET_THM] >>
  `MEM (EL a opening.bb_instructions) (added_insts st st')` by fs[MEM_APPEND] >>
  qpat_assum `added_insts st st' = _`
    (assume_tac o SIMP_RULE bool_ss [GSYM APPEND_ASSOC, APPEND]) >>
  drule_all_then strip_assume_tac peak_extend_window_names_with_use_order >>
  qabbrev_tac `inside = inl_restore_interior opening a mids closing r` >>
  qabbrev_tac `names = {v | ~not_fresh_at before_alloc v /\ not_fresh_at st' v}` >>
  `root IN names` by
    (`not_fresh_at st' root` by metis_tac[peak_extend_root_interval] >>
     fs[Abbr `names`, not_fresh_at_def] >>
     qexists_tac `before_alloc.cs_next_var` >> simp[]) >>
  `!i v. MEM i (fn_insts fn) /\ ~MEM i (added_insts st st') /\ v IN names ==> ~MEM (Var v) i.inst_operands` by
    (fs[Abbr `names`, EVERY_MEM, shape_inst_names_def] >>
     metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]) >>
  `!i v. MEM i before_window /\ v IN names ==> ~MEM (Var v) i.inst_operands` by
    (fs[Abbr `names`, EVERY_MEM, shape_inst_names_def] >> metis_tac[]) >>
  `!v. v IN names ==> ~MEM (Var v) (EL a opening.bb_instructions).inst_operands` by
    (fs[Abbr `names`] >> metis_tac[]) >>
  `!i. MEM i (fn_insts fn) /\ ~MEM i inside /\
        i <> EL r closing.bb_instructions ==>
      !v. v IN names ==> ~MEM (Var v) i.inst_operands` by
    (rpt strip_tac >> Cases_on `MEM i (added_insts st st')`
     >- (qpat_assum `added_insts st st' = _` (fn eq =>
           qpat_x_assum `MEM i (added_insts st st')`
             (mp_tac o REWRITE_RULE [eq, MEM_APPEND, MEM])) >>
         fs[] >> metis_tac[]) >>
     metis_tac[]) >>
  `pointer_derived_vars fn {root} SUBSET names` by
    (irule ptr_derived_least >> simp[] >> rpt strip_tac >>
     `MEM inst inside` by
       (spose_not_then assume_tac >>
        `inst <> EL r closing.bb_instructions` by
          (strip_tac >> gvs[is_pointer_preserving_op_def]) >> metis_tac[]) >>
     fs[Abbr `names`] >> metis_tac[]) >>
  simp[inl_restore_confined_def] >>
  fs[Abbr `inside`, SUBSET_DEF] >> metis_tac[]
QED

Triviality restore_window_child_targets:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\ opening <> closing /\
  MEM i (fn_insts fn) /\ MEM lbl (extend_window_targets i) /\
  lbl IN closing.bb_label INSERT set (MAP (\b. b.bb_label) mids) ==>
  MEM i (inl_restore_interior opening a mids closing r)
Proof
  strip_tac >>
  `?bb k. MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions /\
    EL k bb.bb_instructions = i` by
    (fs[fn_insts_def, venomFnInstsProofsTheory.fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
     metis_tac[MEM_EL]) >>
  `MEM lbl (extend_window_targets (EL k bb.bb_instructions))` by simp[] >>
  drule_all_then strip_assume_tac restore_window_incoming >>
  gvs[inl_restore_interior_def, MEM_APPEND, MEM_FLAT, MEM_MAP, PULL_EXISTS, MEM_DROP] >>
  FIRST
    [disj1_tac >> disj1_tac >> qexists_tac `k - SUC a` >>
     `k - SUC a + SUC a = k` by decide_tac >> simp[],
     disj1_tac >> disj2_tac >> qexists_tac `bb` >> simp[EL_MEM]]
QED

Theorem restore_copy_cut_from_window:
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  inl_restore_confined fn opening a mids closing r /\
  v IN pointer_derived_vars fn {root} DELETE root /\
  fn_has_code sc sc' fn /\ peak_copy_step sc sc' /\
  MEM writer (added_insts sc sc') /\ MEM v writer.inst_outputs /\
  (added_labels sc sc' <> [] ==> opening <> closing) /\
  (!lbl. MEM lbl (added_labels sc sc') ==>
    lbl IN closing.bb_label INSERT set (MAP (\b. b.bb_label) mids)) /\
  (!i. MEM i (inl_restore_interior opening a mids closing r) /\
    ~MEM i (added_insts sc sc') ==>
    ~MEM (Var v) i.inst_operands /\
    !lbl. MEM lbl (added_labels sc sc') ==> ~MEM lbl (extend_window_targets i)) ==>
  ^restore_copy_cut fn closing r v sc sc'
Proof
  strip_tac >> BETA_TAC >> simp[] >>
  drule_all_then strip_assume_tac peak_copy_output_interval >>
  `(EL r closing.bb_instructions).inst_opcode = SETFMP /\
    (EL r closing.bb_instructions).inst_operands = [Var root]` by
     (fs[extend_restore_ok_def, LET_THM] >> metis_tac[CONS_11]) >>
  `~MEM (EL r closing.bb_instructions) (added_insts sc sc')` by
    (strip_tac >> fs[peak_copy_step_def, EVERY_MEM] >> metis_tac[]) >>
  simp[] >> conj_tac
  >- (gvs[inl_restore_confined_def, IN_DELETE] >> rpt strip_tac >>
      qpat_x_assum `!i w. _ /\ w IN pointer_derived_vars fn {root} /\ _ ==> _`
        (qspecl_then [`i`, `v`] mp_tac) >> simp[] >>
      strip_tac >> gvs[] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `opening <> closing` by (Cases_on `added_labels sc sc'` >> fs[]) >>
  `lbl IN closing.bb_label INSERT set (MAP (\b. b.bb_label) mids)` by metis_tac[] >>
  drule_all restore_window_child_targets >> metis_tac[]
QED

Theorem restore_typed_stage_child_code:
  src_ty <> elem /\ stage_extend_source cenv src src_ty elem st = (scratch,st') /\
  fn_has_code st st' fn ==>
  ?dst_elem src_elem sc sc'.
    compile_store_memory_typed cenv dst_elem elem src_elem src_ty sc = ((),sc') /\
    fn_has_code sc sc' fn /\ cs_extends st sc /\ cs_extends sc sc' /\
    cs_extends sc' st' /\
    added_insts st st' = added_insts st sc ++ added_insts sc sc' ++ added_insts sc' st'
Proof
  strip_tac >> drule_all_then strip_assume_tac extend_stage_widened_cuts >>
  `ci_mono before_loop loop_body /\ ci_mono after_copy st'` by
    metis_tac[ci_mono_slot_loops, pairTheory.SND] >>
  `ci_mono loop_body after_src_off /\ ci_mono after_src_off after_dst_off /\
   ci_mono after_dst_off after_src_elem /\ ci_mono after_src_elem before_copy` by
    (rpt conj_tac >> metis_tac[ci_mono_emit_op, pairTheory.SND]) >>
  `ci_mono before_copy after_copy` by
    metis_tac[cj 1 ci_mono_typed_memory_family, pairTheory.SND] >>
  fs[ci_mono_def] >>
  (let
    val states = [`after_load`, `after_mul`, `before_alloc`, `after_alloc`, `after_read`,
      `after_store`, `after_src_base`, `before_loop`, `loop_body`, `after_src_off`,
      `after_dst_off`, `after_src_elem`, `before_copy`]
    fun step (a,b) = qspecl_then [`st`,a,b] mp_tac cs_extends_trans >>
      asm_rewrite_tac[] >> strip_tac
   in
     map_every step (ListPair.zip (states, tl states))
   end) >>
  qexistsl_tac [`dst_elem`,`src_elem`,`before_copy`,`after_copy`] >>
  asm_rewrite_tac[] >> conj_tac
  >- (qspecl_then [`st`,`before_copy`,`after_copy`,`st'`,`fn`] mp_tac fn_has_code_mid >>
      asm_rewrite_tac[]) >>
  `cs_extends before_copy st'` by
    (qspecl_then [`before_copy`,`after_copy`,`st'`] mp_tac cs_extends_trans >> asm_rewrite_tac[]) >>
  map_every (fn (a,b) =>
    mp_tac (Q.INST [`a` |-> a, `b` |-> b, `c` |-> `st'`]
      compilerInstructionSuffixTheory.added_insts_append) >> asm_rewrite_tac[] >> strip_tac)
    [(`st`,`before_copy`),(`before_copy`,`after_copy`)] >>
  asm_rewrite_tac[APPEND_ASSOC]
QED

Theorem restore_typed_child_name_excluded_at_latch:
  peak_copy_step sc latch /\ MEM writer (added_insts sc latch) /\
  MEM v writer.inst_outputs /\ not_fresh_at sc counter /\
  end_slot_loop (counter,header,exit) latch = ((),st') ==>
  !i. MEM i (added_insts latch st') ==> ~MEM (Var v) i.inst_operands
Proof
  strip_tac >> drule_all_then strip_assume_tac peak_copy_output_interval >>
  `v <> counter /\ v <> STRING #"%" (toString latch.cs_next_var)` by
    (conj_tac >> strip_tac >> gvs[not_fresh_at_def, restore_counter_name_inj]) >>
  mp_tac (Q.INST [`v` |-> `v`, `counter` |-> `counter`, `header` |-> `header`,
    `exit` |-> `exit`, `latch` |-> `latch`, `st'` |-> `st'`]
    restore_slot_latch_excludes_name) >> asm_rewrite_tac[]
QED

val scoped_restore_at = ``
  \mods fn. !closing r. MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
    (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
    ?opening a mids start finish. extend_restore_ok fn.fn_blocks opening a mids closing r /\
      peak_scoped_extend_run mods start finish
        (EL a opening.bb_instructions)
        (inl_restore_interior opening a mids closing r) (EL r closing.bb_instructions) /\
      fn_has_code start finish fn /\
      (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))
``;

Triviality finish_linked_unit_scoped_restore:
  (lbl = "__entry" \/ lbl = "__deploy") /\
  peak_region_with_scoped_extend_runs mods (\_ _. T) allowed pending
    (initial_compile_state lbl) mid /\
  (!k. k IN allowed ==> isPREFIX "fn_" k) /\
  (!k. k IN pending ==> isPREFIX "fn_" k) /\
  compile_internal_fn_bodies ints mid = (u,fin) /\ shape_state mid /\
  ints = MAP (set_internal_package_target target o
    package_internal_fn_unit mods tr keys mode ilen) fs /\
  extract_context_with_internals lbl ints fin = SOME (ctx,data) /\
  ALL_DISTINCT (ctx_fn_names ctx) /\
  EVERY (\f. ALL_DISTINCT (fn_labels f)) ctx.ctx_functions /\
  MEM fn ctx.ctx_functions ==>
  ^scoped_restore_at mods fn
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  `EVERY (internal_fn_shape_mode_ok F) ints /\
    EVERY (\d. isPREFIX "internal " (FST d)) (internal_fn_descriptors ints)` by
    (qpat_assum `ints = MAP _ _` (fn pack =>
       mp_tac (PART_MATCH (fst o dest_conj o fst o dest_imp)
         (REWRITE_RULE [internal_label_ok_def]
           (Q.INST [`static` |-> `F`] package_internal_fn_unit_shape)) (concl pack))) >>
     impl_tac
     >- asm_simp_tac bool_ss [EVERY_MEM, pairTheory.FORALL_PROD, dynamic_raw_expr_shape,
          dynamic_raw_stmt_shape, expr_shape_root_mode_dynamic, pairTheory.ELIM_UNCURRY]
     >> disch_then ACCEPT_TAC) >>
  `EVERY (\(k,ce,ps,buf,nr,key,ut,vw,ctor,im,ss,rt).
    !st. compile_state_ok st /\ shape_state st /\ internal_label_ok st.cs_current_bb ==>
      peak_region_with_scoped_extend_runs mods (\_ _. T) {} {} st
        (SND (compile_internal_function ce ps buf nr key ut vw ctor im ss rt st))) ints` by
    (qpat_assum `ints = MAP _ _` (fn pack => mp_tac
       (PART_MATCH (find_term (can (match_term ``_ = MAP _ _``)))
         (Q.INST [`window` |-> `\_ _. T`] linked_internal_package_regions_scoped)
         (concl pack))) >> asm_simp_tac bool_ss []) >>
  mp_tac (SIMP_RULE bool_ss [] (Q.INST [`w` |-> `\_ _. T`, `a` |-> `allowed`,
    `p` |-> `pending`, `r` |-> `u`] runtime_finish_region_package_with_scoped_code)) >>
  impl_tac >- (RULE_ASSUM_TAC BETA_RULE >> FULL_SIMP_TAC bool_ss []) >>
  `ALL_DISTINCT (fn_labels fn)` by
    (qpat_assum `EVERY (\f. ALL_DISTINCT (fn_labels f)) ctx.ctx_functions`
      (mp_tac o REWRITE_RULE [EVERY_MEM]) >> disch_then (qspec_then `fn` mp_tac) >>
     asm_simp_tac bool_ss []) >>
  disch_then (qspec_then `fn` mp_tac) >>
  asm_simp_tac bool_ss [] >> strip_tac >> first_assum ACCEPT_TAC
QED

fun match_scoped_runner pattern th run =
  mp_tac (PART_MATCH (find_term (can (match_term pattern)))
    (SIMP_RULE bool_ss [] (Q.INST [`window` |-> `\_ _. T`] th)) (concl run));

fun finish_scoped_package entry allowed pending context =
  qpat_assum `compile_internal_fn_bodies _ _ = _` (fn pkg =>
    let
      val find_compile = find_term (can (match_term ``compile_internal_fn_bodies _ _ = _``))
      val find_map = find_term (can (match_term ``_ = MAP _ _``))
      val ints = rand (rator (lhs (concl pkg)))
      val part = fn tm => mk_conj (find_compile tm, find_map tm)
    in
      mp_tac (PART_MATCH part
        (Q.INST [`lbl` |-> entry, `allowed` |-> allowed, `pending` |-> pending,
          `fn` |-> `fn`, `ctx` |-> context, `data` |-> `data`]
          finish_linked_unit_scoped_restore) (concl (CONJ pkg (REFL ints))))
    end) >>
  impl_tac >-
    (RULE_ASSUM_TAC BETA_RULE >> asm_simp_tac bool_ss [] >>
     fs[lowering_context_ok_def, ctx_fn_names_def, EVERY_MEM] >>
     rpt strip_tac >> first_x_assum drule >> simp[]) >>
  BETA_TAC >> disch_then ACCEPT_TAC;

Theorem lowered_runtime_unit_scoped_restore:
  check_contract F layouts addr mods = SOME art /\
  lower_vyper_runtime_unit_mods mods exps policy = SOME unit /\
  MEM fn unit.cu_context.ctx_functions ==>
  ^scoped_restore_at mods fn
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
  Cases_on `classify_functions_unit mods exps` >>
  rename1 `classify_functions_unit mods exps = parts` >> PairCases_on `parts` >>
  simp[lower_vyper_runtime_unit_mods_def, AllCaseEqs()] >> strip_tac
  >~ [`run_grouped_lowering _ _ _ _ _ = SOME _`] >-
   (drule_then strip_assume_tac runtime_grouped_run_result >>
    qpat_assum `run_grouped_lowering _ _ _ _ _ = _`
      (match_scoped_runner ``run_grouped_lowering _ _ _ _ _ = SOME _``
        (Q.INST [`target` |-> `policy.rpol_target`, `tr` |-> `T`,
          `keys` |-> `K global_nonreentrant_slot`, `fs` |-> `parts0`,
          `internal_src` |-> `parts1`, `fallback` |-> `parts2`,
          `ctor` |-> `parts3`, `imports` |-> `parts4`]
          linked_runtime_grouped_package_cut_scoped)) >>
    impl_tac >- asm_simp_tac bool_ss [runtime_linked_internal_descriptor_labels] >>
    strip_tac >> finish_scoped_package `"__entry"` `allowed` `pending` `unit.cu_context`) >>
  drule_then strip_assume_tac runtime_ordinary_run_result >>
  qpat_assum `run_lowering _ _ _ _ _ _ _ _ _ _ = _`
    (match_scoped_runner ``run_lowering _ _ _ _ _ _ _ _ _ _ = SOME _``
      (Q.INST [`target` |-> `policy.rpol_target`, `tr` |-> `T`,
        `keys` |-> `K global_nonreentrant_slot`, `fs` |-> `parts0`,
        `internal_src` |-> `parts1`, `fallback` |-> `parts2`,
        `ctor` |-> `parts3`, `imports` |-> `parts4`]
        linked_runtime_ordinary_package_cut_scoped)) >>
  impl_tac >- asm_simp_tac bool_ss [runtime_linked_internal_descriptor_labels] >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `peak_target_region_step _ ordinary ordinary _ _` >>
  finish_scoped_package `"__entry"` `ordinary` `ordinary` `unit.cu_context`
QED

Theorem lowered_deploy_unit_scoped_restore:
  check_contract T layouts addr mods = SOME art /\
  lower_vyper_deploy_unit_mods mods exps policy runtime_bc = SOME unit /\
  MEM fn unit.cu_context.ctx_functions ==>
  ^scoped_restore_at mods fn
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
  Cases_on `classify_functions_unit mods exps` >>
  rename1 `classify_functions_unit mods exps = parts` >> PairCases_on `parts` >>
  Cases_on `parts3` >> simp[lower_vyper_deploy_unit_mods_def, AllCaseEqs()]
  >- (simp[compileVyperTheory.set_constructor_package_target_def] >> strip_tac >>
      drule_then assume_tac run_deploy_lowering_context_ok >>
      `ALL_DISTINCT (fn_labels fn)` by
        (fs[lowering_context_ok_def, EVERY_MEM] >> res_tac) >>
      qpat_assum `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _`
        (match_scoped_runner ``run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = SOME _``
          (Q.INST [`mods` |-> `mods`, `fn` |-> `fn`]
            run_deploy_lowering_without_constructor_scoped)) >>
      impl_tac >- asm_simp_tac bool_ss [] >>
      asm_simp_tac bool_ss [] >> strip_tac >> first_assum ACCEPT_TAC) >>
  rename1 `classify_functions_unit mods exps = (_,_,_,SOME cf,_)` >>
  pairarg_tac >> simp[] >> strip_tac >>
  qpat_x_assum `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[run_deploy_lowering_def] >> pairarg_tac >> simp[AllCaseEqs()] >>
  strip_tac >> gvs[install_immutable_reservation_def] >>
  `ctor_trans = T` by
    (PairCases_on `cf` >>
     qpat_assum `set_constructor_package_target _ _ = _` (fn th => mp_tac
       (Q.AP_TERM `\p. FST (SND (SND (SND (SND (SND p)))))` th)) >>
     simp_tac bool_ss [compileUnitTheory.package_constructor_unit_def,
       compileVyperTheory.set_constructor_package_target_def, LET_THM,
       pairTheory.FST, pairTheory.SND, pairTheory.ELIM_UNCURRY]) >>
  pop_assum SUBST_ALL_TAC >>
  qpat_assum `compile_generate_deploy _ _ _ _ _ _ _ _ _ _ _ _ _ = _` (fn run =>
    mp_tac (PART_MATCH (find_term (can (match_term ``compile_generate_deploy _ _ _ _ _ _ _ _ _ _ _ _ _ = _``)))
      (SIMP_RULE bool_ss [] (Q.INST [`window` |-> `\_ _. T`, `target` |-> `policy.rpol_target`,
        `keys` |-> `K global_nonreentrant_slot`, `cf` |-> `cf`, `fs` |-> `parts0`,
        `ret` |-> `ctor_ret`, `internal_src` |-> `parts1`, `fallback` |-> `parts2`, `imports` |-> `parts4`]
        linked_deploy_constructor_package_cut_scoped)) (concl run))) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  strip_tac >>
  finish_scoped_package `"__deploy"` `{}:string set` `{}:string set` `ctx`
QED

Theorem lowered_unit_setfmp_extend_anchored_cut:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bytecode
   else lower_vyper_runtime_unit_mods mods exps rpolicy) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  MEM fn unit.cu_context.ctx_functions /\ wf_function fn /\
  MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
  (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
  ?opening a mids cenv dst loc elem cap src_ty src_vv st st'.
    extend_restore_ok fn.fn_blocks opening a mids closing r /\
    compile_extend_array cenv dst loc elem cap src_ty src_vv st = ((),st') /\
    shape_state st /\ cenv_shape_mode_ok (K T) F st cenv /\
    acyclic_struct_metadata cenv.ce_struct_fields /\
    plain_operand (not_fresh_at st) st dst /\
    value_shape_ok (not_fresh_at st) st src_vv /\
    (!b. cenv.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at st) st b) /\
    ^restore_extend_window_cut fn opening a mids closing r st st' /\
    ^restore_extend_cut fn opening a closing r st st'
Proof
  BETA_TAC >> strip_tac >>
  `?opening a mids start finish. extend_restore_ok fn.fn_blocks opening a mids closing r /\
      peak_scoped_extend_run mods start finish (EL a opening.bb_instructions)
        (inl_restore_interior opening a mids closing r) (EL r closing.bb_instructions) /\
      fn_has_code start finish fn /\
      (!inst. MEM inst (fn_insts fn) ==> MEM inst (state_insts finish))` by
    (Cases_on `deploy` >> gvs[]
     >- (drule_all (BETA_RULE lowered_deploy_unit_scoped_restore) >> simp[]) >>
     drule_all (BETA_RULE lowered_runtime_unit_scoped_restore) >> simp[]) >>
  pop_assum (strip_assume_tac o BETA_RULE) >>
  rename1 `compile_extend_array ce dst loc elem cap sty vv es = ((),es')` >>
  rename1 `fn_has_code start end_state fn` >>
  `fn_has_code es es' fn` by metis_tac[fn_has_code_mid] >>
  `acyclic_struct_metadata ce.ce_struct_fields` by
    metis_tac[checked_struct_metadata_acyclic_mods, vyperTypeContractContextTheory.check_contract_namespaces_ok,
      make_struct_fields_map_mods_consistent] >>
  `!b. ce.ce_imm_alloca = SOME b ==> plain_operand (not_fresh_at es) es b` by
    fs[cenv_shape_mode_ok_def, plain_operand_def] >>
  `state_insts end_state = state_insts es ++ added_insts es es' ++ added_insts es' end_state` by
    metis_tac[state_insts_cs_extends, APPEND_ASSOC] >>
  `!i. MEM i (fn_insts fn) /\ ~MEM i (added_insts es es') ==>
    shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v) i` by
    (rpt strip_tac >>
     `MEM i (state_insts es) \/ MEM i (added_insts es' end_state)` by
       (qpat_assum `!inst. MEM inst (fn_insts fn) ==> _` (mp_tac o Q.SPEC `i`) >>
        qpat_assum `state_insts end_state = _` (fn th => REWRITE_TAC[th,MEM_APPEND]) >>
        metis_tac[]) >>
     fs[EVERY_MEM, shape_state_def, shape_base_state_def, shape_inst_names_def] >> metis_tac[]) >>
  qexistsl_tac [`opening`,`a`,`mids`,`ce`,`dst`,`loc`,`elem`,`cap`,`sty`,`vv`,`es`,`es'`] >>
  asm_simp_tac bool_ss [] >>
  conj_tac >- (qexistsl_tac [`prefix`,`[]`] >> simp[]) >>
  metis_tac[compilerInstructionSuffixTheory.added_insts_function_member]
QED
