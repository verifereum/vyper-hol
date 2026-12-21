Theory o2LoweringNamesUsersScratch
Ancestors
  loweringShapeProps loweringShapeDefs loweringStateRelDefs compileUnit
  functionInlinerRestoreContract pointerClosure
  compileEnv context emitHelper emitHelperProps venomInst
  list rich_list pred_set relation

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

(* Unit statements to discharge after the loop case.
Theorem window_names_excluded:
  shape_mode_extends VP static internal LP st0 st1 /\
  shape_fresh_names VP st1 /\ cenv_shape_mode_ok VP static st0 cenv ==>
  shape_fresh_names
    (\x. VP x /\ ~(~not_fresh_at st0 x /\ not_fresh_at st1 x)) st1 /\
  cenv_shape_mode_ok
    (\x. VP x /\ ~(~not_fresh_at st0 x /\ not_fresh_at st1 x)) static st1 cenv

Theorem lowered_inl_restore_discipline:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bytecode
   else lower_vyper_runtime_unit_mods mods exps rpolicy) = SOME unit ==>
  EVERY inl_restore_discipline unit.cu_context.ctx_functions

*)
