Theory stageExtendFirstRepeat
Ancestors
  stmtLowering context slotLoopFirstRepeat typedStoreLoopRegions loweringCopyLoopRegions
  compileEnv emitHelper venomInst

val compose_regions = rpt (FIRST [
  irule lowering_copy_region_action_bind >> simp[] >> rpt gen_tac,
  irule lowering_copy_region_action_ignore_bind >> simp[],
  CHANGED_TAC (IF_CASES_TAC >> fs[])]) >> simp[];

Triviality dynamic_alloc_region[simp]:
  lowering_copy_region_action (compile_alloc_dynamic size_op)
Proof
  simp[compile_alloc_dynamic_def] >>
  mp_tac (Q.INST [`opc` |-> `DALLOCA`, `ops` |-> `[size_op]`]
    lowering_copy_region_action_emit) >>
  simp[get_successors_def, mk_inst_def, is_terminator_def]
QED

Triviality typed_element_staging_loop_region[simp]:
  lowering_copy_region_action
    (do loop <- begin_slot_loop "typed_elem_copy" cnt;
        src_off <- emit_op MUL [Var (FST loop); Lit (n2w (type_memory_bytes ce src_ty))];
        dst_off <- emit_op MUL [Var (FST loop); Lit (n2w (type_memory_bytes ce elem_ty))];
        src_elem <- emit_op ADD [src_data; src_off];
        dst_elem <- emit_op ADD [dst_data; dst_off];
        compile_store_memory_typed ce dst_elem elem_ty src_elem src_ty;
        end_slot_loop loop
     od)
Proof
  mp_tac (BETA_RULE (Q.INST [`name` |-> `"typed_elem_copy"`, `cnt` |-> `cnt`,
    `work` |->
     `\ctr. do src_off <- emit_op MUL [Var ctr; Lit (n2w (type_memory_bytes ce src_ty))];
               dst_off <- emit_op MUL [Var ctr; Lit (n2w (type_memory_bytes ce elem_ty))];
               src_elem <- emit_op ADD [src_data; src_off];
               dst_elem <- emit_op ADD [dst_data; dst_off];
               compile_store_memory_typed ce dst_elem elem_ty src_elem src_ty od`]
    (INST_TYPE [alpha |-> ``:unit``] closed_slot_loop_region_action))) >>
  impl_tac >- (gen_tac >> compose_regions >> simp[typed_store_loop_region_actions]) >>
  simp[comp_ignore_bind_def, comp_bind_assoc]
QED

Theorem stage_extend_source_loop_region_action:
  lowering_copy_region_action (stage_extend_source ce src src_ty elem_ty)
Proof
  simp[stage_extend_source_def, compile_copy_memory_dynamic_def, LET_THM] >>
  compose_regions
QED
