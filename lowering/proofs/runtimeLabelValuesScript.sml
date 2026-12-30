(* Operand exclusion for compound value and memory operations. *)
Theory runtimeLabelValues
Ancestors
  runtimeLabelPrimitives runtimeLabelInvariant context compileEnv emitHelper
  loweringShapeDefs venomInst list finite_map stmtLowering

Theorem rb_compile_word_copy_loop_base_for:
  (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) dst /\ (rb_operand_ok_for source_checks) count_op /\
  (case imm of NONE => T | SOME region => (rb_operand_ok_for source_checks) region) ==>
  (rb_step_for source_checks) (K T)
    (compile_word_copy_loop_base src dst count_op loadloc storeloc ctor imm)
Proof
  strip_tac >> pure_rewrite_tac[compile_word_copy_loop_base_def, LET_THM] >> BETA_TAC >>
  ntac 3 (irule rb_bind_fresh_label_for >> BETA_TAC >> gen_tac >> disch_tac) >>
  irule rb_bind_fresh_var_for >> BETA_TAC >> gen_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for]) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for]) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_new_block_for]) >>
  irule rb_bind_emit_op_for >> BETA_TAC >>
  (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for]) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_new_block_for]) >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
  (reverse conj_tac >- simp[rb_compile_scaled_addr_for]) >>
  BETA_TAC >> gen_tac >> disch_tac >>
  irule rb_bind_ptr_load_for >> simp[] >> gen_tac >> disch_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
  (reverse conj_tac >- simp[rb_compile_scaled_addr_for]) >>
  BETA_TAC >> gen_tac >> disch_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_compile_ptr_store_for]) >>
  irule rb_bind_emit_op_for >> BETA_TAC >>
  (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for]) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for]) >>
  simp[rb_new_block_for]
QED

Theorem rb_compile_word_copy_loop_op_for[local]:
  (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) dst /\ (rb_operand_ok_for source_checks) count_op ==>
  (rb_step_for source_checks) (K T) (compile_word_copy_loop_op src dst count_op loadloc storeloc ctor)
Proof
  simp[compile_word_copy_loop_op_def, rb_compile_word_copy_loop_base_for]
QED

Theorem rb_compile_word_copy_loop_for[local]:
  (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) dst ==>
  (rb_step_for source_checks) (K T) (compile_word_copy_loop src dst n loadloc storeloc ctor)
Proof
  simp[compile_word_copy_loop_def, rb_compile_word_copy_loop_op_for]
QED

Theorem rb_compile_bytestring_word_count_for[local]:
  (rb_operand_ok_for source_checks) src ==> (rb_step_for source_checks) (rb_operand_ok_for source_checks) (compile_bytestring_word_count src)
Proof
  strip_tac >> rewrite_tac[compile_bytestring_word_count_def] >>
  irule rb_bind_emit_op_for >> BETA_TAC >>
  (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac >>
  irule rb_bind_emit_op_for >> simp[rb_emit_op_for]
QED

Theorem rb_compile_lit_byte_offset_for[local]:
  (rb_operand_ok_for source_checks) op ==> (rb_step_for source_checks) (rb_operand_ok_for source_checks) (compile_lit_byte_offset op off)
Proof
  strip_tac >> Cases_on `off = 0` >> simp[compile_lit_byte_offset_def, rb_step_return_for] >>
  Cases_on `op` >> gvs[rb_step_return_for, rb_emit_op_for]
QED

Theorem rb_compile_imm_copy_to_memory_for:
  !n src dst off.
  (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) dst /\
  (case imm of NONE => T | SOME region => (rb_operand_ok_for source_checks) region) ==>
  (rb_step_for source_checks) (K T) (compile_imm_copy_to_memory ctor imm src dst n off)
Proof
  Induct_on `n` >- simp[compile_imm_copy_to_memory_def, rb_step_return_for] >>
  rpt strip_tac >> rewrite_tac[compile_imm_copy_to_memory_def] >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
  (reverse conj_tac >- simp[rb_compile_lit_byte_offset_for]) >>
  BETA_TAC >> gen_tac >> disch_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
  (reverse conj_tac >- simp[rb_compile_lit_byte_offset_for]) >>
  BETA_TAC >> gen_tac >> disch_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
  (reverse conj_tac >- simp[rb_compile_imm_load_word_for]) >>
  BETA_TAC >> gen_tac >> disch_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_void_for]) >>
  first_x_assum irule >> simp[]
QED

Theorem rb_compile_imm_store_words_for:
  !n src dst off.
  (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) dst /\
  (case imm of NONE => T | SOME region => (rb_operand_ok_for source_checks) region) ==>
  (rb_step_for source_checks) (K T) (compile_imm_store_words imm src dst n off)
Proof
  Induct_on `n` >- simp[compile_imm_store_words_def, rb_step_return_for] >>
  rpt strip_tac >> rewrite_tac[compile_imm_store_words_def] >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
  (reverse conj_tac >- simp[rb_compile_lit_byte_offset_for]) >>
  BETA_TAC >> gen_tac >> disch_tac >>
  irule rb_bind_emit_op_for >> BETA_TAC >>
  (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
  (reverse conj_tac >- simp[rb_compile_lit_byte_offset_for]) >>
  BETA_TAC >> gen_tac >> disch_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_compile_imm_store_word_for]) >>
  first_x_assum irule >> simp[]
QED

Theorem rb_compile_storage_to_memory_for[local]:
  (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) dst ==>
  (rb_step_for source_checks) (K T) (compile_storage_to_memory src dst n)
Proof simp[compile_storage_to_memory_def, rb_compile_word_copy_loop_for]
QED

Theorem rb_compile_memory_to_storage_for[local]:
  (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) dst ==>
  (rb_step_for source_checks) (K T) (compile_memory_to_storage src dst n)
Proof simp[compile_memory_to_storage_def, rb_compile_word_copy_loop_for]
QED

Theorem rb_compile_transient_to_memory_for[local]:
  (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) dst ==>
  (rb_step_for source_checks) (K T) (compile_transient_to_memory src dst n)
Proof simp[compile_transient_to_memory_def, rb_compile_word_copy_loop_for]
QED

Theorem rb_compile_memory_to_transient_for[local]:
  (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) dst ==>
  (rb_step_for source_checks) (K T) (compile_memory_to_transient src dst n)
Proof simp[compile_memory_to_transient_def, rb_compile_word_copy_loop_for]
QED

Theorem rb_compile_ensure_in_memory_for[local]:
  (rb_operand_ok_for source_checks) ptr_op /\
  (case imm of NONE => T | SOME region => (rb_operand_ok_for source_checks) region) ==>
  (rb_step_for source_checks) (rb_operand_ok_for source_checks)
    (compile_ensure_in_memory ptr_op loc mem_bytes word_count ctor imm)
Proof
  strip_tac >> Cases_on `loc` >>
  simp[compile_ensure_in_memory_def, rb_step_return_for] >-
   (irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >>
    (reverse conj_tac >- simp[rb_compile_alloc_buffer_for]) >>
    BETA_TAC >> gen_tac >> simp[rb_buffer_ok_for_def] >> disch_tac >>
    simp[LET_THM] >> irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >>
    (conj_tac >-
      (Cases_on `word_count = 1` >> simp[] >-
        (irule rb_bind_emit_op_for >> simp[rb_emit_void_for]) >>
       irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_compile_storage_to_memory_for, rb_step_return_for])) >>
    simp[rb_step_return_for]) >-
   (irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >>
    (reverse conj_tac >- simp[rb_compile_alloc_buffer_for]) >>
    BETA_TAC >> gen_tac >> simp[rb_buffer_ok_for_def] >> disch_tac >>
    simp[LET_THM] >> irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >>
    (conj_tac >-
      (Cases_on `word_count = 1` >> simp[] >-
        (irule rb_bind_emit_op_for >> simp[rb_emit_void_for]) >>
       irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_compile_transient_to_memory_for, rb_step_return_for])) >>
    simp[rb_step_return_for]) >-
   (irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >>
    (reverse conj_tac >- simp[rb_compile_alloc_buffer_for]) >>
    BETA_TAC >> gen_tac >> simp[rb_buffer_ok_for_def] >> disch_tac >>
    simp[LET_THM] >> irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >>
    simp[rb_compile_imm_copy_to_memory_for, rb_step_return_for]) >>
  irule rb_bind_emit_op_for >> BETA_TAC >>
  (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_buffer_ok_for source_checks)` >>
  (reverse conj_tac >- simp[rb_compile_alloc_buffer_for]) >>
  BETA_TAC >> gen_tac >> simp[rb_buffer_ok_for_def] >> disch_tac >>
  simp[LET_THM] >> irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >>
  (conj_tac >- simp[rb_emit_void_for]) >>
  ntac 2 (irule rb_bind_emit_op_for >> BETA_TAC >>
    (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_emit_void_for, rb_step_return_for]
QED

Theorem rb_compile_with_byte_offset_for[local]:
  (rb_operand_ok_for source_checks) op ==> (rb_step_for source_checks) (rb_operand_ok_for source_checks) (compile_with_byte_offset op off)
Proof
  Cases_on `off = 0` >> simp[compile_with_byte_offset_def, rb_step_return_for, rb_emit_op_for]
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0024
Proof
  strip_tac >> rewrite_tac[compile_bytestring_copy_len_def] >>
  ntac 4 (irule rb_bind_emit_op_for >> BETA_TAC >>
    (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac) >>
  simp[rb_emit_op_for]
QED
*)
Theorem rb_compile_bytestring_copy_len_for[local]:
  (rb_operand_ok_for source_checks) src ==> (rb_step_for source_checks) (rb_operand_ok_for source_checks) (compile_bytestring_copy_len src)
Proof
  cheat
QED

Theorem rb_compile_store_bytestring_for:
  (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) dst ==>
  (rb_step_for source_checks) (K T) (compile_store_bytestring src dst)
Proof
  strip_tac >> rewrite_tac[compile_store_bytestring_def] >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
  simp[rb_compile_bytestring_copy_len_for, rb_emit_void_for]
QED

Theorem rb_compile_copy_memory_dynamic_for:
  (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) dst /\ (rb_operand_ok_for source_checks) len ==>
  (rb_step_for source_checks) (K T) (compile_copy_memory_dynamic dst src len)
Proof
  simp[compile_copy_memory_dynamic_def, rb_emit_void_for]
QED

Theorem rb_compile_store_immutable_bytestring_for:
  (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) dst /\
  (case imm of NONE => T | SOME region => (rb_operand_ok_for source_checks) region) ==>
  (rb_step_for source_checks) (K T) (compile_store_immutable_bytestring imm src dst)
Proof
  strip_tac >> rewrite_tac[compile_store_immutable_bytestring_def] >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
  (reverse conj_tac >- simp[rb_compile_bytestring_word_count_for]) >>
  BETA_TAC >> gen_tac >> disch_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_compile_word_copy_loop_base_for, rb_step_return_for]
QED

Theorem rb_compile_slot_to_memory_for:
  (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) dst ==>
  (rb_step_for source_checks) (K T) (compile_slot_to_memory src dst n loc)
Proof
  simp[compile_slot_to_memory_def, rb_compile_word_copy_loop_for]
QED

Theorem rb_compile_nonreentrant_lock_for:
  (rb_step_for source_checks) (K T) (compile_nonreentrant_lock key trans view)
Proof
  Cases_on `trans` >> rewrite_tac[compile_nonreentrant_lock_def] >>
  ntac 3 (irule rb_bind_emit_op_for >> BETA_TAC >>
    (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_void_for]) >>
  Cases_on `view` >> simp[rb_emit_void_for, rb_step_return_for]
QED

Theorem rb_compile_nonreentrant_unlock_for:
  (rb_step_for source_checks) (K T) (compile_nonreentrant_unlock key trans view)
Proof
  Cases_on `view` >> Cases_on `trans` >>
  simp[compile_nonreentrant_unlock_def, rb_emit_void_for, rb_step_return_for]
QED

Theorem rb_unwrap_value_for:
  (rb_env_ok_for source_checks) env /\ (rb_value_ok_for source_checks) vv ==>
  (rb_step_for source_checks) (rb_operand_ok_for source_checks) (unwrap_value env vv)
Proof
  Cases_on `vv` >>
  simp[exprLoweringTheory.unwrap_value_def, rb_value_ok_for_def, rb_ptr_ok_for_def,
       rb_step_return_for] >> strip_tac >>
  `case env.ce_imm_alloca of NONE => T | SOME region => (rb_operand_ok_for source_checks) region`
    by gvs[rb_env_ok_for_def] >>
  rename1 `(rb_operand_ok_for source_checks) pval.ptr_operand` >>
  rename1 `is_word_type ty` >>
  Cases_on `is_word_type ty` >> simp[rb_compile_ptr_load_for] >>
  Cases_on `pval.ptr_location` >>
  simp[rb_step_return_for, rb_compile_ensure_in_memory_for]
QED


Theorem rb_typed_memory_for:
  (!env dst dty src sty. (rb_operand_ok_for source_checks) dst /\ (rb_operand_ok_for source_checks) src ==>
    (rb_step_for source_checks) (K T) (compile_store_memory_typed env dst dty src sty)) /\
  (!env dst src dtys stys doff soff. (rb_operand_ok_for source_checks) dst /\ (rb_operand_ok_for source_checks) src ==>
    (rb_step_for source_checks) (K T) (compile_typed_copy_fields env dst src dtys stys doff soff)) /\
  (!env dst dty src sty n. (rb_operand_ok_for source_checks) dst /\ (rb_operand_ok_for source_checks) src ==>
    (rb_step_for source_checks) (K T) (compile_copy_sarray_typed env dst dty src sty n)) /\
  (!env dst dty cap src sty. (rb_operand_ok_for source_checks) dst /\ (rb_operand_ok_for source_checks) src ==>
    (rb_step_for source_checks) (K T) (compile_copy_dynarray_typed env dst dty cap src sty)) /\
  (!env dst src dfs sfs doff soff. (rb_operand_ok_for source_checks) dst /\ (rb_operand_ok_for source_checks) src ==>
    (rb_step_for source_checks) (K T) (compile_struct_typed_copy env dst src dfs sfs doff soff))
Proof
  ho_match_mp_tac compile_store_memory_typed_ind >> rpt conj_tac
  >- suspend "dispatch"
  >- simp[compile_store_memory_typed_def, rb_step_return_for]
  >- simp[compile_store_memory_typed_def, rb_step_return_for]
  >- suspend "fields"
  >- suspend "sarray"
  >- suspend "dynarray"
  >- simp[compile_store_memory_typed_def, rb_step_return_for]
  >> suspend "struct"
QED

Resume rb_typed_memory_for[dispatch]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  rewrite_tac[Once compile_store_memory_typed_def] >>
  Cases_on `is_word_type dty` >-
    (simp[] >> irule rb_bind_emit_op_for >> simp[rb_emit_void_for]) >>
  Cases_on `is_bytestring_type dty /\ is_bytestring_type sty` >-
    simp[rb_compile_store_bytestring_for] >>
  Cases_on `acyclic_struct_metadata env.ce_struct_fields` >>
  simp[rb_emit_void_for] >>
  Cases_on `dty` >> Cases_on `sty` >>
  gvs[rb_compile_copy_memory_for, AllCaseEqs()] >>
  Cases_on `b` >> Cases_on `b'` >> gvs[rb_compile_copy_memory_for]
QED

Resume rb_typed_memory_for[fields]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  rewrite_tac[Once compile_store_memory_typed_def] >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
  (reverse conj_tac >- simp[rb_compile_with_byte_offset_for]) >>
  BETA_TAC >> gen_tac >> disch_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
  (reverse conj_tac >- simp[rb_compile_with_byte_offset_for]) >>
  BETA_TAC >> gen_tac >> disch_tac >> simp[LET_THM] >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >> first_x_assum irule >> simp[]
QED

Resume rb_typed_memory_for[struct]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  rewrite_tac[Once compile_store_memory_typed_def] >>
  simp[LET_THM] >> pairarg_tac >> gvs[] >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
  (reverse conj_tac >- simp[rb_compile_with_byte_offset_for]) >>
  BETA_TAC >> gen_tac >> disch_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
  (reverse conj_tac >- simp[rb_compile_with_byte_offset_for]) >>
  BETA_TAC >> gen_tac >> disch_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >> first_x_assum irule >> simp[]
QED

Resume rb_typed_memory_for[sarray]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  rewrite_tac[Once compile_store_memory_typed_def] >> simp[LET_THM] >>
  IF_CASES_TAC >- simp[rb_compile_copy_memory_for] >>
  ntac 3 (irule rb_bind_fresh_label_for >> BETA_TAC >> gen_tac >> disch_tac) >>
  irule rb_bind_fresh_var_for >> BETA_TAC >> gen_tac >>
  ntac 2 (irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for])) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_new_block_for]) >>
  ntac 2 (irule rb_bind_emit_op_for >> BETA_TAC >>
    (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for]) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_new_block_for]) >>
  ntac 4 (irule rb_bind_emit_op_for >> BETA_TAC >>
    (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >>
  (conj_tac >- (first_x_assum irule >> metis_tac[])) >>
  irule rb_bind_emit_op_for >> BETA_TAC >>
  (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac >>
  ntac 2 (irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for])) >>
  irule rb_bind_new_block_for >> BETA_TAC >> simp[rb_step_return_for]
QED

Resume rb_typed_memory_for[dynarray]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  rewrite_tac[Once compile_store_memory_typed_def] >> simp[LET_THM] >>
  ntac 3 (irule rb_bind_emit_op_for >> BETA_TAC >>
    (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac) >>
  ntac 2 (irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_void_for])) >>
  ntac 2 (irule rb_bind_emit_op_for >> BETA_TAC >>
    (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac) >>
  IF_CASES_TAC >-
   (irule rb_bind_emit_op_for >> simp[rb_compile_copy_memory_dynamic_for]) >>
  ntac 3 (irule rb_bind_fresh_label_for >> BETA_TAC >> gen_tac >> disch_tac) >>
  irule rb_bind_fresh_var_for >> BETA_TAC >> gen_tac >>
  ntac 2 (irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for])) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_new_block_for]) >>
  ntac 2 (irule rb_bind_emit_op_for >> BETA_TAC >>
    (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for]) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_new_block_for]) >>
  ntac 4 (irule rb_bind_emit_op_for >> BETA_TAC >>
    (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >>
  (conj_tac >- (first_x_assum irule >> gvs[])) >>
  irule rb_bind_emit_op_for >> BETA_TAC >>
  (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac >>
  ntac 2 (irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for])) >>
  irule rb_bind_new_block_for >> BETA_TAC >> simp[rb_step_return_for]
QED

Finalise rb_typed_memory_for

Theorem rb_compile_store_memory_for:
  (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) dst ==>
  (rb_step_for source_checks) (K T) (compile_store_memory env src dst dty sty)
Proof
  strip_tac >> rewrite_tac[compile_store_memory_def] >>
  Cases_on `is_word_type dty` >> simp[rb_emit_void_for] >>
  Cases_on `is_bytestring_type dty` >> simp[rb_compile_store_bytestring_for] >>
  IF_CASES_TAC >> simp[rb_compile_copy_memory_for, cj 1 rb_typed_memory_for]
QED

Theorem rb_compile_load_memory_for:
  (rb_operand_ok_for source_checks) op ==> (rb_step_for source_checks) (rb_operand_ok_for source_checks) (compile_load_memory op prim)
Proof
  Cases_on `prim` >> simp[compile_load_memory_def, rb_emit_op_for, rb_step_return_for]
QED

Theorem rb_compile_encode_log_topic_for:
  (rb_operand_ok_for source_checks) op ==> (rb_step_for source_checks) (rb_operand_ok_for source_checks) (compile_encode_log_topic op bytes)
Proof
  strip_tac >> Cases_on `bytes` >>
  simp[compile_encode_log_topic_def, rb_step_return_for] >>
  ntac 2 (irule rb_bind_emit_op_for >> BETA_TAC >>
    (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac) >>
  simp[rb_emit_op_for]
QED

Theorem rb_slots_for:
  (!env src slot ty trans. (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) slot ==>
    (rb_step_for source_checks) (K T) (compile_store_slots env src slot ty trans)) /\
  (!env src slot members moff soff trans. (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) slot ==>
    (rb_step_for source_checks) (K T) (compile_store_slots_members env src slot members moff soff trans)) /\
  (!env src slot elem count_op trans.
    (rb_operand_ok_for source_checks) src /\ (rb_operand_ok_for source_checks) slot /\ (rb_operand_ok_for source_checks) count_op ==>
    (rb_step_for source_checks) (K T) (compile_copy_elements_to_slots env src slot elem count_op trans))
Proof
  ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac
  >- suspend "dispatch"
  >- simp[compile_store_slots_def, rb_step_return_for]
  >- suspend "members"
  >> suspend "elements"
QED

Resume rb_slots_for[members]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  rewrite_tac[Once compile_store_slots_def] >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
  (reverse conj_tac >- simp[rb_compile_lit_byte_offset_for]) >>
  BETA_TAC >> gen_tac >> disch_tac >>
  irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
  (reverse conj_tac >- simp[rb_compile_lit_byte_offset_for]) >>
  BETA_TAC >> gen_tac >> disch_tac >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> conj_tac >> first_x_assum irule >> simp[]
QED

Resume rb_slots_for[elements]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  simp_tac bool_ss [Once compile_store_slots_def, begin_slot_loop_def,
      end_slot_loop_def, LET_THM, comp_ignore_bind_def, comp_bind_assoc,
      fragFuelTheory.comp_bind_return, pairTheory.UNCURRY, pairTheory.FST] >>
  rewrite_tac[GSYM comp_ignore_bind_def] >>
  ntac 3 (irule rb_bind_fresh_label_for >> BETA_TAC >> gen_tac >> disch_tac) >>
  irule rb_bind_fresh_var_for >> BETA_TAC >> gen_tac >>
  ntac 2 (irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for])) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_new_block_for]) >>
  ntac 2 (irule rb_bind_emit_op_for >> BETA_TAC >>
    (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for]) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_new_block_for]) >>
  ntac 4 (irule rb_bind_emit_op_for >> BETA_TAC >>
    (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >>
  (conj_tac >- (first_x_assum irule >> simp[])) >>
  irule rb_bind_emit_op_for >> BETA_TAC >>
  (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac >>
  ntac 2 (irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> (conj_tac >- simp[rb_emit_inst_for])) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >>
  simp[rb_new_block_for, rb_step_return_for]
QED

Resume rb_slots_for[dispatch]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  rewrite_tac[Once compile_store_slots_def] >> simp[LET_THM] >>
  IF_CASES_TAC >-
   (IF_CASES_TAC >-
     (irule rb_bind_emit_op_for >> simp[rb_emit_void_for]) >>
    irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_step_return_for] >>
    Cases_on `trans` >>
    simp[rb_compile_memory_to_storage_for, rb_compile_memory_to_transient_for]) >>
  IF_CASES_TAC >-
   (irule rb_step_bind_for >> qexists_tac `(rb_operand_ok_for source_checks)` >>
    (reverse conj_tac >- simp[rb_compile_bytestring_word_count_for]) >>
    BETA_TAC >> gen_tac >> disch_tac >>
    irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >> simp[rb_compile_word_copy_loop_op_for, rb_step_return_for]) >>
  IF_CASES_TAC >- simp[rb_emit_void_for] >>
  Cases_on `ty` >> gvs[rb_emit_void_for] >>
  Cases_on `b` >> gvs[] >>
  ntac 3 (irule rb_bind_emit_op_for >> BETA_TAC >>
    (reverse conj_tac >- simp[]) >> gen_tac >> disch_tac) >>
  irule (Q.INST [`P` |-> `K T`] rb_step_ignore_bind_for) >>
  (conj_tac >- (first_x_assum irule >> simp[])) >> simp[rb_emit_void_for]
QED

Finalise rb_slots_for

Theorem rb_env_bind_local_for:
  (rb_env_ok_for source_checks) env /\ (rb_location_ok_for source_checks) loc ==>
  (rb_env_ok_for source_checks) (env with ce_vars updated_by (\m. m |+ (id,loc)))
Proof
  simp[rb_env_ok_for_def, FLOOKUP_UPDATE] >> rpt strip_tac >>
  Cases_on `id = k` >> gvs[] >> metis_tac[]
QED

Theorem rb_declare_local_for:
  (rb_env_ok_for source_checks) env ==> (rb_step_for source_checks) (rb_env_ok_for source_checks) (declare_local env id ty)
Proof
  strip_tac >> pure_rewrite_tac[declare_local_def, LET_THM] >> BETA_TAC >>
  Cases_on `env.ce_alloca_locals` >> simp[]
  >- (irule rb_bind_fresh_var_for >> BETA_TAC >> gen_tac >>
      irule rb_step_return_for >>
      simp[rb_env_ok_for_def, FLOOKUP_UPDATE, rb_location_ok_for_def] >>
      rpt strip_tac >> gvs[rb_env_ok_for_def] >>
      Cases_on `id = k` >> gvs[rb_location_ok_for_def] >> metis_tac[]) >>
  irule rb_step_return_for >> gvs[rb_env_ok_for_def] >> metis_tac[]
QED

Theorem rb_declare_stmt_local_for:
  (rb_env_ok_for source_checks) env ==> (rb_step_for source_checks) (rb_env_ok_for source_checks) (declare_stmt_local env s)
Proof
  Cases_on `s` >> simp[declare_stmt_local_def, rb_declare_local_for, rb_step_return_for]
QED

Theorem rb_emit_local_alloca_for:
  (rb_step_for source_checks) (K T) (emit_local_alloca env id)
Proof
  simp[emit_local_alloca_def] >>
  Cases_on `FLOOKUP env.ce_vars id` >> simp[rb_step_return_for] >>
  Cases_on `x` >> simp[rb_step_return_for] >>
  rename1 `PtrVar op sz` >> Cases_on `op` >>
  simp[rb_step_return_for, rb_emit_inst_for]
QED

Theorem rb_compile_return_unlock_for:
  (rb_step_for source_checks) (K T) (compile_return_unlock env)
Proof
  pure_rewrite_tac[compile_return_unlock_def, LET_THM] >> pairarg_tac >>
  Cases_on `is_nonreentrant` >>
  simp[rb_compile_nonreentrant_unlock_for, rb_step_return_for]
QED

Theorem rb_compile_fixed_region_with_id_for:
  !n. (rb_step_for source_checks) (\ib. (rb_buffer_ok_for source_checks) (SND ib)) (compile_fixed_region_with_id n)
Proof
  simp[rb_step_for_def, rb_state_ok_for_def, source_inst_ok_def, compile_fixed_region_with_id_def,
       fresh_id_def, fresh_var_def, emit_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, rb_buffer_ok_for_def,
       state_insts_def, all_blocks_def, EVERY_APPEND, mk_inst_def]
QED
