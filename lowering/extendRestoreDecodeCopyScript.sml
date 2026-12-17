Theory extendRestoreDecodeCopy
Ancestors
  compilerInstructionSuffix decodeAbortDefs pointerConfinedDefs pointerClosure context words
  exprLoweringProps loweringShapeDefs loweringShapeRules integer_word compileEnv emitHelper emitHelperProps
  venomInst vyperAST list rich_list pair arithmetic pred_set
  functionInlinerRestoreContract loweringCallBudgetHistory

Definition extend_copy_asserts_def:
  extend_copy_asserts P insts <=>
    !j. j < LENGTH insts /\ (EL j insts).inst_opcode = ASSERT ==>
      ?b. b < j /\
          ~(pure_decode_opcode (EL b insts).inst_opcode \/
            (EL b insts).inst_opcode = ASSERT \/
            ((EL b insts).inst_opcode = NOP /\
             (EL b insts).inst_operands = [] /\ (EL b insts).inst_outputs = [])) /\
          (!p. b <= p /\ p < j ==> ~is_terminator (EL p insts).inst_opcode) /\
          (!p x. b < p /\ p <= j /\ x IN P ==>
                 ~MEM (Var x) (EL p insts).inst_operands)
End

Theorem extend_copy_asserts_append:
  extend_copy_asserts P xs /\ extend_copy_asserts P ys ==>
  extend_copy_asserts P (xs ++ ys)
Proof
  rw[extend_copy_asserts_def] >> Cases_on `j < LENGTH xs` >> fs[EL_APPEND_EQN]
  >- (qpat_x_assum `!k. k < LENGTH xs /\ _ ==> _` drule_all >>
      strip_tac >> qexists_tac `b` >>
      `b < LENGTH xs` by decide_tac >> simp[] >> rpt strip_tac >>
      `p < LENGTH xs` by decide_tac >> simp[] >> metis_tac[]) >>
  `j - LENGTH xs < LENGTH ys` by decide_tac >>
  qpat_x_assum `!k. k < LENGTH ys /\ _ ==> _` drule_all >>
  strip_tac >> qexists_tac `LENGTH xs + b` >>
  simp[] >> rpt strip_tac >>
  `LENGTH xs <= p` by decide_tac >> simp[] >>
  `b <= p - LENGTH xs /\ p - LENGTH xs <= j - LENGTH xs` by decide_tac >>
  Cases_on `p < j` >> Cases_on `LENGTH xs + b < p` >>
  fs[] >> first_x_assum irule >> decide_tac
QED

Definition extend_copy_reads_def:
  extend_copy_reads P insts <=>
    !i v. MEM i insts /\ i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs /\ v IN P ==>
      is_pointer_preserving_op i.inst_opcode /\
      ?x. x IN P /\ MEM (Var x) i.inst_operands
End

Definition extend_copy_slices_def:
  extend_copy_slices a b =
    case DROP (LENGTH a.cs_blocks) (all_blocks b) of
      [] => []
    | bb::rest => DROP (LENGTH a.cs_current_insts) bb.bb_instructions ::
                  MAP (\bb. bb.bb_instructions) rest
End

Theorem extend_copy_slices_prefix:
  all_blocks b = REVERSE a.cs_blocks ++
    [<| bb_label := lbl; bb_instructions := a.cs_current_insts ++ delta |>] ++ tail ==>
  extend_copy_slices a b = delta :: MAP (\bb. bb.bb_instructions) tail
Proof
  strip_tac >> simp[extend_copy_slices_def, DROP_APPEND, DROP_LENGTH_TOO_LONG,
                    DECIDE ``n - (n + 1) = 0``]
QED

Theorem extend_copy_slices_compose:
  cs_extends a b /\ cs_extends b c /\
  EVERY (extend_copy_asserts P) (extend_copy_slices a b) /\
  EVERY (extend_copy_asserts P) (extend_copy_slices b c) ==>
  EVERY (extend_copy_asserts P) (extend_copy_slices a c)
Proof
  rpt strip_tac >>
  qpat_assum `cs_extends a b` (strip_assume_tac o MATCH_MP cs_extends_block_stream) >>
  qpat_assum `cs_extends b c` (strip_assume_tac o MATCH_MP cs_extends_block_stream) >>
  qpat_x_assum `all_blocks b = _` (fn th => assume_tac th >>
    assume_tac (MATCH_MP extend_copy_slices_prefix th)) >>
  qpat_x_assum `all_blocks c = _` (fn th => assume_tac th >>
    assume_tac (MATCH_MP extend_copy_slices_prefix th)) >>
  rename1 `all_blocks b = _ ++ [<|bb_label := _; bb_instructions := _ ++ insts |>] ++ tail` >>
  rename1 `all_blocks c = _ ++ [<|bb_label := _; bb_instructions := _ ++ insts' |>] ++ after` >>
  Cases_on `tail = []`
  >- (gvs[] >>
      qpat_x_assum `all_blocks b = _`
        (mp_tac o AP_TERM ``REVERSE : basic_block list -> basic_block list``) >>
      simp[all_blocks_def, REVERSE_APPEND, basic_block_component_equality] >>
      strip_tac >>
      `extend_copy_slices a c =
        (added_insts a b ++ insts') :: MAP (\bb. bb.bb_instructions) after` by
        (irule extend_copy_slices_prefix >>
         qpat_x_assum `all_blocks c = _` SUBST1_TAC >> simp[APPEND_ASSOC]) >>
      fs[] >> metis_tac[extend_copy_asserts_append]) >>
  `tail = FRONT tail ++ [LAST tail]` by simp[APPEND_FRONT_LAST] >>
  qpat_x_assum `all_blocks b = _`
    (mp_tac o AP_TERM ``REVERSE : basic_block list -> basic_block list``) >>
  qpat_x_assum `tail = FRONT tail ++ [LAST tail]` (fn th =>
    assume_tac th >> PURE_ONCE_REWRITE_TAC [th]) >>
  simp[all_blocks_def, REVERSE_APPEND] >> strip_tac >>
  `(LAST tail).bb_instructions = b.cs_current_insts` by
    (qpat_x_assum `_ = LAST tail` (fn th => ONCE_REWRITE_TAC [GSYM th]) >> simp[]) >>
  `extend_copy_slices a c = insts ::
    MAP (\bb. bb.bb_instructions) (FRONT tail) ++
    [(LAST tail).bb_instructions ++ insts'] ++ MAP (\bb. bb.bb_instructions) after` by
    (`all_blocks c = REVERSE a.cs_blocks ++
       [<| bb_label := a.cs_current_bb; bb_instructions := a.cs_current_insts ++ insts |>] ++
       (FRONT tail ++
        [<|bb_label := b.cs_current_bb; bb_instructions := b.cs_current_insts ++ insts' |>] ++ after)` by
       (qpat_x_assum `all_blocks c = _` SUBST1_TAC >> simp[APPEND_ASSOC]) >>
     qpat_x_assum `all_blocks c = REVERSE a.cs_blocks ++ [_] ++ _`
       (mp_tac o MATCH_MP extend_copy_slices_prefix) >> simp[MAP_APPEND]) >>
  fs[] >> qpat_x_assum `EVERY _ (MAP _ tail)` mp_tac >>
  qpat_x_assum `tail = FRONT tail ++ [LAST tail]` (fn th => ONCE_REWRITE_TAC[th]) >>
  simp[MAP_APPEND, FRONT_APPEND] >> metis_tac[extend_copy_asserts_append]
QED

Definition extend_copy_emits_def:
  extend_copy_emits m <=>
    !s. ci_mono s (SND (m s)) /\
      !P. extend_copy_reads P (added_insts s (SND (m s))) ==>
          EVERY (extend_copy_asserts P) (extend_copy_slices s (SND (m s)))
End

Theorem extend_copy_emits_bind:
  extend_copy_emits m /\ (!v. extend_copy_emits (k v)) ==>
  extend_copy_emits (comp_bind m k)
Proof
  simp[extend_copy_emits_def] >> strip_tac >> gen_tac >>
  Cases_on `m s` >> rename1 `m s = (v,b)` >> simp[comp_bind_def] >>
  `ci_mono s b /\ ci_mono b (SND (k v b))` by metis_tac[pairTheory.SND] >>
  conj_tac >- (irule ci_mono_trans >> qexists_tac `b` >> simp[]) >>
  `cs_extends s b /\ cs_extends b (SND (k v b))` by fs[ci_mono_def] >>
  drule_all added_insts_append >> disch_then SUBST1_TAC >>
  simp[extend_copy_reads_def, MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM] >>
  gen_tac >> strip_tac >> irule extend_copy_slices_compose >> qexists_tac `b` >> simp[] >> conj_tac
  >- (qpat_x_assum `!s. ci_mono s (SND (m s)) /\ _`
        (qspec_then `s` (mp_tac o CONJUNCT2)) >>
      simp[extend_copy_reads_def] >> disch_then irule >> metis_tac[]) >>
  qpat_x_assum `!v s. ci_mono s (SND (k v s)) /\ _`
    (qspecl_then [`v`,`b`] (mp_tac o CONJUNCT2)) >>
  simp[extend_copy_reads_def] >> disch_then irule >> metis_tac[]
QED

Theorem extend_copy_emits_ignore:
  extend_copy_emits m /\ extend_copy_emits n ==>
  extend_copy_emits (comp_ignore_bind m n)
Proof
  `comp_ignore_bind m n = comp_bind m (\_. n)` by
    simp[FUN_EQ_THM, comp_ignore_bind_def, comp_bind_def] >>
  strip_tac >> once_asm_rewrite_tac[] >> irule extend_copy_emits_bind >> simp[]
QED

Theorem extend_copy_emits_without_assert:
  (!s. ci_mono s (SND (m s)) /\
       EVERY (\i. i.inst_opcode <> ASSERT) (added_insts s (SND (m s)))) ==>
  extend_copy_emits m
Proof
  strip_tac >> simp[extend_copy_emits_def] >> gen_tac >>
  first_x_assum (qspec_then `s` strip_assume_tac) >> simp[] >>
  fs[ci_mono_def] >> drule cs_extends_block_stream >> strip_tac >>
  drule extend_copy_slices_prefix >> disch_then SUBST1_TAC >>
  fs[EVERY_FLAT, EVERY_MAP] >>
  rpt strip_tac >>
  `!xs. EVERY (\i. i.inst_opcode <> ASSERT) xs ==> extend_copy_asserts P xs` by
    (simp[extend_copy_asserts_def, EVERY_EL] >> metis_tac[]) >>
  fs[EVERY_MEM] >> metis_tac[EVERY_MEM]
QED

Theorem extend_copy_emits_skips[simp]:
  extend_copy_emits (comp_return w) /\ extend_copy_emits fresh_var /\
  extend_copy_emits (fresh_label tag) /\ extend_copy_emits (new_block lbl)
Proof
  rpt conj_tac >> irule extend_copy_emits_without_assert >>
  simp[ci_mono_comp_return, ci_mono_fresh_var, ci_mono_fresh_label,
       ci_mono_new_block, comp_return_def, fresh_var_def, fresh_label_def,
       new_block_def, added_insts_def, state_insts_def, all_blocks_def,
       DROP_APPEND, DROP_LENGTH_TOO_LONG]
QED

Theorem extend_copy_emits_instruction[simp]:
  opc <> ASSERT ==>
  extend_copy_emits (emit_op opc ops) /\ extend_copy_emits (emit_inst opc ops outs) /\
  extend_copy_emits (emit_void opc ops)
Proof
  strip_tac >> rpt conj_tac >> irule extend_copy_emits_without_assert >> gen_tac
  >- (Cases_on `emit_op opc ops s` >> drule added_insts_emit_op >>
      strip_tac >> simp[mk_inst_def])
  >- (Cases_on `emit_inst opc ops outs s` >> drule added_insts_emit_inst >>
      strip_tac >> simp[mk_inst_def]) >>
  Cases_on `emit_void opc ops s` >> drule added_insts_emit_void >>
  strip_tac >> simp[mk_inst_def]
QED

Theorem extend_copy_emits_typed_bound:
  extend_copy_emits
    (do n <- emit_op MLOAD [src];
        too_long <- emit_op GT [n; Lit (n2w cap)];
        ok <- emit_op ISZERO [too_long];
        emit_void ASSERT [ok];
        return n
     od)
Proof
  simp[extend_copy_emits_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       emit_op_def, emit_void_def, fresh_var_def, fresh_id_def, emit_def,
       ci_mono_def, cs_extends_def, added_insts_def, state_insts_def, all_blocks_def,
       extend_copy_slices_def,
       IS_PREFIX_APPEND, APPEND_ASSOC, DROP_APPEND, DROP_LENGTH_TOO_LONG,
       DECIDE ``a + b - (a + (b + c)) = 0``, DECIDE ``a - (a + c) = 0``,
       extend_copy_reads_def, mk_inst_def] >> rpt strip_tac >>
  simp[extend_copy_asserts_def] >> rpt strip_tac >>
  `j = 0 \/ j = 1 \/ j = 2 \/ j = 3` by decide_tac >>
  gvs[EL_CONS] >> qexists_tac `0` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def, is_terminator_def] >>
  rpt strip_tac >>
  `p = 0 \/ p = 1 \/ p = 2 \/ p = 3` by decide_tac >>
  gvs[EL_CONS, is_terminator_def] >> res_tac >>
  fs[is_pointer_preserving_op_def]
QED

Theorem extend_copy_emits_after_typed_bound:
  (!n. extend_copy_emits (k n)) ==>
  extend_copy_emits
    (do n <- emit_op MLOAD [src];
        too_long <- emit_op GT [n; Lit (n2w cap)];
        ok <- emit_op ISZERO [too_long];
        emit_void ASSERT [ok];
        k n
     od)
Proof
  `!n. comp_bind (comp_return n) k = k n` by simp[FUN_EQ_THM, comp_bind_def, comp_return_def] >>
  strip_tac >>
  `extend_copy_emits (comp_bind
     (do n <- emit_op MLOAD [src];
         too_long <- emit_op GT [n; Lit (n2w cap)];
         ok <- emit_op ISZERO [too_long];
         emit_void ASSERT [ok];
         return n
      od) k)` by
    (irule extend_copy_emits_bind >> simp[extend_copy_emits_typed_bound]) >>
  qpat_x_assum `extend_copy_emits (comp_bind _ k)` mp_tac >>
  simp[comp_bind_assoc, comp_ignore_bind_def]
QED

Theorem extend_copy_emits_memory_ops[simp]:
  extend_copy_emits (compile_copy_memory dst src nbytes) /\
  extend_copy_emits (compile_copy_memory_dynamic dst src len) /\
  extend_copy_emits (compile_with_byte_offset dst off) /\
  extend_copy_emits (compile_store_bytestring src dst)
Proof
  Cases_on `nbytes` >>
  simp[compile_copy_memory_def, compile_copy_memory_dynamic_def,
       compile_with_byte_offset_def, compile_store_bytestring_def,
       compile_bytestring_copy_len_def, comp_bind_assoc] >>
  rpt (conj_tac ORELSE IF_CASES_TAC ORELSE
       (irule extend_copy_emits_bind >> simp[] >> rpt gen_tac)) >> simp[]
QED

val split_copy_emits =
  rpt (FIRST [irule extend_copy_emits_bind, irule extend_copy_emits_ignore, conj_tac] >>
       simp[] >> rpt gen_tac);

Theorem extend_typed_copy_emits:
  (!ce dst dty src sty. extend_copy_emits (compile_store_memory_typed ce dst dty src sty)) /\
  (!ce dst src dtys stys doff soff.
     extend_copy_emits (compile_typed_copy_fields ce dst src dtys stys doff soff)) /\
  (!ce dst dty src sty n. extend_copy_emits (compile_copy_sarray_typed ce dst dty src sty n)) /\
  (!ce dst dty cap src sty.
     extend_copy_emits (compile_copy_dynarray_typed ce dst dty cap src sty)) /\
  (!ce dst src dfs sfs doff soff.
     extend_copy_emits (compile_struct_typed_copy ce dst src dfs sfs doff soff))
Proof
  ho_match_mp_tac compile_store_memory_typed_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> Cases_on `is_word_type dty`
      >- (simp[Once compile_store_memory_typed_def] >> split_copy_emits) >>
      Cases_on `is_bytestring_type dty /\ is_bytestring_type sty`
      >- simp[Once compile_store_memory_typed_def] >>
      Cases_on `acyclic_struct_metadata ce.ce_struct_fields`
      >- (Cases_on `dty` >> Cases_on `sty` >>
          TRY (rename1 `extend_copy_emits
                  (compile_store_memory_typed _ _ (ArrayT _ bd) _ (ArrayT _ bs))` >>
               Cases_on `bd` >> Cases_on `bs`) >>
          gvs[] >> simp[Once compile_store_memory_typed_def] >> fs[]) >>
      simp[Once compile_store_memory_typed_def])
  >- simp[Once compile_store_memory_typed_def]
  >- simp[Once compile_store_memory_typed_def]
  >- (rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def] >>
      split_copy_emits >> simp[])
  >- (rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def] >>
      IF_CASES_TAC >> fs[] >> split_copy_emits >> simp[])
  >- (rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def] >>
      ho_match_mp_tac extend_copy_emits_after_typed_bound >> gen_tac >>
      split_copy_emits >> IF_CASES_TAC >> fs[] >> split_copy_emits >> simp[])
  >- simp[Once compile_store_memory_typed_def] >>
  rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def] >>
  Cases_on `ALOOKUP sfs name` >> gvs[]
  >- (split_copy_emits >> simp[]) >>
  rename1 `SOME pair` >> PairCases_on `pair` >> gvs[] >>
  split_copy_emits >> simp[]
QED

Theorem extend_copy_emits_ptr_ops[simp]:
  extend_copy_emits (compile_ptr_load ctor imm loc addr) /\
  extend_copy_emits (compile_ptr_store ctor imm loc addr w)
Proof
  Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_ptr_load_def, compile_ptr_store_def,
       compile_imm_load_word_def, compile_imm_store_word_def] >>
  split_copy_emits
QED

Theorem extend_copy_emits_word_loop[simp]:
  extend_copy_emits (compile_word_copy_loop_base src dst count_op load_loc store_loc ctor imm)
Proof
  simp[compile_word_copy_loop_base_def] >>
  split_copy_emits >> rpt IF_CASES_TAC >> split_copy_emits >> simp[]
QED

Theorem extend_copy_emits_loop_bookends[simp]:
  extend_copy_emits (begin_slot_loop prefix count_op) /\
  extend_copy_emits (end_slot_loop loop_vars)
Proof
  PairCases_on `loop_vars` >> simp[begin_slot_loop_def, end_slot_loop_def] >> split_copy_emits
QED

Theorem extend_copy_emits_slot_primitives[simp]:
  extend_copy_emits (compile_lit_byte_offset ptr_op off) /\
  extend_copy_emits (compile_bytestring_word_count src) /\
  extend_copy_emits (compile_memory_to_storage src slot n) /\
  extend_copy_emits (compile_memory_to_transient src slot n)
Proof
  Cases_on `ptr_op` >> simp[compile_lit_byte_offset_def, compile_bytestring_word_count_def,
       compile_memory_to_storage_def, compile_memory_to_transient_def,
       compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  split_copy_emits >> rpt IF_CASES_TAC >> split_copy_emits >> simp[]
QED

Theorem extend_slot_copy_emits:
  (!ce src slot ty t. extend_copy_emits (compile_store_slots ce src slot ty t)) /\
  (!ce src slot ms off so t.
     extend_copy_emits (compile_store_slots_members ce src slot ms off so t)) /\
  (!ce src slot elem count_op t.
     extend_copy_emits (compile_copy_elements_to_slots ce src slot elem count_op t))
Proof
  ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> Cases_on `ty` >>
      TRY (rename1 `extend_copy_emits (compile_store_slots _ _ _ (ArrayT _ bd) _)` >>
           Cases_on `bd`) >>
      simp[Once compile_store_slots_def, compile_word_copy_loop_op_def] >>
      rpt IF_CASES_TAC >> fs[] >> split_copy_emits >> simp[])
  >- simp[Once compile_store_slots_def]
  >- (rpt gen_tac >> strip_tac >> simp[Once compile_store_slots_def] >>
      split_copy_emits >> simp[]) >>
  rpt gen_tac >> strip_tac >> simp[Once compile_store_slots_def] >>
  split_copy_emits >> simp[]
QED

Theorem extend_copy_emits_length_check:
  MEM opc [MLOAD; SLOAD; TLOAD; CALLDATALOAD; ILOAD; DLOAD] ==>
  extend_copy_emits
    (do dst_len <- emit_op opc [dst];
        src_len <- emit_op MLOAD [staged];
        total <- emit_op ADD [dst_len; src_len];
        fits <- emit_op LT [total; Lit lim];
        emit_void ASSERT [fits];
        return (dst_len,src_len,total)
     od)
Proof
  strip_tac >>
  simp[extend_copy_emits_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       emit_op_def, emit_void_def, fresh_var_def, fresh_id_def, emit_def,
       ci_mono_def, cs_extends_def, added_insts_def, state_insts_def, all_blocks_def,
       extend_copy_slices_def,
       IS_PREFIX_APPEND, APPEND_ASSOC, DROP_APPEND, DROP_LENGTH_TOO_LONG,
       DECIDE ``a + b - (a + (b + c)) = 0``, DECIDE ``a - (a + c) = 0``, mk_inst_def] >>
  rpt strip_tac >> simp[extend_copy_asserts_def] >> rpt strip_tac >>
  `opc <> ASSERT` by fs[] >>
  `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4` by decide_tac >>
  gvs[EL_CONS] >> qexists_tac `1` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def, is_terminator_def, EL_CONS] >>
  rpt strip_tac >>
  `p = 1 \/ p = 2 \/ p = 3 \/ p = 4` by decide_tac >>
  fs[EL_CONS, is_terminator_def] >>
  fs[extend_copy_reads_def, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR,
     DISJ_IMP_THM, FORALL_AND_THM, is_pointer_preserving_op_def] >>
  metis_tac[]
QED

Theorem extend_copy_emits_load_lengths:
  extend_copy_emits
    (do dst_len <- compile_ptr_load ctor imm loc dst;
        src_len <- emit_op MLOAD [staged];
        total <- emit_op ADD [dst_len; src_len];
        fits <- emit_op LT [total; Lit lim];
        emit_void ASSERT [fits];
        return (dst_len,src_len,total)
     od)
Proof
  Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_ptr_load_def, compile_imm_load_word_def, comp_bind_assoc,
       extend_copy_emits_length_check] >>
  irule extend_copy_emits_bind >> simp[extend_copy_emits_length_check]
QED

Theorem extend_copy_emits_after_load_lengths:
  (!dst_len src_len total. extend_copy_emits (k dst_len src_len total)) ==>
  extend_copy_emits
    (do dst_len <- compile_ptr_load ctor imm loc dst;
        src_len <- emit_op MLOAD [staged];
        total <- emit_op ADD [dst_len; src_len];
        fits <- emit_op LT [total; Lit lim];
        emit_void ASSERT [fits];
        k dst_len src_len total
     od)
Proof
  `!(n:operand # operand # operand) (f:operand # operand # operand -> 'a compiler).
     comp_bind (comp_return n) f = f n` by
    simp[FUN_EQ_THM, comp_bind_def, comp_return_def] >> strip_tac >>
  `extend_copy_emits (comp_bind
     (do dst_len <- compile_ptr_load ctor imm loc dst;
         src_len <- emit_op MLOAD [staged];
         total <- emit_op ADD [dst_len; src_len];
         fits <- emit_op LT [total; Lit lim];
         emit_void ASSERT [fits];
         return (dst_len,src_len,total)
      od) (\(a,b,c). k a b c))` by
    (irule extend_copy_emits_bind >>
     simp[extend_copy_emits_load_lengths, FORALL_PROD]) >>
  qpat_x_assum `extend_copy_emits (comp_bind _ _)` mp_tac >>
  simp[comp_bind_assoc, comp_ignore_bind_def]
QED

Theorem pointer_derived_output_source:
  v <> root /\ v IN pointer_derived_vars func {root} ==>
  ?i. MEM i (fn_insts func) /\ MEM v i.inst_outputs /\
      is_pointer_preserving_op i.inst_opcode /\
      ?x. x IN pointer_derived_vars func {root} /\ MEM (Var x) i.inst_operands
Proof
  rpt strip_tac >> CCONTR_TAC >> fs[] >>
  `pointer_derived_vars func {root} SUBSET (pointer_derived_vars func {root} DELETE v)` suffices_by
    (simp[SUBSET_DEF] >> metis_tac[]) >>
  irule ptr_derived_least >> simp[SUBSET_DEF] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> conj_tac
      >- (irule pointer_derived_vars_closed >> simp[] >> metis_tac[]) >>
      strip_tac >> gvs[] >>
      qpat_x_assum `!i. ~MEM i (fn_insts func) \/ _`
        (qspec_then `inst` mp_tac) >> simp[] >> metis_tac[]) >>
  `root IN pointer_derived_vars func {root}` by
    metis_tac[pointer_derived_vars_roots, IN_SING, FINITE_SING, SUBSET_DEF] >>
  simp[]
QED

Theorem extend_copy_reads_from_unique_outputs:
  (!i. MEM i is /\ i.inst_opcode <> ASSIGN ==>
      MEM i (fn_insts func) /\ ~MEM root i.inst_outputs /\
      !v j. MEM v i.inst_outputs /\ MEM j (fn_insts func) /\
            MEM v j.inst_outputs /\ is_pointer_preserving_op j.inst_opcode ==>
        j = i) ==>
  extend_copy_reads (pointer_derived_vars func {root}) is
Proof
  rw[extend_copy_reads_def] >>
  `v <> root` by metis_tac[] >>
  drule_all pointer_derived_output_source >> metis_tac[]
QED

Theorem extend_copy_asserts_slice:
  hi <= LENGTH xs /\ extend_copy_asserts P (TAKE (hi - lo) (DROP lo xs)) ==>
  !j. lo <= j /\ j < hi /\ (EL j xs).inst_opcode = ASSERT ==>
    ?b. lo <= b /\ b < j /\
        ~(pure_decode_opcode (EL b xs).inst_opcode \/
          (EL b xs).inst_opcode = ASSERT \/
          ((EL b xs).inst_opcode = NOP /\
           (EL b xs).inst_operands = [] /\ (EL b xs).inst_outputs = [])) /\
        !p x. b < p /\ p <= j /\ x IN P ==> ~MEM (Var x) (EL p xs).inst_operands
Proof
  rw[extend_copy_asserts_def] >>
  `!k. k < hi - lo ==> EL k (TAKE (hi - lo) (DROP lo xs)) = EL (lo + k) xs` by
    (rpt strip_tac >> simp[EL_TAKE, EL_DROP] >> decide_tac) >>
  `j - lo < hi - lo /\ lo + (j - lo) = j` by decide_tac >>
  qpat_x_assum `!j. j < LENGTH (TAKE _ _) /\ _ ==> _`
    (qspec_then `j-lo` mp_tac) >>
  `LENGTH (TAKE (hi - lo) (DROP lo xs)) = hi - lo` by simp[LENGTH_TAKE_EQ] >>
  simp[] >> strip_tac >> qexists_tac `lo+b` >>
  `b < hi - lo` by decide_tac >>
  `EL b (TAKE (hi - lo) (DROP lo xs)) = EL (lo+b) xs` by metis_tac[] >>
  fs[] >>
  simp[] >> rpt strip_tac >>
  `b < p-lo /\ p-lo <= j-lo /\ p-lo < hi-lo /\ lo + (p-lo) = p` by decide_tac >>
  qpat_x_assum `!p x. b < p /\ _ ==> _` (qspecl_then [`p-lo`,`x`] mp_tac) >> simp[]
QED

Theorem extend_decode_window_from_slices:
  (!v. (EL a b0.bb_instructions).inst_outputs = [v] ==>
       EVERY (extend_copy_asserts (pointer_derived_vars func {v}))
         (if b0 = bk then [TAKE (r - SUC a) (DROP (SUC a) b0.bb_instructions)]
          else DROP (SUC a) b0.bb_instructions ::
               MAP (\bb. bb.bb_instructions) mids ++ [TAKE r bk.bb_instructions])) ==>
  extend_decode_window_ok func b0 a mids bk r
Proof
  rewrite_tac[extend_decode_window_ok_def, LET_THM] >> rpt strip_tac >>
  `r < LENGTH bk.bb_instructions` by fs[extend_restore_ok_def] >>
  qpat_x_assum `!v. (EL a b0.bb_instructions).inst_outputs = [v] ==> _`
    drule >>
  Cases_on `b0 = bk` >> gvs[EVERY_MAP] >> disch_then strip_assume_tac
  >- (mp_tac (Q.INST [`hi` |-> `r`, `lo` |-> `SUC a`, `xs` |-> `b0.bb_instructions`,
                     `P` |-> `pointer_derived_vars func {v}`] extend_copy_asserts_slice) >>
      simp[LESS_IMP_LESS_OR_EQ] >> metis_tac[]) >>
  rpt conj_tac
  >- (`TAKE (LENGTH b0.bb_instructions - SUC a) (DROP (SUC a) b0.bb_instructions) =
        DROP (SUC a) b0.bb_instructions` by simp[LENGTH_DROP] >>
      mp_tac (Q.INST [`hi` |-> `LENGTH b0.bb_instructions`, `lo` |-> `SUC a`,
                     `xs` |-> `b0.bb_instructions`,
                     `P` |-> `pointer_derived_vars func {v}`] extend_copy_asserts_slice) >>
      simp[] >> metis_tac[])
  >- (simp[EVERY_MEM] >> rpt strip_tac >>
      mp_tac (Q.INST [`hi` |-> `LENGTH bb.bb_instructions`, `lo` |-> `0`,
                     `xs` |-> `bb.bb_instructions`,
                     `P` |-> `pointer_derived_vars func {v}`] extend_copy_asserts_slice) >>
      fs[EVERY_MEM, TAKE_LENGTH_ID] >> metis_tac[]) >>
  mp_tac (Q.INST [`hi` |-> `r`, `lo` |-> `0`, `xs` |-> `bk.bb_instructions`,
                 `P` |-> `pointer_derived_vars func {v}`] extend_copy_asserts_slice) >>
  simp[LESS_IMP_LESS_OR_EQ] >> metis_tac[]
QED

(* Compiler operations own the names they allocate. An explicit loop-counter
   assignment may also target a name reserved by the enclosing operation. *)
Definition extend_copy_output_frame_def:
  extend_copy_output_frame reserved a b <=>
    ci_mono a b /\
    (!i v. MEM i (added_insts a b) /\ MEM v i.inst_outputs ==>
      (i.inst_opcode = ASSIGN /\ MEM v reserved) \/
      (~not_fresh_at a v /\ not_fresh_at b v)) /\
    (!i j v. MEM i (added_insts a b) /\ MEM j (added_insts a b) /\
       i.inst_opcode <> ASSIGN /\ MEM v i.inst_outputs /\ MEM v j.inst_outputs ==>
       i = j)
End

Theorem extend_copy_output_frame_compose:
  EVERY (not_fresh_at a) reserved /\ extend_copy_output_frame reserved a b /\
  extend_copy_output_frame reserved b c ==> extend_copy_output_frame reserved a c
Proof
  simp[extend_copy_output_frame_def] >> strip_tac >>
  `ci_mono a c` by metis_tac[ci_mono_trans] >> simp[] >>
  `cs_extends a b /\ cs_extends b c /\
    a.cs_next_var <= b.cs_next_var /\ b.cs_next_var <= c.cs_next_var` by fs[ci_mono_def] >>
  drule_all added_insts_append >> disch_then SUBST1_TAC >>
  fs[EVERY_MEM] >>
  simp[MEM_APPEND, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, DISJ_IMP_THM, FORALL_AND_THM] >>
  metis_tac[not_fresh_at_mono]
QED

Definition extend_copy_outputs_def:
  extend_copy_outputs reserved m <=>
    !a. EVERY (not_fresh_at a) reserved ==>
        extend_copy_output_frame reserved a (SND (m a))
End

Theorem extend_copy_outputs_bind:
  extend_copy_outputs reserved m /\ (!x. extend_copy_outputs reserved (k x)) ==>
  extend_copy_outputs reserved (comp_bind m k)
Proof
  simp[extend_copy_outputs_def] >> rpt strip_tac >>
  Cases_on `m a` >> rename1 `m a = (x,b)` >> simp[comp_bind_def] >>
  `extend_copy_output_frame reserved a b` by metis_tac[pairTheory.SND] >>
  `a.cs_next_var <= b.cs_next_var` by fs[extend_copy_output_frame_def, ci_mono_def] >>
  irule extend_copy_output_frame_compose >> simp[] >> qexists_tac `b` >> simp[] >>
  `EVERY (not_fresh_at b) reserved` by (fs[EVERY_MEM] >> metis_tac[not_fresh_at_mono]) >>
  metis_tac[]
QED

Theorem extend_copy_outputs_ignore:
  extend_copy_outputs reserved m /\ extend_copy_outputs reserved n ==>
  extend_copy_outputs reserved (comp_ignore_bind m n)
Proof
  simp[comp_ignore_bind_def, extend_copy_outputs_bind]
QED

Theorem extend_copy_outputs_no_outputs[local]:
  (!a. ci_mono a (SND (m a)) /\
       EVERY (\i. i.inst_outputs = []) (added_insts a (SND (m a)))) ==>
  extend_copy_outputs reserved m
Proof
  simp[extend_copy_outputs_def, extend_copy_output_frame_def, EVERY_MEM] >>
  metis_tac[MEM]
QED

Theorem extend_copy_outputs_skips[simp]:
  extend_copy_outputs reserved (comp_return x) /\
  extend_copy_outputs reserved (fresh_label tag) /\
  extend_copy_outputs reserved (new_block lbl)
Proof
  rpt conj_tac >> irule extend_copy_outputs_no_outputs >>
  simp[ci_mono_comp_return, ci_mono_fresh_label, ci_mono_new_block, comp_return_def,
       fresh_label_def, new_block_def, added_insts_def, state_insts_def, all_blocks_def,
       DROP_APPEND, DROP_LENGTH_TOO_LONG]
QED

Theorem extend_copy_outputs_instruction[simp]:
  extend_copy_outputs reserved (emit_op opc ops) /\
  extend_copy_outputs reserved (emit_inst opc ops []) /\
  extend_copy_outputs reserved (emit_void opc ops)
Proof
  rpt conj_tac
  >- (simp[extend_copy_outputs_def, extend_copy_output_frame_def] >> rpt strip_tac >>
      Cases_on `emit_op opc ops a` >> drule added_insts_emit_op >> strip_tac >>
      drule emit_op_facts >> strip_tac >>
      gvs[mk_inst_def])
  >- (irule extend_copy_outputs_no_outputs >> gen_tac >>
      Cases_on `emit_inst opc ops [] a` >> drule added_insts_emit_inst >>
      strip_tac >> simp[mk_inst_def]) >>
  irule extend_copy_outputs_no_outputs >> gen_tac >>
  Cases_on `emit_void opc ops a` >> drule added_insts_emit_void >>
  strip_tac >> simp[mk_inst_def]
QED

Theorem extend_copy_outputs_assign[simp]:
  MEM ctr reserved ==>
  extend_copy_outputs reserved (emit_inst ASSIGN [opnd] [ctr])
Proof
  simp[extend_copy_outputs_def, extend_copy_output_frame_def] >> rpt strip_tac >>
  Cases_on `emit_inst ASSIGN [opnd] [ctr] a` >> drule added_insts_emit_inst >>
  strip_tac >> gvs[mk_inst_def]
QED

Theorem extend_copy_outputs_fresh:
  (!ctr. extend_copy_outputs (ctr::reserved) (k ctr)) ==>
  extend_copy_outputs reserved (comp_bind fresh_var k)
Proof
  simp[extend_copy_outputs_def] >> rpt strip_tac >>
  Cases_on `fresh_var a` >> rename1 `fresh_var a = (ctr,b)` >>
  `b.cs_next_var = a.cs_next_var + 1 /\ ctr = STRING #"%" (toString a.cs_next_var)` by
    gvs[fresh_var_def] >>
  `a.cs_next_var <= b.cs_next_var` by decide_tac >>
  `not_fresh_at b ctr /\ ~not_fresh_at a ctr` by metis_tac[fresh_output_props] >>
  `EVERY (not_fresh_at b) reserved` by (fs[EVERY_MEM] >> metis_tac[not_fresh_at_mono]) >>
  `extend_copy_output_frame (ctr::reserved) b (SND (k ctr b))` by metis_tac[EVERY_DEF] >>
  `ci_mono a b /\ added_insts a b = []` by
    gvs[fresh_var_def, ci_mono_def, cs_extends_refl, cs_extends_def,
       state_insts_def, all_blocks_def, added_insts_def] >>
  fs[extend_copy_output_frame_def, comp_bind_def, ci_mono_def] >>
  qabbrev_tac `c = SND (k ctr b)` >>
  `added_insts a c = added_insts b c` by
    metis_tac[added_insts_append, APPEND_NIL] >>
  simp[] >>
  metis_tac[cs_extends_trans, LESS_EQ_TRANS, not_fresh_at_mono]
QED

Theorem extend_copy_fresh_vars[local]:
  !n a. fresh_vars n a =
    (GENLIST (\k. STRING #"%" (toString (a.cs_next_var + k))) n,
     a with cs_next_var := a.cs_next_var + n)
Proof
  Induct >> simp[fresh_vars_def, comp_return_def, compile_state_fupdcanon] >>
  simp[comp_bind_def, fresh_var_def, GENLIST_CONS, comp_return_def, combinTheory.o_DEF,
       compile_state_fupdcanon, DECIDE ``x + (y + 1) = SUC x + y``,
       DECIDE ``x + SUC y = SUC x + y``]
QED

Theorem extend_copy_outputs_multi[simp]:
  extend_copy_outputs reserved (emit_multi_op opc ops n)
Proof
  simp[extend_copy_outputs_def, emit_multi_op_def, comp_bind_def,
       extend_copy_fresh_vars] >> rpt strip_tac >>
  qabbrev_tac `b = a with cs_next_var := a.cs_next_var + n` >>
  Cases_on `emit_inst opc ops
    (GENLIST (\k. STRING #"%" (toString (k + a.cs_next_var))) n) b` >>
  fs[comp_ignore_bind_def, comp_bind_def, comp_return_def] >>
  rename1 `emit_inst _ _ _ _ = (value,c)` >>
  drule added_insts_emit_inst >> strip_tac >> simp[extend_copy_output_frame_def] >>
  `cs_extends a b /\ state_insts b = state_insts a /\ ci_mono a b` by
    simp[Abbr `b`, ci_mono_def, cs_extends_def, state_insts_def, all_blocks_def] >>
  `ci_mono a c /\ cs_extends b c` by metis_tac[ci_mono_trans, ci_mono_def] >>
  `added_insts a b = []` by simp[added_insts_def] >>
  `added_insts a c = added_insts b c` by metis_tac[added_insts_append, APPEND_NIL] >>
  simp[mk_inst_def, MEM_GENLIST] >> rpt strip_tac >> disj2_tac >>
  conj_tac
  >- (simp[loweringStateRelDefsTheory.not_fresh_at_def] >> qexists_tac `a.cs_next_var + k` >> simp[]) >>
  irule not_fresh_at_mono >> qexists_tac `b` >>
  fs[ci_mono_def, Abbr `b`, loweringStateRelDefsTheory.not_fresh_at_def] >>
  rpt strip_tac >> gvs[] >> fs[ASCIInumbersTheory.toString_11] >> decide_tac
QED

val split_copy_outputs =
  rpt (FIRST [irule extend_copy_outputs_fresh, irule extend_copy_outputs_bind,
              irule extend_copy_outputs_ignore, conj_tac] >>
       simp[] >> rpt gen_tac);

Theorem extend_copy_outputs_memory_ops[simp]:
  extend_copy_outputs reserved (compile_copy_memory dst src nbytes) /\
  extend_copy_outputs reserved (compile_copy_memory_dynamic dst src len) /\
  extend_copy_outputs reserved (compile_with_byte_offset dst off) /\
  extend_copy_outputs reserved (compile_store_bytestring src dst)
Proof
  Cases_on `nbytes` >>
  simp[compile_copy_memory_def, compile_copy_memory_dynamic_def,
       compile_with_byte_offset_def, compile_store_bytestring_def,
       compile_bytestring_copy_len_def, comp_bind_assoc] >>
  split_copy_outputs >> IF_CASES_TAC >> simp[]
QED

Theorem extend_typed_copy_outputs:
  (!ce dst dty src sty reserved. extend_copy_outputs reserved (compile_store_memory_typed ce dst dty src sty)) /\
  (!ce dst src dtys stys doff soff reserved.
     extend_copy_outputs reserved (compile_typed_copy_fields ce dst src dtys stys doff soff)) /\
  (!ce dst dty src sty n reserved. extend_copy_outputs reserved (compile_copy_sarray_typed ce dst dty src sty n)) /\
  (!ce dst dty cap src sty reserved.
     extend_copy_outputs reserved (compile_copy_dynarray_typed ce dst dty cap src sty)) /\
  (!ce dst src dfs sfs doff soff reserved.
     extend_copy_outputs reserved (compile_struct_typed_copy ce dst src dfs sfs doff soff))
Proof
  ho_match_mp_tac compile_store_memory_typed_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> gen_tac >> Cases_on `is_word_type dty`
      >- (simp[Once compile_store_memory_typed_def] >> split_copy_outputs) >>
      Cases_on `is_bytestring_type dty /\ is_bytestring_type sty`
      >- simp[Once compile_store_memory_typed_def] >>
      Cases_on `acyclic_struct_metadata ce.ce_struct_fields`
      >- (Cases_on `dty` >> Cases_on `sty` >>
          TRY (rename1 `extend_copy_outputs _
                  (compile_store_memory_typed _ _ (ArrayT _ bd) _ (ArrayT _ bs))` >>
               Cases_on `bd` >> Cases_on `bs`) >>
          gvs[] >> simp[Once compile_store_memory_typed_def] >> fs[]) >>
      simp[Once compile_store_memory_typed_def])
  >- simp[Once compile_store_memory_typed_def]
  >- simp[Once compile_store_memory_typed_def]
  >- (rpt gen_tac >> strip_tac >> gen_tac >> simp[Once compile_store_memory_typed_def] >>
      split_copy_outputs >> simp[])
  >- (rpt gen_tac >> strip_tac >> gen_tac >> simp[Once compile_store_memory_typed_def] >>
      IF_CASES_TAC >> fs[] >> split_copy_outputs >> simp[])
  >- (rpt gen_tac >> strip_tac >> gen_tac >> simp[Once compile_store_memory_typed_def] >>
      split_copy_outputs >> IF_CASES_TAC >> fs[] >> split_copy_outputs >> simp[])
  >- simp[Once compile_store_memory_typed_def] >>
  rpt gen_tac >> strip_tac >> gen_tac >> simp[Once compile_store_memory_typed_def] >>
  Cases_on `ALOOKUP sfs name` >> gvs[]
  >- (split_copy_outputs >> simp[]) >>
  rename1 `SOME pair` >> PairCases_on `pair` >> gvs[] >>
  split_copy_outputs >> simp[]
QED

Theorem extend_copy_outputs_ptr_ops[simp]:
  extend_copy_outputs reserved (compile_ptr_load ctor imm loc addr) /\
  extend_copy_outputs reserved (compile_ptr_store ctor imm loc addr w)
Proof
  Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_ptr_load_def, compile_ptr_store_def,
       compile_imm_load_word_def, compile_imm_store_word_def] >>
  split_copy_outputs
QED

Theorem extend_copy_outputs_word_loop[simp]:
  extend_copy_outputs reserved (compile_word_copy_loop_base src dst count_op load_loc store_loc ctor imm)
Proof
  simp[compile_word_copy_loop_base_def] >>
  split_copy_outputs >> rpt IF_CASES_TAC >> split_copy_outputs >> simp[]
QED

Theorem extend_copy_outputs_imm[simp]:
  !n src dst off.
    extend_copy_outputs reserved (compile_imm_copy_to_memory ctor imm src dst n off)
Proof
  Induct >> simp[compile_imm_copy_to_memory_def] >> rpt gen_tac >>
  Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_imm_load_word_def] >> split_copy_outputs >>
  rename1 `compile_lit_byte_offset p off` >> Cases_on `p` >> Cases_on `off = 0` >>
  simp[compile_lit_byte_offset_def]
QED

Theorem extend_copy_outputs_unwrap[simp]:
  extend_copy_outputs reserved (unwrap_value ce vv)
Proof
  Cases_on `vv` >> simp[exprLoweringTheory.unwrap_value_def] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `p.ptr_location` >> Cases_on `(type_memory_bytes ce t + 31) DIV 32 = 1` >>
  simp[compile_ensure_in_memory_def, compile_alloc_buffer_def,
       compile_storage_to_memory_def, compile_transient_to_memory_def,
       compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  split_copy_outputs
QED

Theorem extend_copy_outputs_store_memory[simp]:
  extend_copy_outputs reserved (compile_store_memory ce src dst dty sty)
Proof
  simp[compile_store_memory_def, extend_typed_copy_outputs] >>
  rpt IF_CASES_TAC >> simp[extend_typed_copy_outputs]
QED

Theorem extend_slot_loop_expand:
  (do loop <- begin_slot_loop prefix nwords;
      copy_body (FST loop);
      end_slot_loop loop
   od) =
  (do co <- fresh_label (prefix ++ "_cond");
      bo <- fresh_label (prefix ++ "_body");
      ex <- fresh_label (prefix ++ "_exit");
      c <- fresh_var;
      emit_inst ASSIGN [Lit 0w] [c];
      emit_inst JMP [Label co] [];
      new_block co;
      done <- (do lt <- emit_op LT [Var c; nwords]; emit_op ISZERO [lt] od);
      emit_inst JNZ [done; Label ex; Label bo] [];
      new_block bo;
      copy_body c;
      next <- emit_op ADD [Var c; Lit 1w];
      emit_inst ASSIGN [next] [c];
      emit_inst JMP [Label co] [];
      new_block ex;
      return ()
   od)
Proof
  simp[begin_slot_loop_def, end_slot_loop_def, comp_ignore_bind_def,
       comp_bind_assoc, fragFuelTheory.comp_bind_return]
QED


Theorem extend_copy_outputs_slot_loop:
  (!c. extend_copy_outputs (c::reserved) ((copy_body:string -> unit compiler) c)) ==>
  extend_copy_outputs reserved
    (do loop <- begin_slot_loop prefix nwords;
        copy_body (FST loop);
        end_slot_loop loop
     od)
Proof
  strip_tac >> rewrite_tac[extend_slot_loop_expand] >>
  split_copy_outputs
QED

Theorem extend_copy_outputs_slot_primitives[simp]:
  extend_copy_outputs reserved (compile_lit_byte_offset ptr_op off) /\
  extend_copy_outputs reserved (compile_bytestring_word_count src) /\
  extend_copy_outputs reserved (compile_memory_to_storage src slot n) /\
  extend_copy_outputs reserved (compile_memory_to_transient src slot n)
Proof
  Cases_on `ptr_op` >> simp[compile_lit_byte_offset_def, compile_bytestring_word_count_def,
       compile_memory_to_storage_def, compile_memory_to_transient_def,
       compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  split_copy_outputs >> rpt IF_CASES_TAC >> split_copy_outputs >> simp[]
QED

Theorem extend_slot_copy_outputs:
  (!ce src slot ty t reserved. extend_copy_outputs reserved (compile_store_slots ce src slot ty t)) /\
  (!ce src slot ms off so t reserved.
     extend_copy_outputs reserved (compile_store_slots_members ce src slot ms off so t)) /\
  (!ce src slot elem count_op t reserved.
     extend_copy_outputs reserved (compile_copy_elements_to_slots ce src slot elem count_op t))
Proof
  ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> gen_tac >> Cases_on `ty` >>
      TRY (rename1 `extend_copy_outputs _ (compile_store_slots _ _ _ (ArrayT _ bd) _)` >>
           Cases_on `bd`) >>
      simp[Once compile_store_slots_def, compile_word_copy_loop_op_def] >>
      rpt IF_CASES_TAC >> fs[] >> split_copy_outputs >> simp[])
  >- simp[Once compile_store_slots_def]
  >- (rpt gen_tac >> strip_tac >> gen_tac >> simp[Once compile_store_slots_def] >>
      split_copy_outputs >> simp[]) >>
  rpt gen_tac >> strip_tac >> gen_tac >> simp[Once compile_store_slots_def] >>
  mp_tac (Q.INST [`copy_body` |-> `\c.
    do src_off <- emit_op MUL [Var c; Lit (n2w (type_memory_bytes ce elem))];
       src_elem <- emit_op ADD [src; src_off];
       slot_off <- emit_op MUL [Var c; Lit (n2w (type_memory_bytes ce elem DIV 32))];
       slot_elem <- emit_op ADD [slot; slot_off];
       compile_store_slots ce src_elem slot_elem elem t
    od`, `prefix` |-> `"dyn"`, `nwords` |-> `count_op`]
    extend_copy_outputs_slot_loop) >>
  simp[comp_ignore_bind_def, comp_bind_assoc] >>
  disch_then irule >> gen_tac >> split_copy_outputs >> simp[]
QED


Theorem extend_copy_reads_at_frame:
  extend_copy_output_frame [] a b /\ not_fresh_at a root /\
  (!i. MEM i (added_insts a b) ==> MEM i (fn_insts func)) /\
  (!i v. MEM i (fn_insts func) /\ ~MEM i (added_insts a b) /\
         MEM v i.inst_outputs /\ is_pointer_preserving_op i.inst_opcode ==>
     not_fresh_at a v \/ ~not_fresh_at b v) ==>
  extend_copy_reads (pointer_derived_vars func {root}) (added_insts a b)
Proof
  strip_tac >> irule extend_copy_reads_from_unique_outputs >>
  fs[extend_copy_output_frame_def] >> metis_tac[]
QED

Theorem extend_decode_window_slice_append[local]:
  hi <= LENGTH xs /\
  (!i x. MEM i xs /\ MEM (Var x) i.inst_operands /\ x IN Q ==> x IN P) /\
  (!j. lo <= j /\ j < hi /\ (EL j xs).inst_opcode = ASSERT ==>
    ?b. lo <= b /\ b < j /\
        ~(pure_decode_opcode (EL b xs).inst_opcode \/ (EL b xs).inst_opcode = ASSERT \/
          ((EL b xs).inst_opcode = NOP /\ (EL b xs).inst_operands = [] /\
           (EL b xs).inst_outputs = [])) /\
        !p. b < p /\ p <= j ==> ~(?x. x IN P /\ MEM (Var x) (EL p xs).inst_operands)) ==>
  !j. lo <= j /\ j < hi /\ (EL j (xs ++ tail)).inst_opcode = ASSERT ==>
    ?b. lo <= b /\ b < j /\
        ~(pure_decode_opcode (EL b (xs ++ tail)).inst_opcode \/
          (EL b (xs ++ tail)).inst_opcode = ASSERT \/
          ((EL b (xs ++ tail)).inst_opcode = NOP /\ (EL b (xs ++ tail)).inst_operands = [] /\
           (EL b (xs ++ tail)).inst_outputs = [])) /\
        !p. b < p /\ p <= j ==> ~(?x. x IN Q /\ MEM (Var x) (EL p (xs ++ tail)).inst_operands)
Proof
  strip_tac >> gen_tac >> strip_tac >>
  `j < LENGTH xs` by decide_tac >>
  first_x_assum (qspec_then `j` mp_tac) >> gvs[EL_APPEND_EQN] >> strip_tac >>
  qexists_tac `b` >> `b < LENGTH xs` by decide_tac >>
  simp[EL_APPEND_EQN] >> rpt strip_tac >>
  `p < LENGTH xs` by decide_tac >>
  fs[EL_APPEND_EQN] >> metis_tac[EL_MEM]
QED

Theorem extend_decode_window_append_blocks:
  extend_restore_ok func.fn_blocks b0 a mids bk r /\
  extend_decode_window_ok func b0 a mids bk r /\
  b0'.bb_instructions = b0.bb_instructions ++ p /\
  bk'.bb_instructions = bk.bb_instructions ++ q /\
  (b0 = bk <=> b0' = bk') /\ (b0 <> bk ==> p = []) /\
  (!v bb i x. (EL a b0.bb_instructions).inst_outputs = [v] /\
      MEM bb func.fn_blocks /\ MEM i bb.bb_instructions /\ MEM (Var x) i.inst_operands /\
      x IN pointer_derived_vars next {v} ==> x IN pointer_derived_vars func {v}) ==>
  extend_decode_window_ok next b0' a mids bk' r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `a < LENGTH b0.bb_instructions /\ r < LENGTH bk.bb_instructions /\
     MEM b0 func.fn_blocks /\ MEM bk func.fn_blocks /\
     EVERY (\bb. MEM bb func.fn_blocks) mids` by fs[extend_restore_ok_def] >>
  qpat_x_assum `extend_decode_window_ok func _ _ _ _ _`
    (mp_tac o REWRITE_RULE [extend_decode_window_ok_def]) >>
  simp[] >> strip_tac >>
  rewrite_tac[extend_decode_window_ok_def, LET_THM] >>
  rpt strip_tac >>
  `(EL a b0.bb_instructions).inst_outputs = [v]` by
    gvs[EL_APPEND_EQN] >>
  `!bb i x. MEM bb func.fn_blocks /\ MEM i bb.bb_instructions /\
     MEM (Var x) i.inst_operands /\ x IN pointer_derived_vars next {v} ==>
     x IN pointer_derived_vars func {v}` by metis_tac[] >>
  qpat_x_assum `!v. (EL a b0.bb_instructions).inst_outputs = [v] ==> _`
    (qspec_then `v` mp_tac) >> simp[LET_THM] >>
  Cases_on `b0 = bk` >> fs[EVERY_MAP] >> strip_tac
  >- (mp_tac (Q.INST [`xs` |-> `bk.bb_instructions`, `tail` |-> `q`,
                      `lo` |-> `SUC a`, `hi` |-> `r`,
                      `P` |-> `pointer_derived_vars func {v}`,
                      `Q` |-> `pointer_derived_vars next {v}`]
                    extend_decode_window_slice_append) >> simp[LESS_IMP_LESS_OR_EQ] >> metis_tac[]) >>
  rpt conj_tac
  >- (mp_tac (Q.INST [`xs` |-> `b0.bb_instructions`, `tail` |-> `[]`,
                      `lo` |-> `SUC a`, `hi` |-> `LENGTH b0.bb_instructions`,
                      `P` |-> `pointer_derived_vars func {v}`,
                      `Q` |-> `pointer_derived_vars next {v}`]
                    extend_decode_window_slice_append) >> simp[] >> metis_tac[])
  >- (fs[EVERY_MEM] >> gen_tac >> strip_tac >>
       rename1 `MEM middle mids` >>
       mp_tac (Q.INST [`xs` |-> `middle.bb_instructions`, `tail` |-> `[]`,
                       `lo` |-> `0`, `hi` |-> `LENGTH middle.bb_instructions`,
                       `P` |-> `pointer_derived_vars func {v}`,
                       `Q` |-> `pointer_derived_vars next {v}`]
                    extend_decode_window_slice_append) >> simp[] >> metis_tac[]) >>
  mp_tac (Q.INST [`xs` |-> `bk.bb_instructions`, `tail` |-> `q`,
                  `lo` |-> `0`, `hi` |-> `r`,
                  `P` |-> `pointer_derived_vars func {v}`,
                  `Q` |-> `pointer_derived_vars next {v}`]
                extend_decode_window_slice_append) >> simp[LESS_IMP_LESS_OR_EQ] >> metis_tac[]
QED

Theorem extend_decode_window_restrict:
  extend_restore_ok func.fn_blocks b0 a mids bk r /\
  extend_decode_window_ok func b0 a mids bk r /\
  (!i. MEM i (fn_insts next) ==> MEM i (fn_insts func)) ==>
  extend_decode_window_ok next b0 a mids bk r
Proof
  strip_tac >> irule extend_decode_window_append_blocks >> simp[] >>
  qexistsl_tac [`b0`, `bk`, `func`, `[]`, `[]`] >> simp[] >>
  rpt strip_tac >>
  `pointer_derived_vars next {v} SUBSET pointer_derived_vars func {v}` suffices_by
    (simp[SUBSET_DEF] >> metis_tac[]) >>
  irule ptr_derived_least >> simp[] >>
  conj_tac >- (rpt strip_tac >> irule pointer_derived_vars_closed >> simp[] >> metis_tac[]) >>
  metis_tac[pointer_derived_vars_roots, FINITE_SING, SUBSET_DEF, IN_SING]
QED

(* A suffix can add names reachable from the root. Its edges still cannot
   affect the old names if its pointer-producing writes use new names and
   the earlier instructions take no such operands. *)
Theorem extend_decode_pointer_subset_old:
  shape_base_state st /\
  fn_insts func = state_insts st /\ fn_insts next = state_insts st ++ tail /\
  not_fresh_at st root /\
  (!i x. MEM i tail /\ is_pointer_preserving_op i.inst_opcode /\ MEM x i.inst_outputs ==>
     ~not_fresh_at st x) ==>
  pointer_derived_vars next {root} INTER {x | not_fresh_at st x} SUBSET
    pointer_derived_vars func {root}
Proof
  strip_tac >>
  `pointer_derived_vars next {root} SUBSET
     pointer_derived_vars func {root} UNION {x | ~not_fresh_at st x}` suffices_by
    (simp[SUBSET_DEF] >> metis_tac[]) >>
  irule ptr_derived_least >> simp[MEM_APPEND] >>
  reverse conj_tac
  >- (metis_tac[pointer_derived_vars_roots, FINITE_SING, SUBSET_DEF, IN_SING]) >>
  rpt strip_tac >> fs[shape_base_state_def]
  >- (disj1_tac >> irule pointer_derived_vars_closed >> simp[] >> metis_tac[]) >>
  disj2_tac >> metis_tac[]
QED

Theorem extend_decode_pointer_append_counter:
  shape_base_state st /\ fn_insts func = state_insts st /\
  fn_insts next = state_insts st ++
    [mk_inst id ADD [Var ctr; Lit 1w] [tmp]; mk_inst (SUC id) ASSIGN [Var tmp] [ctr]] /\
  not_fresh_at st root /\ not_fresh_at st ctr /\ ~not_fresh_at st tmp ==>
  pointer_derived_vars next {root} INTER {x | not_fresh_at st x} SUBSET
    pointer_derived_vars func {root}
Proof
  strip_tac >>
  `!inst. MEM inst (state_insts st) ==> ~MEM (Var tmp) inst.inst_operands` by
    (fs[shape_base_state_def] >> metis_tac[]) >>
  `tmp NOTIN pointer_derived_vars func {root}` by
    (`pointer_derived_vars func {root} SUBSET {x | not_fresh_at st x}` suffices_by
       (simp[SUBSET_DEF] >> metis_tac[]) >>
     irule ptr_derived_least >> simp[] >> fs[shape_base_state_def] >> metis_tac[]) >>
  qabbrev_tac `old = pointer_derived_vars func {root}` >>
  qabbrev_tac `target = old UNION (if ctr IN old then {tmp} else {})` >>
  `pointer_derived_vars next {root} SUBSET target` suffices_by
    (Cases_on `ctr IN old` >> simp[SUBSET_DEF, Abbr `target`] >> metis_tac[]) >>
  irule ptr_derived_least >> simp[MEM_APPEND, Abbr `target`] >> reverse conj_tac
  >- metis_tac[pointer_derived_vars_roots, FINITE_SING, SUBSET_DEF, IN_SING, Abbr `old`] >>
  rpt gen_tac >> Cases_on `ctr IN old` >> simp[] >>
  rpt strip_tac >> gvs[mk_inst_def, SF DNF_ss, is_pointer_preserving_op_def, Abbr `old`] >>
  fs[] >>
  TRY disj1_tac >> irule pointer_derived_vars_closed >> simp[] >> metis_tac[]
QED
