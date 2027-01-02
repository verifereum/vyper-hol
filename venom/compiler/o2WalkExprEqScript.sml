Theory o2WalkExprEq
Ancestors
  ricfWordKindTrial exprLowering exprLoweringProps compileEnv
  ctorCallFreeRules ctorCallFreeMembership loweringShapeDefs venomInst pointerConfinedDefs
  emitHelper context ctorCallFreeValues exprCallBounds abiEncoder ctorCallFreeABIEncode
  vyperTypeSystem vyperAST vyperValue exprWordOperand exprSafeOperand
  finite_map list pred_set pair

val flat_bytestring_copy_len = SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def,
  comp_bind_assoc, fragFuelTheory.comp_bind_return] compile_bytestring_copy_len_def;

Triviality membership_eqs_keep_needle:
  !elems st.
    EVERY (\i. i.inst_opcode = EQ /\ ~P i ==> ?elem. i.inst_operands = [needle;elem])
      (state_inst_suffix n st) ==>
    EVERY (\i. i.inst_opcode = EQ /\ ~P i ==> ?elem. i.inst_operands = [needle;elem])
      (state_inst_suffix n (SND (emit_membership_eqs needle elems st)))
Proof
  Induct >> simp[emit_membership_eqs_def, comp_return_def] >>
  rpt (FIRST [gen_tac, strip_tac, irule every_state_insts_bind_suffix,
              conj_tac, first_assum irule,
              irule every_state_insts_emit_op_suffix,
              CHANGED_TAC (simp[comp_return_def, mk_inst_def])])
QED

Triviality membership_fold_keep_needle:
  (!rs acc st.
     EVERY (\i. i.inst_opcode = EQ /\ ~P i ==> ?elem. i.inst_operands = [needle;elem])
       (state_inst_suffix n st) ==>
     EVERY (\i. i.inst_opcode = EQ /\ ~P i ==> ?elem. i.inst_operands = [needle;elem])
       (state_inst_suffix n (SND (fold_membership_or acc rs st)))) /\
  (!rs acc st.
     EVERY (\i. i.inst_opcode = EQ /\ ~P i ==> ?elem. i.inst_operands = [needle;elem])
       (state_inst_suffix n st) ==>
     EVERY (\i. i.inst_opcode = EQ /\ ~P i ==> ?elem. i.inst_operands = [needle;elem])
       (state_inst_suffix n (SND (fold_membership_and acc rs st))))
Proof
  conj_tac >> Induct >> simp[fold_membership_or_def, fold_membership_and_def, comp_return_def] >>
  rpt (FIRST [gen_tac, strip_tac, irule every_state_insts_bind_suffix,
              conj_tac, first_assum irule,
              irule every_state_insts_emit_op_suffix,
              CHANGED_TAC (simp[comp_return_def, mk_inst_def])])
QED

Triviality list_membership_keep_needle:
  EVERY (\i. i.inst_opcode = EQ /\ ~P i ==> ?elem. i.inst_operands = [needle;elem])
    (state_inst_suffix n st) ==>
  EVERY (\i. i.inst_opcode = EQ /\ ~P i ==> ?elem. i.inst_operands = [needle;elem])
    (state_inst_suffix n (SND ((if is_in then compile_list_membership_in
                         else compile_list_membership_notin) needle elems st)))
Proof
  Cases_on `is_in` >>
  simp[compile_list_membership_in_def, compile_list_membership_notin_def] >>
  strip_tac >> irule every_state_insts_bind_suffix >>
  simp[membership_eqs_keep_needle] >> Cases >>
  simp[membership_fold_keep_needle, every_state_insts_return_suffix] >>
  rpt strip_tac >> irule every_state_insts_bind_suffix >>
  simp[membership_fold_keep_needle] >>
  rpt strip_tac >> irule every_state_insts_emit_op_suffix >> simp[mk_inst_def]
QED

Theorem word_kind_list_membership_eq:
  (if is_in then compile_list_membership_in else compile_list_membership_notin)
     needle elems st = (r,st') /\
  word_kind_extension Q st WK st WK /\ word_kind_operand WK needle ==>
  ?WK'. word_kind_extension Q st WK st' WK' /\
        st.cs_next_var <= st'.cs_next_var /\ word_kind_operand WK' r /\
        (!i u w. MEM i (state_insts st') /\ ~MEM i (state_insts st) /\
                 i.inst_opcode = EQ /\ i.inst_operands = [Var u;Var w] ==>
                 u IN WK' \/ w IN WK')
Proof
  strip_tac >>
  `word_kind_step Q (\WK st. T)
    ((if is_in then compile_list_membership_in else compile_list_membership_notin)
      needle elems) (\r WK st. word_kind_operand WK r)` by
    (Cases_on `is_in` >> simp[word_kind_step_list_membership]) >>
  fs[word_kind_step_def] >> first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q st WK st' Wout` >>
  qexists_tac `Wout` >> simp[] >> rpt strip_tac >>
  mp_tac (Q.INST [`P` |-> `\i. MEM i (state_insts st)`, `n` |-> `0`]
                   list_membership_keep_needle) >>
  simp[EVERY_MEM] >> disch_then (qspec_then `i` mp_tac) >>
  simp[] >> strip_tac >> gvs[] >>
  fs[word_kind_operand_def, word_kind_extension_def, SUBSET_DEF]
QED

val eq_word_kind = ``
  \a b WK. !i u w. MEM i (state_insts b) /\ ~MEM i (state_insts a) /\
       i.inst_opcode = EQ /\ i.inst_operands = [Var u;Var w] ==>
       u IN WK \/ w IN WK``

val eq_step_tm = ``
  \Q P A m R. !cs v cs' WK.
    word_kind_extension Q cs WK cs WK /\ A WK cs /\ m cs = (v,cs') ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          cs.cs_next_var <= cs'.cs_next_var /\ R v WK' cs' /\
          (P ==> ^eq_word_kind cs cs' WK')``

fun eq_step ty = inst [Type.alpha |-> ty] eq_step_tm

Triviality eq_word_kind_trans:
  ^eq_word_kind a b WA /\ ^eq_word_kind b c WB /\ WA SUBSET WB ==>
  ^eq_word_kind a c WB
Proof
  simp[SUBSET_DEF] >> rpt strip_tac >>
  Cases_on `MEM i (state_insts b)` >> metis_tac[]
QED

Theorem eq_step_bind:
  ^(eq_step Type.alpha) Q P A m post /\
  (!v. ^(eq_step Type.beta) Q P (post v) (f v) R) ==>
  ^(eq_step Type.beta) Q P A (comp_bind m f) R
Proof
  BETA_TAC >> rpt strip_tac >>
  Cases_on `m cs` >> gvs[comp_bind_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK mid WM` >>
  `word_kind_extension Q mid WM mid WM` by
    (fs[word_kind_extension_def] >> metis_tac[]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q mid WM cs' WC` >>
  qexists_tac `WC` >> simp[] >>
  conj_tac >- metis_tac[word_kind_extension_trans] >>
  strip_tac >>
  mp_tac (Q.INST [`a` |-> `cs`, `b` |-> `mid`, `c` |-> `cs'`,
                  `WA` |-> `WM`, `WB` |-> `WC`] eq_word_kind_trans) >>
  fs[word_kind_extension_def] >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Triviality eq_step_let:
  ^(eq_step Type.alpha) Q P A m post /\
  (!v. ^(eq_step Type.beta) Q P (post v) (f v) R) ==>
  ^(eq_step Type.beta) Q P A (\st. let (v,st') = m st in f v st') R
Proof
  `(\st. let (v,st') = m st in f v st') = comp_bind m f` by
    simp[FUN_EQ_THM, comp_bind_def] >>
  pop_assum SUBST1_TAC >> ACCEPT_TAC eq_step_bind
QED

Theorem eq_step_no_new_eq:
  word_kind_step Q A m R /\
  (!a v b i u w. m a = (v,b) /\ MEM i (state_insts b) /\
       i.inst_opcode = EQ /\ i.inst_operands = [Var u;Var w] ==>
       MEM i (state_insts a)) ==>
  ^eq_step_tm Q P A m R
Proof
  simp[word_kind_step_def] >> rpt strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[] >> metis_tac[]
QED

Triviality emit_op_new_eq_operands:
  emit_op opc ops st = (r,st') /\ MEM i (state_insts st') /\
  ~MEM i (state_insts st) /\ i.inst_opcode = EQ ==>
  opc = EQ /\ i.inst_operands = ops
Proof
  simp[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       fresh_var_def, fresh_id_def, emit_def, state_insts_def, all_blocks_def,
       MAP_APPEND, FLAT_APPEND, mk_inst_def] >>
  rpt strip_tac >> gvs[]
QED

Triviality eq_step_emit_op:
  word_kind_step Q A (emit_op opc ops) R /\
  (!WK st u w. A WK st /\ P /\ opc = EQ /\ ops = [Var u;Var w] ==>
       u IN WK \/ w IN WK) ==>
  ^(eq_step ``:operand``) Q P A (emit_op opc ops) R
Proof
  simp[word_kind_step_def] >> rpt strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[] >> rpt strip_tac >>
  drule_all emit_op_new_eq_operands >> strip_tac >>
  fs[word_kind_extension_def, SUBSET_DEF] >> metis_tac[]
QED

Triviality ptr_load_keeps_inst_predicate:
  (!id opc ops outs. opc <> EQ ==> R (mk_inst id opc ops outs)) /\
  EVERY R (state_insts st) ==>
  EVERY R (state_insts (SND (compile_ptr_load ctor imm loc addr st)))
Proof
  rpt strip_tac >>
  `!opc ops s. opc <> EQ /\ EVERY R (state_insts s) ==>
      EVERY R (state_insts (SND (emit_op opc ops s)))` by
    (rpt strip_tac >> irule every_state_insts_emit_op >> simp[]) >>
  Cases_on `loc` >>
  simp[compile_ptr_load_def, compile_imm_load_word_def] >>
  Cases_on `ctor` >> Cases_on `imm` >> simp[] >>
  irule every_state_insts_bind >> simp[]
QED

Triviality array_membership_eq_operands:
  EVERY (\i. i.inst_opcode = EQ ==> P i \/
             (?op. i.inst_operands = [op;len]) \/ (?op. i.inst_operands = [op;needle]))
    (state_insts st) ==>
  EVERY (\i. i.inst_opcode = EQ ==> P i \/
             (?op. i.inst_operands = [op;len]) \/ (?op. i.inst_operands = [op;needle]))
    (state_insts (SND (compile_array_membership_loop needle arr len es off
                      (compile_ptr_load ctor imm loc) bound is_in st)))
Proof
  strip_tac >> Cases_on `bound` >> Cases_on `is_in` >>
  simp[compile_array_membership_loop_def] >>
  rpt (FIRST [irule every_state_insts_bind, irule every_state_insts_ignore_bind,
              irule every_state_insts_emit_op, irule every_state_insts_emit_inst,
              irule ptr_load_keeps_inst_predicate, conj_tac, gen_tac, strip_tac,
              CHANGED_TAC (simp[every_state_insts_fresh_var,
                every_state_insts_fresh_label, every_state_insts_new_block,
                every_state_insts_return, mk_inst_def]),
              first_assum ACCEPT_TAC, IF_CASES_TAC])
QED

Triviality ptr_load_no_new_eq:
  compile_ptr_load ctor imm loc addr st = (v,st') /\
  MEM i (state_insts st') /\ i.inst_opcode = EQ ==>
  MEM i (state_insts st)
Proof
  strip_tac >>
  mp_tac (Q.INST [`R` |-> `\i. i.inst_opcode = EQ ==> MEM i (state_insts st)`]
                  ptr_load_keeps_inst_predicate) >>
  simp[mk_inst_def, EVERY_MEM] >> disch_then (qspec_then `i` mp_tac) >> simp[]
QED

Theorem eq_step_ptr_load:
  ^(eq_step ``:operand``) Q P (\WK st. P ==> word_kind_operand WK needle)
    (compile_ptr_load ctor imm loc addr)
    (\v WK st. P ==> word_kind_operand WK needle /\ word_kind_operand WK v)
Proof
  irule eq_step_no_new_eq >> conj_tac >- metis_tac[ptr_load_no_new_eq] >>
  rw[word_kind_step_def] >>
  `?WK'. word_kind_extension Q st WK st' WK' /\
          (!u. v = Var u ==> u IN WK')` by
    (irule compile_ptr_load_word_kind >> fs[word_kind_extension_def] >>
     metis_tac[]) >>
  rename1 `word_kind_extension Q st WK st' Wout` >>
  qexists_tac `Wout` >> simp[word_kind_operand_def] >>
  conj_tac >- metis_tac[ci_mono_compile_ptr_load, ci_mono_def, SND] >>
  fs[word_kind_extension_def] >> metis_tac[word_kind_operand_mono, word_kind_operand_def]
QED

Triviality eq_step_array_loop:
  ^(eq_step ``:operand``) Q P
    (\WK st. P ==> word_kind_operand WK needle /\ word_kind_operand WK len)
    (compile_array_membership_loop needle arr len es off
        (compile_ptr_load ctor imm loc) bound is_in)
    (\r WK st. word_kind_operand WK r)
Proof
  mp_tac (Q.INST [`loader` |-> `compile_ptr_load ctor imm loc`,
                  `arr_op` |-> `arr`, `len_op` |-> `len`]
                    word_kind_step_array_membership_loop) >>
  simp[word_kind_keep_compile_ptr_load, word_kind_step_def] >>
  rpt strip_tac >> first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[] >> rpt strip_tac >>
  mp_tac (Q.INST [`P` |-> `\i. MEM i (state_insts cs)`,
                  `st` |-> `cs`] array_membership_eq_operands) >>
  simp[EVERY_MEM] >> disch_then (qspec_then `i` mp_tac) >>
  simp[] >> strip_tac >> gvs[] >>
  fs[word_kind_extension_def, word_kind_operand_def, SUBSET_DEF]
QED

Theorem word_kind_var_membership_eq:
  ^(eq_step ``:operand``) Q P (\WK st. P ==> word_kind_operand WK needle)
    (compile_var_array_membership ce needle vv rhs is_in)
    (\r WK st. word_kind_operand WK r)
Proof
  Cases_on `vv_location vv` >> Cases_on `rhs` >>
  simp[compile_var_array_membership_def, LET_THM] >>
  TRY (rename1 `case bd of Fixed _ => _ | Dynamic _ => _` >>
       Cases_on `bd` >> simp[]) >>
  simp[fragFuelTheory.comp_bind_return] >>
  FIRST [
    simp[word_kind_operand_def] >>
    MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [word_kind_operand_def]
      (Q.INST [`len` |-> `Lit n`] eq_step_array_loop)),
    qmatch_goalsub_abbrev_tac `comp_bind load_part loop_part _ = _` >>
    mp_tac (Q.INST
      [`A` |-> `\WK st. P ==> word_kind_operand WK needle`,
       `R` |-> `\r WK st. word_kind_operand WK r`,
       `post` |-> `\v WK st. P ==> word_kind_operand WK needle /\ word_kind_operand WK v`,
       `m` |-> `load_part`, `f` |-> `loop_part`]
      (INST_TYPE [Type.beta |-> ``:operand``, Type.alpha |-> ``:operand``] eq_step_bind)) >>
    BETA_TAC >> impl_tac
    >- (simp[Abbr `load_part`, Abbr `loop_part`] >> conj_tac
        >- MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_ptr_load) >>
        gen_tac >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_array_loop)) >>
    simp[]]
QED

Theorem word_kind_bytestring_hash_eq:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_bytestring_hash hash_addr) (\r WK st. need ==> word_kind_operand WK r)
Proof
  irule eq_step_no_new_eq >> conj_tac
  >- (simp[compile_bytestring_hash_def, comp_bind_def, LET_THM] >>
      rpt gen_tac >>
      Cases_on `emit_op ADD [hash_addr; Lit 32w] a` >>
      rename1 `emit_op ADD _ a = (data_ptr,sa)` >> simp[] >>
      Cases_on `emit_op MLOAD [hash_addr] sa` >>
      rename1 `emit_op MLOAD _ sa = (hash_len,sb)` >> simp[] >>
      rpt strip_tac >> CCONTR_TAC >>
      Cases_on `MEM i (state_insts sa)`
      >- (drule_all emit_op_new_eq_operands >> simp[]) >>
      Cases_on `MEM i (state_insts sb)` >>
      drule_all emit_op_new_eq_operands >> simp[]) >>
  MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
    (Q.INST [`P` |-> `need`, `x` |-> `hash_addr`] word_kind_step_hash))
QED

val convert_simps =
  [compile_type_convert_def, compile_int_clamp_def, load_bytestring_as_word_def,
   LET_THM, comp_bind_def, comp_return_def, emit_op_def, emit_void_def,
   comp_ignore_bind_def, emit_inst_def, emit_def, fresh_var_def, fresh_id_def]

Triviality int_to_bytesm_eq_operands:
  compile_type_convert v conv st = (r,st') /\
  MEM i (state_insts st') /\ ~MEM i (state_insts st) /\ i.inst_opcode = EQ ==>
  (?sg bits bytes. conv = ConvIntToBytesM sg bits bytes) /\
  ?ext. i.inst_operands = [v;ext]
Proof
  Cases_on `conv` >> strip_tac >> gvs convert_simps >>
  rpt (BasicProvers.FULL_CASE_TAC >> gvs convert_simps) >>
  gvs[state_insts_def, all_blocks_def, FLAT_APPEND, MAP_APPEND, mk_inst_def]
QED

Triviality eq_step_stack_val:
  ^(eq_step ``:operand``) Q P A m (\op WK st. P ==> word_kind_operand WK op) /\
  (P ==> is_word_type ann) ==>
  ^(eq_step ``:vyper_value``) Q P A (\st. as_stack_val ann (m st))
    (\vv WK st. P ==> is_word_type (vv_type vv) /\
        (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  BETA_TAC >> rpt strip_tac >>
  Cases_on `m cs` >> gvs[as_stack_val_def, vv_type_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> fs[word_kind_operand_def] >> metis_tac[]
QED

Triviality eq_step_compare_words:
  ^(eq_step ``:operand``) Q P (\WK st. P ==> word_kind_operand WK x)
    (emit_op EQ [x;y]) (\r WK st. P ==> word_kind_operand WK r)
Proof
  irule eq_step_emit_op >>
  simp[word_kind_operand_def] >>
  irule (SIMP_RULE (srw_ss()) [word_kind_operand_def] word_kind_step_emit_cond_word) >>
  simp[is_pointer_preserving_op_def]
QED

Triviality eq_step_iszero:
  ^(eq_step ``:operand``) Q P A (emit_op ISZERO [x])
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  irule eq_step_emit_op >> simp[] >>
  irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def]
QED

fun eq_stack_tac pre action th =
  mp_tac (Q.INST [`A` |-> pre, `m` |-> action] eq_step_stack_val) >>
  simp[] >> impl_tac >- MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] th) >>
  simp[]

Theorem word_kind_hash_compare_eq:
  (P ==> is_word_type ann) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. P ==> word_kind_operand WK h1)
    (\st. if eq then as_stack_val ann (emit_op EQ [h1;h2] st)
          else let (r,mid) = emit_op EQ [h1;h2] st in
               as_stack_val ann (emit_op ISZERO [r] mid))
    (\vv WK st. P ==> is_word_type (vv_type vv) /\
       (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  strip_tac >> Cases_on `eq` >> simp[]
  >- eq_stack_tac `\WK st. P ==> word_kind_operand WK h1`
                   `emit_op EQ [h1;h2]` eq_step_compare_words >>
  mp_tac (Q.INST
    [`A` |-> `\WK st. P ==> word_kind_operand WK h1`,
     `m` |-> `emit_op EQ [h1;h2]`,
     `post` |-> `\r WK st. P ==> word_kind_operand WK r`,
     `f` |-> `\r st. as_stack_val ann (emit_op ISZERO [r] st)`,
     `R` |-> `\vv WK st. P ==> is_word_type (vv_type vv) /\
        (!t u. vv = StackValue t (Var u) ==> u IN WK)`]
    (INST_TYPE [Type.alpha |-> ``:operand``, Type.beta |-> ``:vyper_value``] eq_step_let)) >>
  simp[] >> impl_tac >> simp[] >> conj_tac
  >- MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_compare_words) >>
  qx_gen_tac `comp` >>
  eq_stack_tac `\WK st. P ==> word_kind_operand WK comp`
    `emit_op ISZERO [comp]`
    (Q.INST [`A` |-> `\WK st. P ==> word_kind_operand WK comp`] eq_step_iszero)
QED

val no_variable_eq = ``
  \old i. i.inst_opcode = EQ /\ ~MEM i old ==>
          !u w. i.inst_operands <> [Var u;Var w]``

val no_variable_eq_tac =
  rpt (FIRST [irule every_state_insts_bind, irule every_state_insts_ignore_bind,
              irule every_state_insts_emit_op, irule every_state_insts_emit_void,
              irule every_state_insts_emit_inst, irule ptr_load_keeps_inst_predicate,
              conj_tac, gen_tac, strip_tac, first_assum ACCEPT_TAC,
              CHANGED_TAC (simp[every_state_insts_fresh_var,
                every_state_insts_fresh_label, every_state_insts_new_block,
                every_state_insts_return, mk_inst_def]),
              IF_CASES_TAC])

Triviality literal_copy_no_variable_eq:
  EVERY (^no_variable_eq old) (state_insts st) ==>
  EVERY (^no_variable_eq old)
    (state_insts (SND (compile_word_copy_loop src dst n loc LocMemory ctor st)))
Proof
  simp[compile_word_copy_loop_def, compile_word_copy_loop_op_def,
       compile_word_copy_loop_base_def, compile_ptr_store_def, LET_THM] >>
  no_variable_eq_tac
QED

Triviality lit_byte_offset_no_variable_eq:
  EVERY (^no_variable_eq old) (state_insts st) ==>
  EVERY (^no_variable_eq old)
    (state_insts (SND (compile_lit_byte_offset addr n st)))
Proof
  Cases_on `addr` >> simp[compile_lit_byte_offset_def] >>
  no_variable_eq_tac
QED

Triviality imm_copy_no_variable_eq:
  !n off st. EVERY (^no_variable_eq old) (state_insts st) ==>
  EVERY (^no_variable_eq old)
    (state_insts (SND (compile_imm_copy_to_memory ctor imm src dst n off st)))
Proof
  Induct >> simp[compile_imm_copy_to_memory_def, comp_return_def] >>
  rpt (FIRST [irule every_state_insts_bind, irule every_state_insts_ignore_bind,
              conj_tac, gen_tac, strip_tac, first_assum irule,
              CHANGED_TAC (simp[lit_byte_offset_no_variable_eq,
                GSYM (cj 5 compile_ptr_load_def)])]) >>
  no_variable_eq_tac >>
  fs[SIMP_RULE (srw_ss()) [] lit_byte_offset_no_variable_eq] >>
  first_assum irule >> first_assum ACCEPT_TAC
QED

Triviality ensure_memory_no_variable_eq:
  EVERY (^no_variable_eq old) (state_insts st) ==>
  EVERY (^no_variable_eq old)
    (state_insts (SND (compile_ensure_in_memory addr loc bytes n ctor imm st)))
Proof
  Cases_on `loc` >>
  simp[compile_ensure_in_memory_def, compile_alloc_buffer_def,
       compile_storage_to_memory_def, compile_transient_to_memory_def] >>
  rpt (FIRST [CHANGED_TAC (simp[imm_copy_no_variable_eq, literal_copy_no_variable_eq]),
              irule every_state_insts_bind, irule every_state_insts_ignore_bind,
              conj_tac, gen_tac, strip_tac, first_assum ACCEPT_TAC, IF_CASES_TAC]) >>
  no_variable_eq_tac >>
  fs[SIMP_RULE (srw_ss()) [] imm_copy_no_variable_eq,
     SIMP_RULE (srw_ss()) [] literal_copy_no_variable_eq]
QED

Triviality ensure_memory_eq_mem:
  compile_ensure_in_memory addr loc bytes n ctor imm st = (r,st') /\
  MEM i (state_insts st') /\
  i.inst_opcode = EQ /\ i.inst_operands = [Var u;Var w] ==>
  MEM i (state_insts st)
Proof
  strip_tac >>
  mp_tac (Q.INST [`old` |-> `state_insts st`] ensure_memory_no_variable_eq) >>
  simp[EVERY_MEM] >> disch_then (qspec_then `i` mp_tac) >> simp[]
QED

Triviality unwrap_no_variable_eq:
  unwrap_value ce vv st = (r,st') /\ MEM i (state_insts st') /\
  i.inst_opcode = EQ /\ i.inst_operands = [Var u;Var w] ==>
  MEM i (state_insts st)
Proof
  Cases_on `vv` >> simp[unwrap_value_def, comp_return_def] >>
  IF_CASES_TAC >- metis_tac[ptr_load_no_new_eq] >>
  BasicProvers.PURE_TOP_CASE_TAC >> simp[comp_return_def] >>
  metis_tac[ensure_memory_eq_mem]
QED

Theorem eq_step_unwrap:
  ^(eq_step ``:operand``) Q P
    (\WK st. typed_word ==> is_word_type (vv_type child) /\
       (!t u. child = StackValue t (Var u) ==> u IN WK))
    (unwrap_value ce child) (\r WK st. typed_word ==> word_kind_operand WK r)
Proof
  irule eq_step_no_new_eq >> conj_tac >- metis_tac[unwrap_no_variable_eq] >>
  mp_tac (Q.INST [`P` |-> `typed_word`,
                  `vv` |-> `child`, `cenv` |-> `ce`] word_kind_step_unwrap) >>
  simp[]
QED

fun eq_bind_tac (arg_type, result_type) pre post result first second =
  qmatch_goalsub_abbrev_tac `comp_bind first_part second_part _ = _` >>
  mp_tac (Q.INST [`A` |-> pre, `post` |-> post, `R` |-> result,
                  `m` |-> `first_part`, `f` |-> `second_part`]
    (INST_TYPE [Type.alpha |-> arg_type, Type.beta |-> result_type] eq_step_bind)) >>
  BETA_TAC >> impl_tac
  >- (qunabbrev_tac `first_part` >> qunabbrev_tac `second_part` >>
      CONV_TAC (DEPTH_CONV BETA_CONV) >> conj_tac >- first >> second) >>
  simp[]

Triviality eq_step_lower_value:
  ^(eq_step ``:vyper_value``) Q P A (cfn (ce:compile_env) (ty:type) (e:expr))
    (\vv WK st. typed_word ==> is_word_type (vv_type vv) /\
       (!t u. vv = StackValue t (Var u) ==> u IN WK)) ==>
  ^(eq_step ``:operand``) Q P A (lower_value cfn ce ty e)
    (\r WK st. typed_word ==> word_kind_operand WK r)
Proof
  simp[lower_value_def] >> strip_tac >>
  eq_bind_tac (``:vyper_value``,``:operand``) `A`
    `\vv WK st. typed_word ==> is_word_type (vv_type vv) /\
       (!t u. vv = StackValue t (Var u) ==> u IN WK)`
    `\r WK st. typed_word ==> word_kind_operand WK r`
    (first_assum ACCEPT_TAC)
    (gen_tac >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_unwrap))
QED

val expr_env_ok = ``
  \env cenv. (!id t. FLOOKUP env.var_types id = SOME t ==>
       well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
       cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
    (!fid ds d. fid IN FDOM env.fn_sigs /\
       ALOOKUP cenv.ce_func_defaults (nsid_to_string fid) = SOME ds /\
       MEM d ds ==>
       ?denv. denv.fn_sigs = env.fn_sigs /\
         (!id t. FLOOKUP denv.var_types id = SOME t ==>
            well_formed_type denv.type_defs t) /\
         well_typed_expr denv d)``

val expr_typed = ``\env cenv e. well_typed_expr env e /\ ^expr_env_ok env cenv``

val child_claim = ``
  \cenv ty e cs vv cs' Q WK.
    compile_expr cenv ty e cs = (vv,cs') /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
           not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
      (!env. ^expr_typed env cenv e ==>
        (is_word_type (expr_type e) ==> is_word_type (vv_type vv) /\
         (!t u. vv = StackValue t (Var u) ==> u IN WK')) /\
        ^eq_word_kind cs cs' WK')``

Triviality eq_step_child:
  (!cs vv cs' WK. expr_size e + cenv_defaults_size ce < sz ==>
     ^child_claim ce ty e cs vv cs' Q WK) /\
  (P ==> ?env. ^expr_typed env ce e) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (expr_child_callback sz compile_expr ce ty e)
    (\vv WK st. P /\ is_word_type (expr_type e) ==> is_word_type (vv_type vv) /\
       (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  Cases_on `expr_size e + cenv_defaults_size ce < sz` >>
  simp[expr_child_callback_def] >> rpt strip_tac
  >- (qpat_x_assum `!cs vv cs' WK. _` (qspecl_then [`cs`,`v`,`cs'`,`WK`] mp_tac) >>
      simp[] >> impl_tac >- (fs[word_kind_extension_def] >> metis_tac[]) >>
      disch_then (qx_choose_then `Wout` strip_assume_tac) >>
      qexists_tac `Wout` >> simp[] >>
      conj_tac >- metis_tac[cj 1 compile_expr_grows] >>
      strip_tac >>
      qpat_assum `P:bool` (fn typed =>
        qpat_assum `P ==> ?env. _` (qx_choose_then `wtenv` strip_assume_tac o C MATCH_MP typed)) >>
      qpat_x_assum `!env. well_typed_expr env e /\ _ ==> _`
        (qspec_then `wtenv` mp_tac) >> simp[] >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      strip_tac >> first_assum ACCEPT_TAC) >>
  fs[invalid_expr_call_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
      emit_inst_def, fresh_id_def, emit_def] >>
  qexists_tac `WK` >>
  gvs[word_kind_extension_def, word_kind_closed_def, state_insts_def,
      all_blocks_def, MAP_APPEND, FLAT_APPEND, vv_type_def, mk_inst_def,
      loweringStateRelDefsTheory.not_fresh_at_def] >>
  rpt conj_tac >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

val stack_word = ``\vv WK (st:compile_state). P ==> is_word_type (vv_type vv) /\
      (!t u. vv = StackValue t (Var u) ==> u IN WK)``

val tracked_operand = ``\r WK (st:compile_state). P ==> word_kind_operand WK r``

fun eq_let_tac (arg_type, result_type) pre post result m f first second =
  mp_tac (Q.INST [`A` |-> pre, `post` |-> post, `R` |-> result,
                  `m` |-> m, `f` |-> f]
    (INST_TYPE [Type.alpha |-> arg_type, Type.beta |-> result_type] eq_step_let)) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> impl_tac
  >- (conj_tac >- first >> second) >> simp[comp_bind_def]

Triviality eq_step_preserve_operand:
  ^(eq_step Type.alpha) Q P (\WK st. T) m (\r WK st. T) ==>
  ^(eq_step Type.alpha) Q P (\WK st. P ==> word_kind_operand WK held) m
    (\r WK st. P ==> word_kind_operand WK held)
Proof
  simp[] >> rpt strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[] >> CCONTR_TAC >>
  fs[word_kind_extension_def] >> metis_tac[word_kind_operand_mono]
QED

val hash_operand = ``
  \cfn ce (ct:type) e st. case bytestring_literal_hash e of
    SOME h => (Lit h,st)
  | NONE => let (addr,mid) = lower_value cfn ce ct e st in
            compile_bytestring_hash addr mid``

Triviality eq_step_hash_operand:
  ^(eq_step ``:operand``) Q P (\WK st. T) (lower_value cfn ce (ct:type) e)
    (\r WK st. T) ==>
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (^hash_operand cfn ce ct e) (\r WK st. need ==> word_kind_operand WK r)
Proof
  simp_tac bool_ss [] >> strip_tac >> Cases_on `bytestring_literal_hash e` >> simp[]
  >- eq_let_tac (``:operand``,``:operand``) `\WK st. T` `\r WK st. T`
       `\r WK st. need ==> word_kind_operand WK r`
       `lower_value cfn ce (ct:type) (e:expr)` `compile_bytestring_hash`
       (fs[] >> first_assum ACCEPT_TAC)
       (gen_tac >> simp[] >>
        MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] word_kind_bytestring_hash_eq)) >>
  rpt strip_tac >> qexists_tac `WK` >> gvs[word_kind_operand_def] >>
  metis_tac[]
QED

val hash_cmp = ``
  \ann op h1 h2 st. if op = Eq then as_stack_val ann (emit_op EQ [h1;h2] st)
  else let (r,mid) = emit_op EQ [h1;h2] st in
       as_stack_val ann (emit_op ISZERO [r] mid)``

Theorem word_kind_step_bop_hash_eq:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (lower_value cfn ce (expr_type e1) e1) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (lower_value cfn ce (expr_type e1) e2) (\r WK st. T) /\
  (P ==> is_word_type ann) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (\st. let (h1,st2) = ^hash_operand cfn ce (expr_type e1) e1 st in
          let (h2,st4) = ^hash_operand cfn ce (expr_type e1) e2 st2 in
          ^hash_cmp ann op h1 h2 st4) ^stack_word
Proof
  simp_tac bool_ss [] >> strip_tac >>
  eq_let_tac (``:operand``,``:vyper_value``) `\WK st. T`
    `\r WK st. P ==> word_kind_operand WK r` `^stack_word`
    `^hash_operand cfn ce (expr_type e1) e1`
    `\h1 st2. let (h2,st4) = ^hash_operand cfn ce (expr_type e1) e2 st2 in
                ^hash_cmp ann op h1 h2 st4`
    (mp_tac (Q.INST [`e` |-> `e1`, `ct` |-> `expr_type e1`]
        (Q.INST [`need` |-> `P`] eq_step_hash_operand)) >>
     simp[])
    (qx_gen_tac `h1` >>
     eq_let_tac (``:operand``,``:vyper_value``) `\WK st. P ==> word_kind_operand WK h1`
       `\r WK st. P ==> word_kind_operand WK h1` `^stack_word`
       `^hash_operand cfn ce (expr_type e1) e2` `^hash_cmp ann op h1`
       (mp_tac (Q.INST [`held` |-> `h1`,
                         `m` |-> `^hash_operand cfn ce (expr_type e1) e2`]
          (INST_TYPE [Type.alpha |-> ``:operand``] eq_step_preserve_operand)) >>
        simp[] >> impl_tac
        >- (mp_tac (Q.INST [`e` |-> `e2`, `ct` |-> `expr_type e1`, `need` |-> `F`]
              eq_step_hash_operand) >> simp[]) >>
        simp[])
       (qx_gen_tac `h2` >> Cases_on `op = Eq` >>
        mp_tac (Q.INST [`eq` |-> `op = Eq`] word_kind_hash_compare_eq) >>
        simp[]))
QED

Triviality eq_step_multi_exprs:
  (!e. MEM e elems ==>
    ^(eq_step ``:operand``) Q P (\WK st. T)
      (lower_value cfn ce (expr_type e) e) (\r WK st. T)) ==>
  ^(eq_step ``:operand list``) Q P (\WK st. T)
    (compile_multi_exprs cfn ce elems) (\rs WK st. T)
Proof
  Induct_on `elems` >> simp[compile_multi_exprs_def, LET_THM, comp_return_def]
  >- (rpt strip_tac >> qexists_tac `WK` >> gvs[] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `^(eq_step ``:operand list``) Q P (\WK st. T)
    (compile_multi_exprs cfn ce elems) (\rs WK st. T)` by
    (qpat_x_assum `(!e. MEM e elems ==> _) ==> _` mp_tac >> simp[] >>
     impl_tac >- (gen_tac >> strip_tac >> first_x_assum (qspec_then `e` mp_tac) >> simp[]) >>
     simp[]) >>
  eq_bind_tac (``:operand``,``:operand list``) `\WK st. T` `\r WK st. T` `\rs WK st. T`
    (qpat_x_assum `!e. e = h \/ _ ==> _` (qspec_then `h` mp_tac) >> simp[])
    (qx_gen_tac `op` >>
     eq_bind_tac (``:operand list``,``:operand list``) `\WK st. T` `\rs WK st. T` `\rs WK st. T`
       (fs[] >> first_assum ACCEPT_TAC)
       (simp[comp_return_def] >> rpt strip_tac >> qexists_tac `WK` >> gvs[] >> metis_tac[]))
QED

Triviality eq_step_list_membership:
  ^(eq_step ``:operand``) Q P (\WK st. P ==> word_kind_operand WK needle)
    (if is_in then compile_list_membership_in needle elems else
                   compile_list_membership_notin needle elems) ^tracked_operand
Proof
  Cases_on `P` >> simp[]
  >- (rpt strip_tac >> mp_tac (Q.INST [ `st` |-> `cs`, `st'` |-> `cs'`, `r` |-> `v`]
          word_kind_list_membership_eq) >>
      Cases_on `is_in` >> gvs[]) >>
  Cases_on `is_in` >> simp[] >>
  rpt strip_tac >>
  mp_tac (Q.INST [`es` |-> `elems`]
    word_kind_step_list_membership) >>
  simp[word_kind_step_def] >> metis_tac[]
QED

Triviality eq_step_membership_stack:
  (P ==> is_word_type ann) /\
  ^(eq_step ``:operand``) Q P (\WK st. P ==> word_kind_operand WK needle) m
     (\r WK st. word_kind_operand WK r) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. P ==> word_kind_operand WK needle)
    (\st. as_stack_val ann (m st)) ^stack_word
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`A` |-> `\WK st. P ==> word_kind_operand WK needle`] eq_step_stack_val) >>
  simp[] >> impl_tac >- (rpt strip_tac >> first_x_assum (drule_all_then strip_assume_tac) >>
                        rename1 `word_kind_extension Q cs WK cs' Wout` >>
                        qexists_tac `Wout` >> simp[] >> first_assum ACCEPT_TAC) >> simp[]
QED

Theorem word_kind_step_bop_membership_eq:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (lower_value cfn ce (expr_type e1) e1) ^tracked_operand /\
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (cfn ce (expr_type e2) e2) (\vv WK st. T) /\
  (!a b n elems e. e2 = Builtin a (MakeArray b n) elems /\ MEM e elems ==>
    ^(eq_step ``:operand``) Q P (\WK st. T)
      (lower_value cfn ce (expr_type e) e) (\r WK st. T)) /\
  (P ==> is_word_type ann) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (\st. let (needle,st1) = lower_value cfn ce (expr_type e1) e1 st in
          case e2 of
            Builtin _ (MakeArray _ _) elems =>
              (let (elem_ops,st2) = compile_multi_exprs cfn ce elems st1 in
               if is_in then as_stack_val ann (compile_list_membership_in needle elem_ops st2)
               else as_stack_val ann (compile_list_membership_notin needle elem_ops st2))
          | _ => let (vv,st2) = cfn ce (expr_type e2) e2 st1 in
                 as_stack_val ann (compile_var_array_membership ce needle vv (expr_type e2) is_in st2))
    ^stack_word
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `!needle. ^(eq_step ``:vyper_value``) Q P (\WK st. P ==> word_kind_operand WK needle)
      (\st. let (vv,st2) = cfn ce (expr_type e2) e2 st in
             as_stack_val ann (compile_var_array_membership ce needle vv (expr_type e2) is_in st2))
      ^stack_word` by
    (qx_gen_tac `needle` >>
     eq_let_tac (``:vyper_value``,``:vyper_value``)
       `\WK st. P ==> word_kind_operand WK needle`
       `\vv WK st. P ==> word_kind_operand WK needle` `^stack_word`
       `cfn (ce:compile_env) (expr_type e2) e2`
       `\vv st. as_stack_val ann (compile_var_array_membership ce needle vv (expr_type e2) is_in st)`
       (mp_tac (Q.INST [`held` |-> `needle`, `m` |-> `cfn (ce:compile_env) (expr_type e2) e2`]
           (INST_TYPE [Type.alpha |-> ``:vyper_value``] eq_step_preserve_operand)) >> simp[])
       (qx_gen_tac `vv` >>
        mp_tac (Q.INST [`m` |-> `compile_var_array_membership ce needle vv (expr_type e2) is_in`]
          eq_step_membership_stack) >>
        simp[] >> impl_tac
        >- MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] word_kind_var_membership_eq) >>
        simp[])) >>
  `!a b n elems needle. e2 = Builtin a (MakeArray b n) elems ==>
     ^(eq_step ``:vyper_value``) Q P (\WK st. P ==> word_kind_operand WK needle)
       (\st. let (ops,st2) = compile_multi_exprs cfn ce elems st in
              if is_in then as_stack_val ann (compile_list_membership_in needle ops st2)
              else as_stack_val ann (compile_list_membership_notin needle ops st2)) ^stack_word` by
    (rpt gen_tac >> strip_tac >>
     eq_let_tac (``:operand list``,``:vyper_value``)
       `\WK st. P ==> word_kind_operand WK needle`
       `\rs WK st. P ==> word_kind_operand WK needle` `^stack_word`
       `compile_multi_exprs cfn ce elems`
       `\ops st. if is_in then as_stack_val ann (compile_list_membership_in needle ops st)
                 else as_stack_val ann (compile_list_membership_notin needle ops st)`
       (mp_tac (Q.INST [`held` |-> `needle`, `m` |-> `compile_multi_exprs cfn ce elems`]
           (INST_TYPE [Type.alpha |-> ``:operand list``] eq_step_preserve_operand)) >>
        simp[] >> impl_tac >- (mp_tac (Q.INST [`elems` |-> `elems`] eq_step_multi_exprs) >>
          simp[] >> impl_tac
          >- (gen_tac >> strip_tac >>
              qpat_x_assum `!a b n es e. _ /\ MEM e es ==> _`
                (qspecl_then [`a`,`b`,`n`,`elems`,`e`] mp_tac) >> simp[]) >>
          simp[]) >> simp[])
       (qx_gen_tac `ops` >>
        mp_tac (Q.INST [`A` |-> `\WK st. P ==> word_kind_operand WK needle`,
                        `m` |-> `if is_in then compile_list_membership_in needle ops else
                                             compile_list_membership_notin needle ops`]
          eq_step_stack_val) >>
        mp_tac (Q.INST [`elems` |-> `ops`] eq_step_list_membership) >>
        Cases_on `is_in` >> simp[])) >>
  eq_let_tac (``:operand``,``:vyper_value``) `\WK st. T` `^tracked_operand` `^stack_word`
     `lower_value cfn ce (expr_type e1) e1`
     `\needle st1. case e2 of
        Builtin _ (MakeArray _ _) elems =>
          (let (elem_ops,st2) = compile_multi_exprs cfn ce elems st1 in
           if is_in then as_stack_val ann (compile_list_membership_in needle elem_ops st2)
           else as_stack_val ann (compile_list_membership_notin needle elem_ops st2))
        | _ => let (vv,st2) = cfn ce (expr_type e2) e2 st1 in
               as_stack_val ann (compile_var_array_membership ce needle vv (expr_type e2) is_in st2)`
     (simp[] >> first_assum ACCEPT_TAC)
     (qx_gen_tac `needle` >>
      qpat_x_assum `!needle:operand. _` (qspec_then `needle` assume_tac) >>
      Cases_on `e2` >> gs[] >>
      TRY (rename1 `case bi of MakeArray _ _ => _ | _ => _` >> Cases_on `bi` >> gs[]) >>
      FIRST [first_assum ACCEPT_TAC,
        qpat_x_assum `!needle:operand. _` (qspec_then `needle` ACCEPT_TAC)])
QED

val child_ih = ``
  \ce sz Q. !e ty cs vv cs' WK. expr_size e + cenv_defaults_size ce < sz ==>
      ^child_claim ce ty e cs vv cs' Q WK``

Triviality eq_step_lower_child:
  ^child_ih ce sz Q /\ (P ==> ?env. ^expr_typed env ce e) /\
  (need ==> P /\ is_word_type (expr_type e)) ==>
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (lower_value (expr_child_callback sz compile_expr) ce ty e)
    (\r WK st. need ==> word_kind_operand WK r)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`A` |-> `\(WK:string set) (st:compile_state). T`,
                  `cfn` |-> `expr_child_callback sz compile_expr`,
                  `typed_word` |-> `need`] eq_step_lower_value) >>
  simp[] >> impl_tac
  >- (mp_tac eq_step_child >> simp[] >> impl_tac
      >- (qpat_x_assum `!e ty cs vv cs' WK. _`
           (qspecl_then [`e`,`ty`] mp_tac) >> simp[arithmeticTheory.ADD_COMM]) >>
      disch_then assume_tac >> qx_genl_tac [`cs`,`v`,`cs'`,`WK`] >> strip_tac >>
      first_x_assum (drule_all_then strip_assume_tac) >>
      rename1 `word_kind_extension Q cs WK cs' Wout` >>
      qexists_tac `Wout` >> simp[] >> rpt conj_tac >> metis_tac[]) >>
  simp[]
QED

val membership_bop = ``(bop = In \/ bop = NotIn) /\ is_ArrayT (expr_type (HD (TL args)))``
val hash_bop = ``is_bytestring_type (expr_type (HD args)) /\ (bop = Eq \/ bop = NotEq)``

Theorem word_kind_bop_cases:
  ^child_ih ce (list_size expr_size args + cenv_defaults_size ce) Q /\
  (^membership_bop \/ ^hash_bop) ==>
  ^(eq_step ``:vyper_value``) Q (?env. ^expr_typed env ce (Builtin ann (Bop bop) args))
    (\WK st. T) (compile_builtin_dispatch ce ann ty (Bop bop) args)
    (\vv WK st. (?env. ^expr_typed env ce (Builtin ann (Bop bop) args)) ==>
       is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  simp_tac bool_ss [] >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  qabbrev_tac `P = ?env. ^expr_typed env ce (Builtin ann (Bop bop) args)` >>
  qabbrev_tac `e1 = HD args` >> qabbrev_tac `e2 = HD (TL args)` >>
  qabbrev_tac `sz = list_size expr_size args + cenv_defaults_size ce` >>
  `!e. (e = e1 \/ e = e2 \/ (?a b n es. e2 = Builtin a (MakeArray b n) es /\ MEM e es)) ==>
       P ==> ?env. ^expr_typed env ce e` by
    (simp[Abbr `P`, Abbr `e1`, Abbr `e2`,
          well_typed_expr_def, well_typed_builtin_app_def] >>
     rpt strip_tac >> qexists_tac `env` >>
     gvs[LENGTH_EQ_NUM_compute, well_typed_expr_def, EVERY_MEM] >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
       drule_all constSubstCorrectTheory.frame_well_typed_exprs_member >> simp[]]) >>
  `P ==> is_word_type ann /\ (^membership_bop ==> is_word_type (expr_type e1))` by
    (simp[Abbr `P`, Abbr `e1`, well_typed_expr_def, well_typed_builtin_app_def] >>
     strip_tac >> gvs[LENGTH_EQ_NUM_compute] >>
     rpt (first_x_assum DISJ_CASES_TAC >> gvs[]) >>
     gvs[well_typed_binop_def, is_word_type_def, membership_element_word_boundary] >>
     Cases_on `expr_type e2` >> gvs[is_ArrayT_def]) >>
  `!e ct need. (e = e1 \/ e = e2 \/ (?a b n es. e2 = Builtin a (MakeArray b n) es /\ MEM e es)) /\
       (need ==> P /\ is_word_type (expr_type e)) ==>
      ^(eq_step ``:operand``) Q P (\WK st. T)
        (lower_value (expr_child_callback sz compile_expr) ce ct e)
        (\r WK st. need ==> word_kind_operand WK r)` by
    (rpt gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
     mp_tac (Q.INST [`ty` |-> `ct:type`] eq_step_lower_child) >>
     simp[arithmeticTheory.ADD_COMM] >>
     impl_tac >- (gs[arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >> simp[]) >>
  `^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (expr_child_callback sz compile_expr ce (expr_type e2) e2) (\v WK st. T)` by
    (mp_tac (Q.INST [`e` |-> `e2`, `ty` |-> `expr_type e2`] eq_step_child) >>
     simp[] >> impl_tac
     >- (qpat_x_assum `!e ty cs vv cs' WK. _` (qspecl_then [`e2`,`expr_type e2`] mp_tac) >>
         simp[Abbr `sz`, arithmeticTheory.ADD_COMM]) >>
     disch_then assume_tac >> rpt strip_tac >>
     first_x_assum (drule_all_then strip_assume_tac) >>
     rename1 `word_kind_extension Q cs WK cs' Wout` >>
     qexists_tac `Wout` >> simp[] >> first_assum ACCEPT_TAC) >>
  ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  simp[compile_builtin_dispatch_body_def, LET_THM] >>
  Cases_on `^membership_bop` >> simp[]
  >- (mp_tac (Q.INST [`cfn` |-> `expr_child_callback sz compile_expr`, `is_in` |-> `bop = In`]
         word_kind_step_bop_membership_eq) >>
      simp[] >> impl_tac
      >- (conj_tac
          >- (`P ==> is_word_type (expr_type e1)` by
                (strip_tac >> qpat_x_assum `P ==> _ /\ _` mp_tac >> simp[]) >>
              qpat_assum `P ==> is_word_type (expr_type e1)` (fn needle_word =>
                qpat_assum `!e (ct:type) (need:bool). _`
                  (qspecl_then [`e1`,`expr_type e1`,`P`]
                    (ACCEPT_TAC o C MATCH_MP needle_word o SIMP_RULE (srw_ss()) [])))) >>
          rpt gen_tac >> strip_tac >>
          qpat_x_assum `!e (ct:type) (need:bool). _`
            (qspecl_then [`e`,`expr_type e`,`F`] mp_tac) >> simp[]) >>
      simp[Abbr `P`, Abbr `e1`, Abbr `e2`, Abbr `sz`, arithmeticTheory.ADD_COMM, LET_THM, ETA_THM]) >>
  mp_tac (Q.INST [`cfn` |-> `expr_child_callback sz compile_expr`, `op` |-> `bop`]
    word_kind_step_bop_hash_eq) >>
  simp[] >> impl_tac
  >- (conj_tac >- (first_x_assum (qspecl_then [`e1`,`expr_type e1`,`F`] mp_tac) >> simp[]) >>
      first_x_assum (qspecl_then [`e2`,`expr_type e1`,`F`] mp_tac) >> simp[]) >>
  gs[Abbr `P`, Abbr `e1`, Abbr `e2`, Abbr `sz`, arithmeticTheory.ADD_COMM, LET_THM, ETA_THM]
QED

Triviality eq_step_dispatch_claim:
  ^(eq_step ``:vyper_value``) Q (?env. ^expr_typed env cenv e)
    (\WK st. T) m
    (\vv WK st. (?env. ^expr_typed env cenv e) ==>
       is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK)) /\
  m cs = (vv,cs') /\
  (!v. v IN WK ==> not_fresh_at cs v) /\
  (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==> not_fresh_at cs x) /\
  word_kind_closed Q (state_insts cs) WK ==>
  ?WK'. word_kind_extension Q cs WK cs' WK' /\
    (!env. ^expr_typed env cenv e ==>
       (is_word_type ann ==> is_word_type (vv_type vv) /\
        (!t u. vv = StackValue t (Var u) ==> u IN WK')) /\
       ^eq_word_kind cs cs' WK')
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[] >> gen_tac >> strip_tac >>
  SUBGOAL_THEN ``?env. ^expr_typed env cenv e`` assume_tac
  >- (qexists_tac `env` >> simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  fs[] >> first_assum ACCEPT_TAC
QED

val frame_pre = ``
  (!v. v IN WK ==> not_fresh_at cs v) /\
  (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==> not_fresh_at cs x) /\
  word_kind_closed Q (state_insts cs) WK``

fun dispatch_claim compiled typed = ``
  ^compiled = (vv,cs') /\ ^frame_pre ==>
  ?WK'. word_kind_extension Q cs WK cs' WK' /\
    (!env. ^expr_typed env cenv ^typed ==>
       (is_word_type ann ==> is_word_type (vv_type vv) /\
        (!t u. vv = StackValue t (Var u) ==> u IN WK')) /\
       ^eq_word_kind cs cs' WK')``

Theorem compile_builtin_dispatch_bop_word_kind_eq_cases:
  ^child_ih cenv (list_size expr_size args + cenv_defaults_size cenv) Q /\
  (^membership_bop \/ ^hash_bop) ==>
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty (Bop bop) args cs``
                   ``Builtin ann (Bop bop) args``)
Proof
  simp_tac bool_ss [] >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >> strip_tac >>
  mp_tac (Q.INST [`e` |-> `Builtin ann (Bop bop) args`,
                  `m` |-> `compile_builtin_dispatch cenv ann ty (Bop bop) args`]
    eq_step_dispatch_claim) >>
  simp[] >> disch_then irule >> conj_tac >- (
    mp_tac (Q.INST [`ce` |-> `cenv:compile_env`] word_kind_bop_cases) >>
    gs[] >> (impl_tac >- first_assum ACCEPT_TAC) >> simp[]) >>
  first_assum ACCEPT_TAC
QED

Theorem eq_step_preserve_no_variable_eq:
  word_kind_step Q A m R /\
  (!cs. EVERY (^no_variable_eq (state_insts cs)) (state_insts (SND (m cs)))) ==>
  ^eq_step_tm Q P A m R
Proof
  strip_tac >> irule eq_step_no_new_eq >> simp[] >>
  rpt strip_tac >> CCONTR_TAC >>
  qpat_x_assum `!cs. EVERY _ _` (qspec_then `a` mp_tac) >>
  simp[EXISTS_MEM] >> qexists_tac `i` >> simp[]
QED

Theorem eq_step_carry:
  (!W W'. H W /\ W SUBSET W' ==> H W') /\
  ^eq_step_tm Q P A m R ==>
  ^eq_step_tm Q P (\WK st. A WK st /\ H WK) m
    (\r WK st. R r WK st /\ H WK)
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[] >> fs[word_kind_extension_def] >> metis_tac[]
QED

Triviality eq_step_ignore_bind:
  ^(eq_step Type.alpha) Q P A m (\r WK st. B WK st) /\
  ^(eq_step Type.beta) Q P B n R ==>
  ^(eq_step Type.beta) Q P A (comp_ignore_bind m n) R
Proof
  simp[comp_ignore_bind_def] >> MATCH_ACCEPT_TAC
    (SIMP_RULE (srw_ss()) [] (Q.INST [`post` |-> `\r WK st. B WK st`,
                                    `f` |-> `\r. n`] eq_step_bind))
QED

Theorem eq_step_emit_tracked:
  opc <> ALLOCA /\ opc <> DALLOCA /\ opc <> PARAM /\
  (is_pointer_preserving_op opc ==>
   !WK st u. P /\ A WK st /\ MEM (Var u) ops ==> u IN WK) /\
  (!WK st u w. A WK st /\ P /\ opc = EQ /\ ops = [Var u;Var w] ==>
       u IN WK \/ w IN WK) ==>
  ^(eq_step ``:operand``) Q P A (emit_op opc ops)
    ^tracked_operand
Proof
  strip_tac >> irule eq_step_emit_op >> simp[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule word_kind_step_emit_cond_word >> simp[word_kind_operand_def] >> metis_tac[]
QED

Theorem eq_step_emit_void:
  opc <> EQ ==>
  ^(eq_step ``:unit``) Q P (\WK st. T) (emit_void opc ops) (\r WK st. T)
Proof
  strip_tac >> irule eq_step_preserve_no_variable_eq >>
  conj_tac
  >- (gen_tac >> irule every_state_insts_emit_void >> simp[EVERY_MEM, mk_inst_def]) >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [combinTheory.K_DEF] word_kind_step_keep_under) >>
  simp[SIMP_RULE (srw_ss()) [combinTheory.K_DEF] word_kind_keep_emit_void]
QED

Theorem eq_step_return:
  (!WK st. A WK st ==> R r WK st) ==>
  ^eq_step_tm Q P A (comp_return r) R
Proof
  simp[comp_return_def] >> rpt strip_tac >> qexists_tac `WK` >> simp[] >> metis_tac[]
QED

Theorem eq_step_bind_plain:
  ^(eq_step Type.alpha) Q P A m (\v WK st. A WK st) /\
  (!v. ^(eq_step Type.beta) Q P A (f v) R) ==>
  ^(eq_step Type.beta) Q P A (comp_bind m f) R
Proof
  simp[] >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
    (Q.INST [`post` |-> `\v WK st. A WK st`] eq_step_bind))
QED

Theorem eq_step_keep_eq_free:
  (!WK. word_kind_keep Q WK (K T) m (K (K T))) /\
  (!cs. EVERY (^no_variable_eq (state_insts cs)) (state_insts (SND (m cs)))) ==>
  ^eq_step_tm Q P (\WK st. H WK) m (\r WK st. H WK)
Proof
  strip_tac >> irule eq_step_preserve_no_variable_eq >>
  conj_tac >- first_assum ACCEPT_TAC >>
  mp_tac (Q.INST [`A` |-> `H:string set -> bool`]
    word_kind_step_keep_under) >>
  simp[combinTheory.K_DEF]
QED

Theorem eq_step_emit_keep:
  opc <> EQ \/ (!u w. ops <> [Var u;Var w]) ==>
  ^(eq_step ``:operand``) Q P (\WK st. H WK) (emit_op opc ops) (\r WK st. H WK)
Proof
  strip_tac >> irule eq_step_keep_eq_free >>
  simp[word_kind_keep_emit_op] >>
  gen_tac >> irule every_state_insts_emit_op >> simp[EVERY_MEM, mk_inst_def]
QED

Triviality eq_step_assert_keep:
  (!WK st. H WK ==> R () WK st) ==>
  ^(eq_step ``:unit``) Q P (\WK st. H WK) (emit_void ASSERT ops) R
Proof
  strip_tac >>
  mp_tac (Q.INST [`m` |-> `emit_void ASSERT ops`]
    (INST_TYPE [Type.alpha |-> ``:unit``] eq_step_keep_eq_free)) >>
  simp[word_kind_keep_emit_void, EVERY_MEM] >>
  impl_tac
  >- (simp[GSYM EVERY_MEM] >> gen_tac >> irule every_state_insts_emit_void >>
      simp[EVERY_MEM, mk_inst_def]) >>
  rpt strip_tac >> first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[] >> metis_tac[]
QED

fun eq_rule theorem =
  simp[] >> ho_match_mp_tac (SIMP_RULE (srw_ss()) [] theorem) >> CONV_TAC (DEPTH_CONV ETA_CONV)

Triviality eq_step_signed_cmp_assert:
  (opc = SLT \/ opc = SGT) ==>
  ^(eq_step ``:unit``) Q P (\WK st. T)
    (do y_neg <- emit_op SLT [y; Lit 0w];
        res_cmp_x <- emit_op opc [res; x];
        ok <- emit_op EQ [y_neg; res_cmp_x];
        emit_void ASSERT [ok]
     od)
    (\r WK st. T)
Proof
  simp_tac bool_ss [] >> disch_then assume_tac >>
  eq_bind_tac (``:operand``,``:unit``) `\WK st. T` `^tracked_operand` `\r WK st. T`
    (mp_tac (Q.INST [`A` |-> `\WK st. T`, `opc` |-> `SLT`, `ops` |-> `[y;Lit 0w]`]
       eq_step_emit_tracked) >> simp[is_pointer_preserving_op_def])
    (qx_gen_tac `neg_word` >>
     eq_bind_tac (``:operand``,``:unit``)
       `\WK st. P ==> word_kind_operand WK neg_word`
       `\r WK st. P ==> word_kind_operand WK neg_word` `\r WK st. T`
       (mp_tac (Q.INST [`H` |-> `\WK. P ==> word_kind_operand WK neg_word`,
                        `ops` |-> `[res:operand;x]`] eq_step_emit_keep) >> gvs[])
       (qx_gen_tac `cmp_word` >>
        eq_bind_tac (``:operand``,``:unit``)
          `\WK st. P ==> word_kind_operand WK neg_word` `^tracked_operand` `\r WK st. T`
          (MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_compare_words))
          (qx_gen_tac `ok_word` >> mp_tac (Q.INST
             [`H` |-> `\WK. P ==> word_kind_operand WK ok_word`, `R` |-> `\r WK st. T`,
              `ops` |-> `[ok_word:operand]`] eq_step_assert_keep) >> simp[])))
QED

Triviality clamp_no_variable_eq:
  EVERY (^no_variable_eq old) (state_insts st) ==>
  EVERY (^no_variable_eq old) (state_insts (SND (compile_clamp v ty st)))
Proof
  Cases_on `type_bounds ty` >> simp[compile_clamp_def, LET_THM] >>
  no_variable_eq_tac
QED

Triviality eq_step_then_return:
  ^(eq_step Type.alpha) Q P (\WK st. T) m (\r WK st. T) ==>
  ^(eq_step Type.beta) Q P (\WK st. T) (comp_ignore_bind m (comp_return res))
    (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`A` |-> `\WK st. T`, `B` |-> `\WK st. T`, `R` |-> `\r WK st. T`,
                  `n` |-> `comp_return (res:'b)`] eq_step_ignore_bind) >>
  simp[comp_return_def] >> impl_tac
  >- (rpt strip_tac >> qexists_tac `WK` >> simp[] >> metis_tac[]) >>
  simp[]
QED

val keep_no_output_tac =
  REPEAT (FIRST [irule word_kind_keep_bind_plain >> conj_tac,
                 gen_tac >> BETA_TAC,
                 irule word_kind_keep_return_plain,
                 irule word_kind_keep_emit_op,
                 irule word_kind_keep_emit_void,
                 irule word_kind_keep_emit_inst_empty,
                 irule word_kind_keep_clamp,
                 IF_CASES_TAC >> simp[]])

Triviality eq_step_checked_clamp:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (clamp_and_return res ty) (\r WK st. T)
Proof
  simp[clamp_and_return_def, comp_ignore_bind_def] >>
  mp_tac (Q.INST [`m` |-> `compile_clamp res ty`, `res` |-> `res:operand`]
    (INST_TYPE [Type.alpha |-> ``:unit``, Type.beta |-> ``:operand``] eq_step_then_return)) >>
  simp[comp_ignore_bind_def] >> impl_tac
  >- (mp_tac (Q.INST [`H` |-> `\WK. T`, `m` |-> `compile_clamp res ty`]
          (INST_TYPE [Type.alpha |-> ``:unit``] eq_step_keep_eq_free)) >>
      simp[word_kind_keep_clamp] >> impl_tac
      >- (gen_tac >> irule (SIMP_RULE (srw_ss()) [] clamp_no_variable_eq) >>
          simp[EVERY_MEM]) >> simp[]) >>
  simp[]
QED

Triviality eq_step_signed_cmp_return:
  (opc = SLT \/ opc = SGT) ==>
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (do y_neg <- emit_op SLT [y; Lit 0w];
        res_cmp_x <- emit_op opc [res; x];
        ok <- emit_op EQ [y_neg; res_cmp_x];
        emit_void ASSERT [ok];
        comp_return res
     od)
    (\r WK st. T)
Proof
  simp_tac bool_ss [] >> disch_then assume_tac >>
  mp_tac (Q.INST [
    `m` |-> `do y_neg <- emit_op SLT [y; Lit 0w];
               res_cmp_x <- emit_op opc [res; x];
               ok <- emit_op EQ [y_neg; res_cmp_x];
               emit_void ASSERT [ok] od`]
    (INST_TYPE [Type.alpha |-> ``:unit``, Type.beta |-> ``:operand``] eq_step_then_return)) >>
  simp[comp_ignore_bind_def, comp_bind_assoc] >> impl_tac
  >- (mp_tac eq_step_signed_cmp_assert >> simp[]) >> simp[]
QED

Triviality eq_step_unsigned_cmp_return:
  (opc = LT \/ opc = GT) ==>
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (do cmp_word <- emit_op opc [res; x];
        ok <- emit_op ISZERO [cmp_word];
        emit_void ASSERT [ok];
        comp_return res
     od)
    (\r WK st. T)
Proof
  simp_tac bool_ss [] >> disch_then assume_tac >>
  mp_tac (Q.INST [`H` |-> `\WK. T`,
                  `m` |-> `do cmp_word <- emit_op opc [res;x];
                              ok <- emit_op ISZERO [cmp_word];
                              emit_void ASSERT [ok];
                              comp_return (res:operand) od`]
    (INST_TYPE [Type.alpha |-> ``:operand``] eq_step_keep_eq_free)) >>
  simp[comp_ignore_bind_def] >> impl_tac
  >- (conj_tac >- (gen_tac >> keep_no_output_tac) >>
      gen_tac >> no_variable_eq_tac >> gvs[EVERY_MEM]) >>
  simp[]
QED

Triviality checked_addsub_eq:
  (op = Add \/ op = Sub) ==>
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_binop op x y ty b e) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  simp[compile_binop_def, compile_safe_add_def, compile_safe_sub_def, LET_THM] >>
  eq_bind_tac (``:operand``,``:operand``) `\WK st. T` `\r WK st. T` `\r WK st. T`
    (simp[] >> FIRST (map (fn opc => MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
       (Q.INST [`H` |-> `\WK. T`, `opc` |-> opc] eq_step_emit_keep))) [`ADD`,`SUB`]))
    (qx_gen_tac `res` >> Cases_on `type_bits ty < 256` >> simp[]
     >- MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_checked_clamp) >>
     Cases_on `is_signed_type ty` >> simp[] >>
     FIRST (map (fn (opc, theorem) => MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
       (Q.INST [`opc` |-> opc] theorem)))
       [(`SLT`,eq_step_signed_cmp_return),(`SGT`,eq_step_signed_cmp_return),
        (`LT`,eq_step_unsigned_cmp_return),(`GT`,eq_step_unsigned_cmp_return)]))
QED

Triviality eq_step_mul_check:
  ^(eq_step ``:unit``) Q P (\WK st. T)
    (compile_mul_overflow_check x y res sg bits) (\r WK st. T)
Proof
  Cases_on `sg` >> Cases_on `bits = 256` >>
  simp[compile_mul_overflow_check_def, LET_THM] >>
  eq_bind_tac (``:operand``,``:unit``) `\WK st. T` `^tracked_operand` `\r WK st. T`
    (simp[] >> FIRST (map (fn opc => MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss())
       [is_pointer_preserving_op_def] (Q.INST [`A` |-> `\WK st. T`, `opc` |-> opc]
         eq_step_emit_tracked))) [`SDIV`,`Div`]))
    (qx_gen_tac `quotient` >>
     eq_bind_tac (``:operand``,``:unit``)
       `\WK st. P ==> word_kind_operand WK quotient` `\r WK st. T` `\r WK st. T`
       (mp_tac (Q.INST [`x` |-> `quotient:operand`, `y` |-> `x:operand`]
           eq_step_compare_words) >> simp[] >> rpt strip_tac >>
        first_x_assum (drule_all_then strip_assume_tac) >>
        rename1 `word_kind_extension Q cs WK cs' Wout` >>
        qexists_tac `Wout` >> simp[] >> first_assum ACCEPT_TAC)
       (qx_gen_tac `div_ok` >>
        simp[] >> qmatch_goalsub_abbrev_tac `comp_bind mul_first mul_next _ = _` >>
        mp_tac (Q.INST [`H` |-> `\WK. T`,
                        `m` |-> `comp_bind (mul_first:operand compiler) mul_next`]
          (INST_TYPE [Type.alpha |-> ``:unit``] eq_step_keep_eq_free)) >>
        qunabbrev_tac `mul_first` >> qunabbrev_tac `mul_next` >>
        simp[comp_ignore_bind_def] >> impl_tac
        >- (conj_tac >- (gen_tac >> keep_no_output_tac) >>
            gen_tac >> no_variable_eq_tac >> simp[EVERY_MEM]) >>
        simp[]))
QED

Triviality compile_safe_mul_eq:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_safe_mul x y ty) (\r WK st. T)
Proof
  simp[compile_safe_mul_def, comp_ignore_bind_def, LET_THM] >>
  eq_bind_tac (``:operand``,``:operand``) `\WK st. T` `\r WK st. T` `\r WK st. T`
    (simp[] >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
      (Q.INST [`H` |-> `\WK. T`, `opc` |-> `MUL`] eq_step_emit_keep)))
    (qx_gen_tac `res` >>
     eq_bind_tac (``:unit``,``:operand``) `\WK st. T` `\r WK st. T` `\r WK st. T`
       (Cases_on `128 < type_bits ty` >> simp[] >>
        FIRST [MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_mul_check),
               simp[comp_return_def] >> rpt strip_tac >> qexists_tac `WK` >>
               simp[] >> metis_tac[]])
       (gen_tac >>
        eq_bind_tac (``:operand``,``:operand``) `\WK st. T` `\r WK st. T` `\r WK st. T`
          (Cases_on `is_decimal_type ty` >> Cases_on `is_signed_type ty` >> simp[] >>
           FIRST (map (fn opc => MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
             (Q.INST [`H` |-> `\WK. T`, `opc` |-> opc] eq_step_emit_keep))) [`SDIV`,`Div`] @
             [simp[comp_return_def] >> rpt strip_tac >> qexists_tac `WK` >>
              simp[] >> metis_tac[]]))
          (gen_tac >> IF_CASES_TAC >> simp[] >>
           FIRST [MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_checked_clamp),
                  simp[comp_return_def] >> rpt strip_tac >> qexists_tac `WK` >>
                  simp[] >> metis_tac[]])))
QED

Triviality compile_safe_pow_no_variable_eq:
  EVERY (^no_variable_eq old) (state_insts cs) ==>
  EVERY (^no_variable_eq old) (state_insts (SND (compile_safe_pow x y ty bl el cs)))
Proof
  Cases_on `bl` >> Cases_on `el` >> simp[compile_safe_pow_def, LET_THM] >>
  no_variable_eq_tac >>
  irule (SIMP_RULE (srw_ss()) [] clamp_no_variable_eq) >> no_variable_eq_tac
QED

Triviality compile_binop_no_variable_eq:
  ~MEM op [Add; Sub; Mul; Eq; NotEq] ==>
  EVERY (^no_variable_eq (state_insts cs))
    (state_insts (SND (compile_binop op x y ty bl el cs)))
Proof
  Cases_on `op` >>
  simp[compile_binop_def, compile_compare_def, builtinSimpleTheory.compile_select_def,
       compile_safe_div_def, compile_safe_decimal_div_def, compile_safe_mod_def,
       wrap_truncate_def, clamp_and_return_def, LET_THM] >>
  no_variable_eq_tac >>
  rpt (FIRST [irule (SIMP_RULE (srw_ss()) [] clamp_no_variable_eq),
              irule (SIMP_RULE (srw_ss()) [] compile_safe_pow_no_variable_eq)] >> no_variable_eq_tac) >>
  Cases_on `is_signed_type ty` >> gvs[EVERY_MEM]
QED

Triviality word_kind_extension_union:
  word_kind_extension Q cs WK cs' A /\ word_kind_extension Q cs WK cs' B ==>
  word_kind_extension Q cs WK cs' (A UNION B)
Proof
  simp[word_kind_extension_def, word_kind_closed_def, SUBSET_DEF] >>
  rpt strip_tac >> metis_tac[]
QED

Triviality eq_step_merge_result:
  ^(eq_step ``:operand``) Q P A m (\r WK st. T) /\ word_kind_step Q A m ^tracked_operand ==>
  ^(eq_step ``:operand``) Q P A m ^tracked_operand
Proof
  simp[word_kind_step_def] >> rpt strip_tac >>
  qpat_x_assum `!cs v cs' WK. _ ==> ?WK'. _ /\ _ /\ (P ==> word_kind_operand _ _)`
    (drule_all_then (qx_choose_then `Wout` strip_assume_tac)) >>
  first_x_assum (drule_all_then (qx_choose_then `Wextra` strip_assume_tac)) >>
  qexists_tac `Wout UNION Wextra` >>
  simp[word_kind_extension_union] >> rpt strip_tac >>
  fs[word_kind_operand_def] >> metis_tac[]
QED

Triviality eq_step_compare_binop:
  (op = Eq \/ op = NotEq) ==>
  ^(eq_step ``:operand``) Q P (\WK st. P ==> word_kind_operand WK x)
    (compile_binop op x y ty bl el) ^tracked_operand
Proof
  simp_tac bool_ss [] >> strip_tac >> simp[compile_binop_def, compile_compare_def]
  >- MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_compare_words) >>
  eq_bind_tac (``:operand``,``:operand``) `\WK st. P ==> word_kind_operand WK x`
    `^tracked_operand` `^tracked_operand`
    (MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_compare_words))
    (qx_gen_tac `eq_result` >> mp_tac (Q.INST [`A` |-> `\WK st. P ==> word_kind_operand WK eq_result`,
                          `x` |-> `eq_result:operand`] eq_step_iszero) >> simp[])
QED

Theorem eq_step_scalar_binop:
  ^(eq_step ``:operand``) Q P
    (\WK st. P ==> word_kind_operand WK x /\ word_kind_operand WK y)
    (compile_binop op x y ty bl el) ^tracked_operand
Proof
  simp_tac bool_ss [] >>
  Cases_on `op = Eq \/ op = NotEq`
  >- (mp_tac eq_step_compare_binop >> simp[] >> rpt strip_tac >>
      first_x_assum (drule_all_then strip_assume_tac) >>
      rename1 `word_kind_extension Q cs WK cs' Wout` >>
      qexists_tac `Wout` >> simp[] >> first_assum ACCEPT_TAC) >>
  `word_kind_step Q (\WK st. P ==> word_kind_operand WK x /\ word_kind_operand WK y)
     (compile_binop op x y ty bl el) ^tracked_operand` by
    (mp_tac (Q.INST [`b` |-> `bl:int option`, `e` |-> `el:int option`]
       word_kind_step_binop) >> simp[word_kind_step_def] >> rpt strip_tac >>
     first_x_assum (drule_all_then strip_assume_tac) >>
     rename1 `word_kind_extension Q cs WK cs' Wout` >>
     qexists_tac `Wout` >> simp[] >> metis_tac[]) >>
  Cases_on `op = Add \/ op = Sub \/ op = Mul`
  >- (mp_tac (Q.INST [`m` |-> `compile_binop op x y ty bl el`,
                      `A` |-> `\WK st. P ==> word_kind_operand WK x /\ word_kind_operand WK y`]
       eq_step_merge_result) >> simp[] >> impl_tac
      >- (gvs[] >>
          map_every mp_tac (compile_safe_mul_eq :: map (fn opc =>
            Q.INST [`op` |-> opc, `b` |-> `bl:int option`, `e` |-> `el:int option`]
              checked_addsub_eq) [`Add`,`Sub`]) >> simp[compile_binop_def] >>
          rpt strip_tac >> first_x_assum (drule_all_then strip_assume_tac) >>
          rename1 `word_kind_extension Q cs WK cs' Wout` >>
          qexists_tac `Wout` >> simp[] >> first_assum ACCEPT_TAC) >>
      simp[]) >>
  mp_tac (Q.INST [`A` |-> `\WK st. P ==> word_kind_operand WK x /\ word_kind_operand WK y`,
                  `m` |-> `compile_binop op x y ty bl el`, `R` |-> `^tracked_operand`]
    (INST_TYPE [Type.alpha |-> ``:operand``] eq_step_preserve_no_variable_eq)) >>
  fs[] >> impl_tac
  >- (gen_tac >> irule (SIMP_RULE (srw_ss()) [] compile_binop_no_variable_eq) >> simp[]) >>
  simp[]
QED

Theorem compile_binop_word_kind_eq_checked:
  !op x y ty bl el cs r cs' Q WK.
    compile_binop op x y ty bl el cs = (r,cs') /\
    (!u. x = Var u ==> u IN WK) /\ (!u. y = Var u ==> u IN WK) /\
    ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          (!u. r = Var u ==> u IN WK') /\ ^eq_word_kind cs cs' WK'
Proof
  rpt strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  mp_tac (Q.INST [`P` |-> `T`] eq_step_scalar_binop) >>
  simp[word_kind_operand_def] >>
  disch_then (qspecl_then [`cs`,`r`,`cs'`,`WK`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `Wout` strip_assume_tac) >>
  qexists_tac `Wout` >> simp[] >> first_assum ACCEPT_TAC
QED

Triviality scalar_comparable_word:
  is_comparable_type t /\ ~is_bytestring_type t /\ well_formed_type tenv t ==>
  is_word_type t
Proof
  Cases_on `t` >> simp[is_word_type_def] >>
  rename1 `BaseT bt` >> Cases_on `bt` >>
  simp[is_word_type_def, is_bytestring_type_def] >>
  rename1 `BytesT bd` >> Cases_on `bd` >>
  simp[is_bytestring_type_def, is_word_type_def, well_formed_type_def, evaluate_type_def]
QED

Triviality scalar_numeric_bool_flag_word:
  is_numeric_type t \/ is_int_type t \/ is_bool_type t \/ is_flag_type t ==>
  is_word_type t
Proof
  Cases_on `t` >> simp[is_word_type_def, is_numeric_type_def,
                       is_int_type_def, is_bool_type_def, is_flag_type_def] >>
  rename1 `BaseT bt` >> Cases_on `bt` >>
  simp[is_word_type_def, is_numeric_type_def, is_int_type_def, is_bool_type_def]
QED

Triviality scalar_bop_word_types:
  well_typed_binop ann bop t1 t2 /\ ~((bop = In \/ bop = NotIn) /\ is_ArrayT t2) /\
  ~(is_bytestring_type t1 /\ (bop = Eq \/ bop = NotEq)) /\
  well_formed_type tenv t1 /\ well_formed_type tenv t2 ==>
  is_word_type ann /\ is_word_type t1 /\ is_word_type t2
Proof
  Cases_on `bop` >> simp[well_typed_binop_def] >>
  rpt strip_tac >>
  gvs[is_numeric_type_def, is_int_type_def, is_bool_type_def,
      is_flag_type_def, is_word_type_def, is_ArrayT_def,
      well_formed_type_def, evaluate_type_def] >>
  metis_tac[scalar_comparable_word, scalar_numeric_bool_flag_word, well_formed_type_def,
            aggregateEvaluatedLayoutTheory.arg_type_fits_word_type]
QED

Triviality eq_step_bop_scalar_tail:
  (P ==> is_word_type ann) /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (lower_value cfn ce (expr_type e1) e1) ^tracked_operand /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (lower_value cfn ce (expr_type e1) e2) ^tracked_operand ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (\st. let (x,mid) = lower_value cfn ce (expr_type e1) e1 st in
          let (y,post) = lower_value cfn ce (expr_type e1) e2 mid in
          as_stack_val ann (compile_binop bop x y (expr_type e1)
            (if bop = Exp then expr_int_literal e1 else NONE)
            (if bop = Exp then expr_int_literal e2 else NONE) post))
    ^stack_word
Proof
  simp_tac bool_ss [] >> strip_tac >>
  eq_let_tac (``:operand``,``:vyper_value``) `\WK st. T` `^tracked_operand` `^stack_word`
    `lower_value cfn ce (expr_type e1) e1`
    `\x mid. let (y,post) = lower_value cfn ce (expr_type e1) e2 mid in
        as_stack_val ann (compile_binop bop x y (expr_type e1)
          (if bop = Exp then expr_int_literal e1 else NONE)
          (if bop = Exp then expr_int_literal e2 else NONE) post)`
    (simp[] >> first_assum ACCEPT_TAC)
    (qx_gen_tac `x` >>
     eq_let_tac (``:operand``,``:vyper_value``)
       `\WK st. P ==> word_kind_operand WK x`
       `\y WK st. P ==> word_kind_operand WK x /\ word_kind_operand WK y` `^stack_word`
       `lower_value cfn ce (expr_type e1) (e2:expr)`
       `\y st. as_stack_val ann (compile_binop bop x y (expr_type e1)
         (if bop = Exp then expr_int_literal e1 else NONE)
         (if bop = Exp then expr_int_literal e2 else NONE) st)`
       (mp_tac (Q.INST [`A` |-> `\WK st. T`, `R` |-> `^tracked_operand`,
                       `H` |-> `\WK. P ==> word_kind_operand WK x`,
                       `m` |-> `lower_value cfn ce (expr_type e1) (e2:expr)`]
          (INST_TYPE [Type.alpha |-> ``:operand``] eq_step_carry)) >>
        simp[] >> impl_tac
        >- (rpt strip_tac >> metis_tac[word_kind_operand_mono]) >>
        rpt strip_tac >> first_x_assum (drule_all_then strip_assume_tac) >>
        rename1 `word_kind_extension Q cs WK cs' Wout` >>
        qexists_tac `Wout` >> simp[] >> metis_tac[])
       (qx_gen_tac `y` >>
        eq_stack_tac `\WK st. P ==> word_kind_operand WK x /\ word_kind_operand WK y`
          `compile_binop bop x y (expr_type e1)
             (if bop = Exp then expr_int_literal e1 else NONE)
             (if bop = Exp then expr_int_literal e2 else NONE)`
          eq_step_scalar_binop))
QED

Theorem compile_builtin_dispatch_bop_word_kind_eq_scalar:
  ^child_ih cenv (list_size expr_size args + cenv_defaults_size cenv) Q /\
  ~^membership_bop /\ ~^hash_bop ==>
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty (Bop bop) args cs``
                   ``Builtin ann (Bop bop) args``)
Proof
  simp_tac bool_ss [] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  qabbrev_tac `P = ?env. ^expr_typed env cenv (Builtin ann (Bop bop) args)` >>
  qabbrev_tac `e1 = HD args` >> qabbrev_tac `e2 = HD (TL args)` >>
  qabbrev_tac `sz = list_size expr_size args + cenv_defaults_size cenv` >>
  `P ==> ?env. ^expr_typed env cenv e1 /\ ^expr_typed env cenv e2 /\
                    is_word_type ann /\ is_word_type (expr_type e1) /\
                    is_word_type (expr_type e2)` by
    (simp[Abbr `P`] >> rpt strip_tac >>
     `well_typed_expr env e1 /\ well_typed_expr env e2 /\
      well_typed_binop ann bop (expr_type e1) (expr_type e2)` by
       (qpat_x_assum `well_typed_expr _ (Builtin _ _ _)` mp_tac >>
        simp[well_typed_expr_def, well_typed_builtin_app_def, Abbr `e1`, Abbr `e2`] >>
        strip_tac >> gvs[LENGTH_EQ_NUM_compute, well_typed_expr_def]) >>
     `well_formed_type env.type_defs (expr_type e1) /\
      well_formed_type env.type_defs (expr_type e2)` by
        metis_tac[well_typed_expr_type_well_formed] >>
     qexists_tac `env` >> simp[] >>
     mp_tac (Q.INST [`tenv` |-> `env.type_defs`, `t1` |-> `expr_type e1`,
                     `t2` |-> `expr_type e2`] scalar_bop_word_types) >>
     gvs[Abbr `e1`, Abbr `e2`] >> strip_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  `!e. (e = e1 \/ e = e2) ==>
    ^(eq_step ``:operand``) Q P (\WK st. T)
      (lower_value (expr_child_callback sz compile_expr) cenv (expr_type e1) e)
      ^tracked_operand` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`ce` |-> `cenv:compile_env`, `need` |-> `P`,
                     `ty` |-> `expr_type e1`] eq_step_lower_child) >>
     gs[arithmeticTheory.ADD_COMM] >>
     (impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
       conj_tac
       >- (strip_tac >> qpat_x_assum `P ==> ?env. _` (drule_then strip_assume_tac) >>
           qexists_tac `env` >> simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
       strip_tac >> qpat_x_assum `P ==> ?env. _` (drule_then strip_assume_tac) >>
       first_assum ACCEPT_TAC)) >> simp[]) >>
  strip_tac >>
  mp_tac (Q.INST [`e` |-> `Builtin ann (Bop bop) args`,
                  `m` |-> `compile_builtin_dispatch cenv ann ty (Bop bop) args`]
    eq_step_dispatch_claim) >>
  simp[GSYM (ASSUME ``P = ?env. ^expr_typed env cenv (Builtin ann (Bop bop) args)``)] >>
  impl_tac
  >- (conj_tac
      >- (ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >>
          CONV_TAC (DEPTH_CONV ETA_CONV) >>
          PURE_REWRITE_TAC [compile_builtin_dispatch_body_def, LET_THM] >>
          simp[GSYM (ASSUME ``sz = list_size expr_size args + cenv_defaults_size cenv``),
               GSYM (ASSUME ``e1 = HD args``), GSYM (ASSUME ``e2 = HD (TL args)``)] >>
          Cases_on `(bop = In \/ bop = NotIn) /\ is_ArrayT (expr_type e2)` >> fs[] >>
          Cases_on `is_bytestring_type (expr_type e1) /\ (bop = Eq \/ bop = NotEq)` >> fs[] >>
          mp_tac (Q.INST [`cfn` |-> `expr_child_callback sz compile_expr`, `ce` |-> `cenv:compile_env`]
             eq_step_bop_scalar_tail) >>
          simp[Abbr `sz`, arithmeticTheory.ADD_COMM, expr_child_callback_def] >>
          (impl_tac >- (strip_tac >> qpat_x_assum `P ==> ?env. _` (drule_then strip_assume_tac) >>
                        first_assum ACCEPT_TAC)) >>
          simp[]) >>
      first_assum ACCEPT_TAC) >>
  simp[]
QED

Triviality eq_step_compare_right_word:
  ^(eq_step ``:operand``) Q P (\WK st. P ==> word_kind_operand WK y)
    (emit_op EQ [x;y]) ^tracked_operand
Proof
  irule eq_step_emit_op >> simp[word_kind_operand_def] >>
  irule (SIMP_RULE (srw_ss()) [word_kind_operand_def] word_kind_step_emit_cond_word) >>
  simp[is_pointer_preserving_op_def]
QED

Triviality eq_step_signed_abi_clamp:
  ^(eq_step ``:unit``) Q P (\WK st. T)
    (do canonical <- emit_op SIGNEXTEND [Lit n;val_op];
        ok <- emit_op EQ [val_op;canonical];
        emit_void ASSERT [ok]
     od) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> eq_bind_tac (``:operand``,``:unit``) `\WK st. T` `^tracked_operand` `\r WK st. T`
    (mp_tac (Q.INST [`A` |-> `\WK st. T`, `opc` |-> `SIGNEXTEND`,
                     `ops` |-> `[Lit n;val_op]`] eq_step_emit_tracked) >>
     simp[is_pointer_preserving_op_def])
    (qx_gen_tac `canonical` >>
     eq_bind_tac (``:operand``,``:unit``)
       `\WK st. P ==> word_kind_operand WK canonical` `^tracked_operand` `\r WK st. T`
       (MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_compare_right_word))
       (qx_gen_tac `ok_word` >> mp_tac (Q.INST
          [`H` |-> `\WK. P ==> word_kind_operand WK ok_word`, `R` |-> `\r WK st. T`,
           `ops` |-> `[ok_word:operand]`] eq_step_assert_keep) >> simp[]))
QED

Triviality eq_step_abi_clamp:
  ^(eq_step ``:unit``) Q P (\WK st. T)
    (compile_abi_clamp_basetype val_op ci) (\r WK st. T)
Proof
  Cases_on `ci` >>
  simp[compile_abi_clamp_basetype_def, compile_abi_int_clamp_def,
       compile_abi_bytes_clamp_def, LET_THM] >>
  REPEAT (IF_CASES_TAC >> simp[]) >>
  FIRST [MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_signed_abi_clamp),
    eq_rule (Q.INST [`H` |-> `\WK:string set. T`] (INST_TYPE [Type.alpha |-> ``:unit``] eq_step_keep_eq_free)) >>
    conj_tac
    >- (gen_tac >> PURE_REWRITE_TAC [comp_ignore_bind_def] >> keep_no_output_tac >>
        simp[word_kind_keep_return_plain])
    >> gen_tac >> no_variable_eq_tac >> simp[EVERY_MEM, mk_inst_def, comp_return_def]]
QED

Theorem compile_abi_clamp_basetype_word_kind_eq_checked:
  !val_op ci cs r cs' Q WK.
    compile_abi_clamp_basetype val_op ci cs = (r,cs') /\ ^frame_pre ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\ ^eq_word_kind cs cs' WK'
Proof
  rpt strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  Cases_on `r` >> gvs[] >> mp_tac (Q.INST [`P` |-> `T`] eq_step_abi_clamp) >> simp[] >>
  disch_then (qspecl_then [`cs`,`cs'`,`WK`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `Wout` strip_assume_tac) >>
  qexists_tac `Wout` >> simp[] >> first_assum ACCEPT_TAC
QED

fun eq_keep_plain result_type = eq_rule
  (Q.INST [`H` |-> `\WK:string set. T`]
    (INST_TYPE [Type.alpha |-> result_type] eq_step_keep_eq_free))

Triviality eq_abi_basic:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_abi_dec_addr bop pos) (\r WK st. T) /\
  ^(eq_step ``:unit``) Q P (\WK st. T)
    (compile_abi_decode_range_check lo hi bound) (\r WK st. T) /\
  ^(eq_step ``:unit``) Q P (\WK st. T)
    (compile_abi_decode_end_check hi bound) (\r WK st. T) /\
  ^(eq_step ``:unit``) Q P (\WK st. T)
    (compile_abi_decode_ptr_bound p par hi) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> rpt conj_tac >>
  FIRST [eq_keep_plain ``:operand``,eq_keep_plain ``:unit``] >>
  simp[word_kind_keep_abi_decode_basic] >>
  simp[compile_abi_dec_addr_def, compile_abi_decode_range_check_def,
       compile_abi_decode_end_check_def, compile_abi_decode_ptr_bound_def] >>
  gen_tac >> no_variable_eq_tac >> simp[EVERY_MEM, comp_return_def, mk_inst_def]
QED

Triviality abi_addr_eq_free:
  EVERY (^no_variable_eq old) (state_insts st) ==>
  EVERY (^no_variable_eq old) (state_insts (SND (compile_abi_dec_addr bop pos st)))
Proof
  simp[compile_abi_dec_addr_def] >> no_variable_eq_tac
QED

Triviality eq_abi_elem_ptr:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_getelemptr_abi src dyn off opc bop hi) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_abi_decode_dyn_elem_ptr opc bop elem src hi sz) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> conj_tac >> eq_keep_plain ``:operand`` >>
  simp[word_kind_keep_abi_elem_ptr] >>
  simp[compile_getelemptr_abi_def, compile_abi_decode_dyn_elem_ptr_def,
       compile_abi_decode_ptr_bound_def, compile_abi_decode_range_check_def] >>
  gen_tac >> no_variable_eq_tac >>
  REPEAT (FIRST [irule (SIMP_RULE (srw_ss()) [] abi_addr_eq_free),
                 CHANGED_TAC (simp[EVERY_MEM, mk_inst_def]), no_variable_eq_tac >> NO_TAC])
QED

Theorem eq_abi_buffer_atoms:
  ^(eq_step ``:buffer``) Q P (\WK st. T) (compile_alloc_buffer n) (\r WK st. T) /\
  ^(eq_step ``:string``) Q P (\WK st. T) (fresh_label suffix) (\r WK st. T) /\
  ^(eq_step ``:string``) Q P (\WK st. T) (new_block lbl) (\r WK st. T) /\
  (opc <> EQ ==>
   ^(eq_step ``:unit``) Q P (\WK st. T) (emit_inst opc ops []) (\r WK st. T))
Proof
  simp_tac bool_ss [] >> rpt conj_tac >>
  TRY (DISCH_TAC) >>
  FIRST [eq_keep_plain ``:buffer``, eq_keep_plain ``:string``, eq_keep_plain ``:unit``] >>
  simp[word_kind_keep_alloc_buffer, word_kind_keep_fresh_label, word_kind_keep_new_block,
       word_kind_keep_emit_inst_empty, every_state_insts_fresh_label, every_state_insts_new_block] >>
  simp[compile_alloc_buffer_def] >> gen_tac >> TRY (FIRST [irule every_state_insts_fresh_label, irule every_state_insts_new_block]) >> no_variable_eq_tac >> simp[EVERY_MEM, mk_inst_def]
QED

val result_types = [``:unit``, ``:operand``, ``:string``, ``:buffer``]

fun plain_eq_rule th =
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [] th) >>
  CONV_TAC (DEPTH_CONV ETA_CONV)

fun eq_plain_bind inputs output =
  FIRST (map (fn input => plain_eq_rule
    (Q.INST [`A` |-> `\WK st. T`, `R` |-> `\r WK st. T`]
      (INST_TYPE [Type.alpha |-> input, Type.beta |-> output] eq_step_bind_plain)))
    inputs)

val eq_bind_plain_tac = FIRST (map (eq_plain_bind result_types) result_types) >> conj_tac
val eq_plain_atoms = FIRST [
  FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [])
    (eq_step_abi_clamp :: CONJUNCTS eq_abi_basic @ CONJUNCTS eq_abi_elem_ptr @
     List.take (CONJUNCTS eq_abi_buffer_atoms, 3))),
  plain_eq_rule (Q.INST [`H` |-> `\WK:string set. T`] eq_step_emit_keep) >> simp[],
  plain_eq_rule eq_step_emit_void >> simp[],
  FIRST (map (fn ty => MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
    (Q.INST [`A` |-> `\WK st. T`, `R` |-> `\r WK st. T`]
      (INST_TYPE [Type.alpha |-> ty] eq_step_return)))) result_types),
  plain_eq_rule (List.last (CONJUNCTS eq_abi_buffer_atoms)) >> simp[]]

Triviality eq_abi_copy:
  ^(eq_step ``:unit``) Q P (\WK st. T)
    (case opc of CALLDATALOAD => emit_void CALLDATACOPY a
               | DLOAD => emit_void DLOADBYTES b
               | _ => emit_void MCOPY c) (\r WK st. T)
Proof
  Cases_on `opc` >> simp[] >> eq_rule eq_step_emit_void >> simp[]
QED

fun eq_sequence_tac bind_tac atoms =
  REPEAT (FIRST [
    bind_tac,
    atoms,
    (first_x_assum irule >> simp[arithmeticTheory.ADD_COMM] >> NO_TAC),
    IF_CASES_TAC >> simp[],
    (fn (asl,w) => if is_forall w andalso type_of (fst (dest_forall w)) <> ``:compile_state``
      then (if fst (dest_type (type_of (fst (dest_forall w)))) = "prod"
            then qx_gen_tac `arg_pair` >> PairCases_on `arg_pair` >> simp[]
            else gen_tac >> simp_tac (srw_ss()) [] >> CONV_TAC (DEPTH_CONV ETA_CONV)) (asl,w)
      else NO_TAC (asl,w))])

val eq_abi_tac = eq_sequence_tac eq_bind_plain_tac
  (FIRST [eq_plain_atoms, MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_abi_copy)])

Theorem word_kind_abi_decode_eq:
  (!dst src opc bop hi info.
    ^(eq_step ``:unit``) Q P (\WK st. T)
      (compile_abi_decode_to_buf dst src opc bop hi info) (\r WK st. T)) /\
  (!dst src opc bop hi elems aoff voff.
    ^(eq_step ``:unit``) Q P (\WK st. T)
      (compile_abi_decode_complex_elems dst src opc bop hi elems aoff voff) (\r WK st. T)) /\
  (!dst src opc bop hi info asz msz ip cnt.
    ^(eq_step ``:unit``) Q P (\WK st. T)
      (compile_abi_decode_dyn_loop dst src opc bop hi info asz msz ip cnt) (\r WK st. T))
Proof
  ho_match_mp_tac compile_abi_decode_to_buf_ind >> rpt conj_tac >> rpt strip_tac >>
  simp[Once compile_abi_decode_to_buf_def, compile_abi_decode_static_def,
       LET_THM, comp_ignore_bind_def] >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [arithmeticTheory.ADD_COMM]) >>
  eq_abi_tac >> gvs[arithmeticTheory.ADD_COMM] >>
  first_assum MATCH_ACCEPT_TAC
QED

Theorem word_kind_extcall_decode_atoms_eq:
  ^(eq_step ``:unit``) Q P (\WK st. T) (compile_extcodesize_check addr) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_return_value_decode mn mx) (\r WK st. T)
Proof
  simp[compile_extcodesize_check_def, compile_return_value_decode_def,
       builtinSimpleTheory.compile_select_def, comp_ignore_bind_def] >>
  conj_tac >> eq_abi_tac
QED

Triviality eq_step_located:
  ^(eq_step ``:operand``) Q P (\WK st. T) m (\r WK st. T) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (\st. as_ptr_val ann LocMemory (m st))
    (\vv WK st. ?ptr. vv = LocatedValue ann ptr)
Proof
  BETA_TAC >> rpt strip_tac >> Cases_on `m cs` >> gvs[as_ptr_val_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[]
QED

Theorem eq_step_unwrap_plain:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (unwrap_value ce vv) (\r WK st. T)
Proof
  irule eq_step_no_new_eq >> conj_tac >- metis_tac[unwrap_no_variable_eq] >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [combinTheory.K_DEF] word_kind_step_keep_under) >>
  simp[SIMP_RULE (srw_ss()) [combinTheory.K_DEF] word_kind_keep_unwrap]
QED

Triviality eq_step_lower_abi_decode:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (lower_abi_decode data info amin amax sz) (\r WK st. T)
Proof
  simp[builtinAbiTheory.lower_abi_decode_def, comp_ignore_bind_def] >>
  eq_abi_tac >>
  MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (cj 1 word_kind_abi_decode_eq))
QED

Triviality eq_step_guarded_clause:
  ^(eq_step ``:vyper_value``) Q (?env. ^expr_typed env cenv e)
    (\WK st. T) m
    (\vv WK st. (?env. ^expr_typed env cenv e) /\ is_word_type ann ==>
       is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK)) ==>
  ^(dispatch_claim ``(m (cs:compile_state) : vyper_value # compile_state)`` ``e:expr``)
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[] >> gen_tac >> strip_tac >>
  SUBGOAL_THEN ``?env. ^expr_typed env cenv e`` assume_tac
  >- (qexists_tac `env` >> simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  fs[] >> first_assum ACCEPT_TAC
QED

Theorem compile_type_builtin_dispatch_abidecode_word_kind_eq:
  ^child_ih cenv (list_size expr_size args + cenv_defaults_size cenv) Q ==>
  ^(dispatch_claim
      ``compile_type_builtin_dispatch cenv ann ty (AbiDecode flag) ret_ty args cs``
      ``TypeBuiltin ann (AbiDecode flag) ret_ty args``)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  qabbrev_tac `P = ?env. ^expr_typed env cenv (TypeBuiltin ann (AbiDecode flag) ret_ty args)` >>
  qabbrev_tac `sz = list_size expr_size args + cenv_defaults_size cenv` >>
  qabbrev_tac `e1 = HD args` >>
  `^(eq_step ``:vyper_value``) Q P (\WK st. T)
      (expr_child_callback sz compile_expr cenv (expr_type e1) e1)
      (\r WK st. T)` by
    (mp_tac (Q.INST [`ce` |-> `cenv:compile_env`, `e` |-> `e1:expr`, `ty` |-> `expr_type e1`] eq_step_child) >>
     simp[arithmeticTheory.ADD_COMM] >> impl_tac
     >- (conj_tac >- (first_x_assum (qspecl_then [`e1`,`expr_type e1`] mp_tac) >> simp[arithmeticTheory.ADD_COMM]) >>
         simp[Abbr `P`, Abbr `e1`] >> disch_then (qx_choose_then `wtenv` strip_assume_tac) >>
         qexists_tac `wtenv` >> simp[] >> rpt conj_tac >>
         FIRST [first_assum ACCEPT_TAC,
           qpat_x_assum `well_typed_expr _ (TypeBuiltin _ _ _ _)` mp_tac >>
           Cases_on `args` >> simp[well_typed_expr_def, well_typed_type_builtin_args_def]]) >>
     rpt strip_tac >> first_x_assum (drule_all_then strip_assume_tac) >>
     rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >> simp[] >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`e` |-> `TypeBuiltin ann (AbiDecode flag) ret_ty args`,
                  `m` |-> `compile_type_builtin_dispatch cenv ann ty (AbiDecode flag) ret_ty args`]
          eq_step_guarded_clause) >>
  simp[GSYM (ASSUME ``P = ?env. ^expr_typed env cenv (TypeBuiltin ann (AbiDecode flag) ret_ty args)``)] >>
  impl_tac >- (
    ONCE_REWRITE_TAC [cj 3 compile_expr_raw_def] >>
    PURE_REWRITE_TAC [compile_type_builtin_dispatch_body_def, LET_THM] >>
    simp[GSYM (ASSUME ``e1 = HD args``), GSYM (ASSUME ``sz = list_size expr_size args + cenv_defaults_size cenv``)] >>
    qmatch_goalsub_abbrev_tac `lower_abi_decode _ di amin amax out_sz _` >>
    eq_let_tac (``:vyper_value``,``:vyper_value``) `\WK st. T` `\r WK st. T`
      `\vv WK st. P /\ is_word_type ann ==> is_word_type (vv_type vv) /\
                                      (!t u. vv = StackValue t (Var u) ==> u IN WK)`
      `expr_child_callback sz compile_expr cenv (expr_type e1) e1`
      `\v s. let (op,s') = unwrap_value cenv v s in
              as_ptr_val ann LocMemory (lower_abi_decode op di amin amax out_sz s')`
      (simp_tac bool_ss [] >> first_assum (MATCH_ACCEPT_TAC o SIMP_RULE bool_ss []))
      (qx_gen_tac `data_vv` >>
       eq_let_tac (``:operand``,``:vyper_value``) `\WK st. T` `\r WK st. T`
         `\vv WK st. P /\ is_word_type ann ==> is_word_type (vv_type vv) /\
                                         (!t u. vv = StackValue t (Var u) ==> u IN WK)`
         `unwrap_value cenv data_vv`
         `\op s. as_ptr_val ann LocMemory (lower_abi_decode op di amin amax out_sz s)`
         (simp_tac bool_ss [] >> MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] eq_step_unwrap_plain))
         (qx_gen_tac `data_op` >>
          mp_tac (Q.INST [`m` |-> `lower_abi_decode data_op di amin amax out_sz`] eq_step_located) >>
          simp_tac bool_ss [] >> impl_tac
          >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] eq_step_lower_abi_decode) >>
          rpt strip_tac >> first_x_assum (drule_all_then strip_assume_tac) >>
          rename1 `word_kind_extension Q cs WK cs' Wout` >>
          qexists_tac `Wout` >> gvs[vv_type_def]  >> first_assum ACCEPT_TAC)) >>
    simp[Abbr `sz`, arithmeticTheory.ADD_COMM]) >>
  simp[]
QED

Theorem suffix_without_eq:
  ci_mono st st' /\ EVERY (\i. i.inst_opcode <> EQ)
    (state_inst_suffix (LENGTH (state_insts st)) st') ==>
  EVERY (^no_variable_eq (state_insts st)) (state_insts st')
Proof
  simp[ci_mono_def, state_inst_suffix_def, EVERY_MEM] >> rpt strip_tac >>
  drule state_insts_cs_extends >>
  disch_then (fn th => fs[Once th, rich_listTheory.DROP_LENGTH_APPEND]) >>
  metis_tac[]
QED

Triviality eq_step_abi_encode_to_buf:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_abi_encode_to_buf dst src info) (\r WK st. T)
Proof
  eq_keep_plain ``:operand`` >> simp[word_kind_keep_abi_encode] >>
  gen_tac >> irule (SIMP_RULE (srw_ss()) [] suffix_without_eq) >>
  simp[ci_mono_compile_abi_encode] >>
  mp_tac (Q.INST [`P` |-> `\opc. opc <> EQ`,
                  `prefix_len` |-> `LENGTH (state_insts cs)`]
    (cj 2 ctorCallFreeABIEncodeTheory.outcomes_free_abi_encode)) >>
  disch_then (qspecl_then [`dst`,`src`,`info`,`cs`] mp_tac) >>
  simp[state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]
QED

Triviality eq_step_store_same:
  ^(eq_step ``:unit``) Q P (\WK st. T)
    (compile_store_memory ce src dst ty ty) (\r WK st. T)
Proof
  eq_keep_plain ``:unit`` >> simp[word_kind_keep_store_same] >>
  simp[compile_store_memory_def, same_memory_layout_def, punnable_reflexive,
       compile_store_bytestring_def, flat_bytestring_copy_len] >>
  Cases_on `type_memory_bytes ce ty` >> simp[compile_copy_memory_def] >>
  gen_tac >> no_variable_eq_tac >> simp[EVERY_MEM, mk_inst_def, comp_return_def]
QED

Triviality eq_step_abi_encode_rows:
  !rows off. ^(eq_step ``:unit``) Q P (\WK st. T)
    (compile_abi_encode_value_rows ce dst cursor off rows) (\r WK st. T)
Proof
  Induct
  >- (simp[compile_abi_encode_value_rows_def] >> eq_plain_atoms) >>
  Cases_on `h` >>
  simp[compile_abi_encode_value_rows_def, LET_THM, comp_ignore_bind_def] >>
  gen_tac >> RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >> eq_abi_tac >>
  FIRST [first_assum MATCH_ACCEPT_TAC, FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [])
    [eq_step_store_same, eq_step_unwrap_plain, eq_step_abi_encode_to_buf])]
QED

Theorem eq_step_abi_encode_values:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_abi_encode_values_to_buf ce dst rows) (\r WK st. T)
Proof
  simp[compile_abi_encode_values_to_buf_def, LET_THM, comp_ignore_bind_def] >>
  eq_abi_tac >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_abi_encode_rows)
QED


Theorem eq_step_store_memory:
  acyclic_struct_metadata ce.ce_struct_fields ==>
  ^(eq_step ``:unit``) Q P (\WK st. T) (compile_store_memory ce src dst dt sty) (\r WK st. T)
Proof
  strip_tac >> eq_keep_plain ``:unit`` >> simp[word_kind_keep_store_memory] >>
  gen_tac >> irule (SIMP_RULE (srw_ss()) [] suffix_without_eq) >>
  simp[ci_mono_compile_store_memory] >>
  mp_tac (Q.INST [`P` |-> `\opc. opc <> EQ`,
     `prefix_len` |-> `LENGTH (state_insts cs)`, `s` |-> `cs:compile_state`,
     `st` |-> `sty:type`] outcomes_free_store_memory) >>
  simp[state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]
QED

Theorem default_return_word_kind:
  acyclic_struct_metadata ce.ce_struct_fields ==>
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_default_return_path ce ret dt buf result d addr skip mn mx info) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  simp[compile_default_return_path_def, comp_ignore_bind_def] >>
  eq_sequence_tac eq_bind_plain_tac
    (FIRST [eq_plain_atoms,
      plain_eq_rule eq_step_store_memory >> first_assum ACCEPT_TAC,
      FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [])
        (cj 1 word_kind_abi_decode_eq :: CONJUNCTS word_kind_extcall_decode_atoms_eq))])
QED

Theorem word_kind_extcall_return_eq:
  acyclic_struct_metadata ce.ce_struct_fields ==>
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_external_call_kwargs ce addr vals tys asz mid rsz mn mem
       static value gas skip hd d ret dt info) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  simp[compile_external_call_kwargs_def, LET_THM, comp_ignore_bind_def] >>
  eq_abi_tac >>
  FIRST [plain_eq_rule default_return_word_kind >> first_assum ACCEPT_TAC,
    FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [])
      (eq_step_abi_encode_values :: cj 1 word_kind_abi_decode_eq ::
       CONJUNCTS word_kind_extcall_decode_atoms_eq))]
QED

fun eq_plain_return ty =
  MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
    (Q.INST [`A` |-> `\WK st. T`, `R` |-> `\r WK st. T`]
      (INST_TYPE [Type.alpha |-> ty] eq_step_return)))

val extcall_types = [``:operand``, ``:unit``, ``:buffer``, ``:vyper_value``,
    ``:vyper_value list``, ``:operand # type``,
    ``:operand option # operand option # (operand # type) option``]
val extcall_bind_tac =
  FIRST (map (eq_plain_bind extcall_types) extcall_types) >> conj_tac

fun eq_extcall_tac facts = eq_sequence_tac extcall_bind_tac
  (FIRST [eq_plain_atoms,
    FIRST (map eq_plain_return extcall_types),
    FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) []) facts),
    first_assum MATCH_ACCEPT_TAC])

Triviality eq_step_materialize_vv:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_materialize_vv ce ty vv) (\r WK st. T)
Proof
  simp[compile_materialize_vv_def, comp_ignore_bind_def] >>
  eq_extcall_tac [eq_step_store_same, eq_step_unwrap_plain]
QED

Theorem eq_step_snapshot_vv:
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (compile_snapshot_vv ce copy vv) (\r WK st. T)
Proof
  simp[compile_snapshot_vv_def] >>
  eq_extcall_tac [eq_step_materialize_vv, eq_step_unwrap_plain]
QED

Theorem eq_step_ext_call_args:
  !es tys. (!e ty. MEM e es ==>
    ^(eq_step ``:vyper_value``) Q P (\WK st. T) (cfn ce ty e) (\r WK st. T)) ==>
  ^(eq_step ``:vyper_value list``) Q P (\WK st. T)
    (compile_ext_call_args cfn ce kws tys es) (\r WK st. T)
Proof
  Induct >> Cases_on `tys` >> simp[compile_ext_call_args_def] >>
  TRY (eq_plain_return ``:vyper_value list`` >> NO_TAC) >>
  rpt (FIRST [DISCH_TAC, qx_gen_tac `item`]) >>
  eq_extcall_tac [eq_step_snapshot_vv] >>
  FIRST [first_x_assum (qspecl_then [`item`,`expr_type item`] mp_tac) >> simp[] >> NO_TAC,
    first_assum plain_eq_rule >> rpt gen_tac >> strip_tac >>
    first_x_assum (qspecl_then [`e`,`ty`] mp_tac) >> simp[]]
QED

Triviality eq_step_ext_call_kwarg:
  ^(eq_step ``:vyper_value``) Q P (\WK st. T) (cfn ce (expr_type e) e) (\r WK st. T) /\
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
      (cfn ce (if k = EKDefault then ret else BaseT (UintT 256)) e) (\r WK st. T) ==>
  ^(eq_step ``:operand # type``) Q P (\WK st. T)
    (compile_ext_call_kwarg cfn ce ret k e) (\r WK st. T)
Proof
  simp[compile_ext_call_kwarg_def, LET_THM, lower_value_def] >> strip_tac >>
  eq_extcall_tac [eq_step_materialize_vv, eq_step_unwrap_plain] >> fs[]
QED

Triviality eq_step_ext_call_kwargs:
  !ks es. (!e ty. MEM e es ==>
    ^(eq_step ``:vyper_value``) Q P (\WK st. T) (cfn ce ty e) (\r WK st. T)) ==>
  ^(eq_step ``:operand option # operand option # (operand # type) option``) Q P (\WK st. T)
    (compile_ext_call_kwargs cfn ce ret ks es) (\r WK st. T)
Proof
  Induct >> Cases_on `es` >> simp[compile_ext_call_kwargs_def] >>
  TRY (eq_plain_return ``:operand option # operand option # (operand # type) option`` >> NO_TAC) >>
  TRY (qx_gen_tac `key`) >> DISCH_TAC >> eq_extcall_tac [] >>
  FIRST [plain_eq_rule eq_step_ext_call_kwarg >> simp[] >> conj_tac >>
         first_assum (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.SPEC `h`),
         first_assum plain_eq_rule >> rpt gen_tac >> strip_tac >>
         first_x_assum (qspecl_then [`e`,`ty`] mp_tac) >> simp[]]
QED

Triviality eq_step_call_gas:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (\st. case gas of SOME g => (g,st) | NONE => emit_op GAS [] st)
    (\r WK st. T)
Proof
  Cases_on `gas` >> simp[] >>
  FIRST [plain_eq_rule (Q.INST [`H` |-> `\WK:string set. T`] eq_step_emit_keep) >> simp[],
    rpt strip_tac >> qexists_tac `WK` >> simp[] >> metis_tac[]]
QED

Triviality eq_step_let_plain:
  ^(eq_step Type.alpha) Q P (\WK st. T) m (\r WK st. T) /\
  (!v. ^(eq_step Type.beta) Q P (\WK st. T) (f v) (\r WK st. T)) ==>
  ^(eq_step Type.beta) Q P (\WK st. T)
    (\st. let (v,mid) = m st in f v mid) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> MATCH_ACCEPT_TAC (SIMP_RULE bool_ss []
    (Q.INST [`A` |-> `\WK st. T`, `post` |-> `\r WK st. T`,
             `R` |-> `\r WK st. T`] eq_step_let))
QED

Triviality eq_step_triple_let_plain:
  ^(eq_step ``:'a # 'b # 'c``) Q P (\WK st. T) m (\r WK st. T) /\
  (!x y z. ^(eq_step ``:'d``) Q P (\WK st. T) (tail_action x y z) (\r WK st. T)) ==>
  ^(eq_step ``:'d``) Q P (\WK st. T)
    (\st. let ((x,y,z),mid) = m st in tail_action x y z mid) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`f` |-> `\(x,y,z). (tail_action:'a -> 'b -> 'c -> 'd compiler) x y z`]
    (INST_TYPE [Type.alpha |-> ``:'a # 'b # 'c``, Type.beta |-> ``:'d``] eq_step_let_plain)) >>
  simp[] >> impl_tac
  >- (qx_gen_tac `tup` >> PairCases_on `tup` >> simp[] >> first_assum MATCH_ACCEPT_TAC) >>
  rpt strip_tac >> Cases_on `m cs` >> PairCases_on `q` >> gvs[]
QED

val extcall_triple_tac =
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM]
    (INST_TYPE [Type.alpha |-> ``:operand option``,  ``:'d`` |-> ``:vyper_value``,
      ``:'b`` |-> ``:operand option``, ``:'c`` |-> ``:(operand # type) option``] eq_step_triple_let_plain)) >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> conj_tac

val extcall_let_tac =
  FIRST (map (fn ty =>
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM]
      (INST_TYPE [Type.alpha |-> ty, Type.beta |-> ``:vyper_value``] eq_step_let_plain)) >>
    CONV_TAC (DEPTH_CONV ETA_CONV)) extcall_types) >> conj_tac

Triviality eq_step_extcall_wrap:
  ^(eq_step ``:operand``) Q P (\WK st. T) m (\r WK st. T) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (\st. let (r,mid) = m st in
      if ret = NoneT then (StackValue ann r,mid)
      else (LocatedValue ann (mk_ptr r LocMemory),mid))
    (\r WK st. T)
Proof
  Cases_on `ret = NoneT` >> simp[] >> rpt strip_tac >>
  Cases_on `m cs` >> gvs[] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[] >> first_assum ACCEPT_TAC
QED

Triviality eq_step_uncurry_plain:
  ^(eq_step Type.alpha) Q P (\WK st. T) m (\r WK st. T) ==>
  ^(eq_step Type.beta) Q P (\WK st. T)
    (\st. UNCURRY (\r. $, (f r)) (m st)) (\r WK st. T)
Proof
  BETA_TAC >> rpt strip_tac >> Cases_on `m cs` >> gvs[] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[] >> first_assum ACCEPT_TAC
QED

Theorem word_kind_compile_extcall_eq:
  (!e t. MEM e args ==> ^(eq_step ``:vyper_value``) Q P (\WK st. T) (cfn ce t e) (\r WK st. T)) /\
  acyclic_struct_metadata ce.ce_struct_fields ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (compile_call cfn ce ann ty (ExtCall static skip (name,tys,ret) opts) args dflt)
    (\r WK st. T)
Proof
  simp_tac bool_ss [] >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  Cases_on `args` >> simp[compile_call_def, LET_THM] >> simp[lower_value_def] >>
  eq_sequence_tac (FIRST [extcall_triple_tac, extcall_let_tac, extcall_bind_tac])
    (FIRST [
      eq_plain_atoms,
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_call_gas),
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_unwrap_plain),
      ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] eq_step_extcall_wrap) >>
        CONV_TAC (DEPTH_CONV ETA_CONV),
      plain_eq_rule (INST_TYPE [Type.alpha |-> ``:operand``, Type.beta |-> ``:vyper_value``]
        eq_step_uncurry_plain),
      plain_eq_rule word_kind_extcall_return_eq >> first_assum MATCH_ACCEPT_TAC,
      plain_eq_rule eq_step_ext_call_args >> qx_gen_tac `arg` >> qx_gen_tac `arg_ty` >>
        disch_then (assume_tac o MATCH_MP rich_listTheory.MEM_TAKE) >>
        first_x_assum (qspecl_then [`arg`,`arg_ty`] mp_tac) >> simp[] >> NO_TAC,
      plain_eq_rule eq_step_ext_call_kwargs >> qx_gen_tac `arg` >> qx_gen_tac `arg_ty` >>
        disch_then (assume_tac o MATCH_MP rich_listTheory.MEM_DROP_IMP) >>
        first_x_assum (qspecl_then [`arg`,`arg_ty`] mp_tac) >> simp[] >> NO_TAC,
      (first_assum (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.SPEC `h`)),
      BasicProvers.PURE_TOP_CASE_TAC >> simp[]]) >>
  rpt strip_tac >> TRY pairarg_tac >> gvs[] >>
  qexists_tac `WK` >> simp[] >> rpt strip_tac >> fs[]
QED

Triviality eq_step_expression_clause:
  ^(eq_step ``:vyper_value``) Q (?env. ^expr_typed env cenv e)
    (\WK st. T) (compile_expr cenv ty e) (\r WK st. T) /\
  ann = expr_type e ==>
  ^(dispatch_claim ``compile_expr cenv ty e cs`` ``e:expr``)
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `!cs v cs' WK. _ ==> ?W. _`
    (drule_all_then (qx_choose_then `Weq` strip_assume_tac)) >>
  mp_tac (Q.SPECL [`cenv`,`ty`,`e`,`cs`,`vv`,`cs'`,`Q`,`WK`]
    (cj 1 (REWRITE_RULE [word_kind_general_claim_def] compile_expr_word_kind_general))) >>
  simp[] >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `Wr` strip_assume_tac) >>
  qexists_tac `Weq UNION Wr` >> simp[word_kind_extension_union] >>
  qx_gen_tac `wtenv` >> strip_tac >>
  SUBGOAL_THEN ``?env. ^expr_typed env cenv e`` assume_tac
  >- (qexists_tac `wtenv` >> simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (strip_tac >> qpat_x_assum `!env. _ ==> is_word_type _ /\ _`
        (qspec_then `wtenv` mp_tac) >> simp[] >> metis_tac[]) >>
  rpt strip_tac >> fs[] >> metis_tac[IN_UNION]
QED

Triviality eq_step_child_plain:
  ^child_ih ce sz Q /\ (P ==> ?env. ^expr_typed env ce e) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (expr_child_callback sz compile_expr ce ty e) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >> mp_tac eq_step_child >> simp[] >> impl_tac
  >- (first_x_assum (qspecl_then [`e`,`ty`] mp_tac) >> simp[]) >>
  rpt strip_tac >> first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[] >> first_assum ACCEPT_TAC
QED

Triviality no_eq_expression_clause:
  EVERY (^no_variable_eq (state_insts cs))
    (state_insts (SND (compile_expr cenv ty e cs))) ==>
  ^child_claim cenv ty e cs vv cs' Q WK
Proof
  simp_tac bool_ss [] >> rpt strip_tac >> gvs[] >>
  mp_tac (Q.SPECL [`cenv`,`ty`,`e`,`cs`,`vv`,`cs'`,`Q`,`WK`]
    (cj 1 (REWRITE_RULE [word_kind_general_claim_def] compile_expr_word_kind_general))) >>
  simp[] >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `Wr` strip_assume_tac) >>
  qexists_tac `Wr` >> simp[] >> rpt strip_tac >> gvs[EVERY_MEM] >>
  metis_tac[]
QED

fun suffix_opcode_tac args fact =
  mp_tac (Q.INST (args @ [`P` |-> `\opc. opc <> EQ`,
                  `prefix_len` |-> `LENGTH (state_insts cs)`, `s` |-> `cs:compile_state`]) fact) >>
  simp_tac (srw_ss()) [state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]

Theorem word_kind_expr_leaf_eq:
  ^child_claim cenv ty (Name ann nm) cs vv cs' Q WK /\
  ^child_claim cenv ty (Literal ann lit) cs vv cs' Q WK /\
  ^child_claim cenv ty (FlagMember ann ns m) cs vv cs' Q WK /\
  ^child_claim cenv ty (TopLevelName ann ns) cs vv cs' Q WK
Proof
  simp_tac bool_ss [] >>
  (rpt conj_tac >| map (fn e =>
     mp_tac (Q.INST [`e` |-> e] no_eq_expression_clause) >> simp_tac bool_ss [] >>
     impl_tac >| [ALL_TAC, disch_then ACCEPT_TAC])
     [`Name ann nm`,`Literal ann lit`,`FlagMember ann ns m`,`TopLevelName ann ns`]) >>
  simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def, LET_THM]
  >- (irule (SIMP_RULE bool_ss [] suffix_without_eq) >>
      conj_tac >- suffix_opcode_tac [`ce` |-> `cenv:compile_env`,`ty` |-> `ann:type`,`id` |-> `nm:string`] outcomes_free_name_vv >>
      mp_tac (Q.SPECL [`cenv`,`ty`,`Name ann nm`,`cs`] (cj 1 compile_expr_ci_mono)) >>
      simp[word_kind_compile_name_eq])
  >- (irule (SIMP_RULE bool_ss [] suffix_without_eq) >>
      conj_tac >- suffix_opcode_tac [`ty` |-> `ann:type`] outcomes_free_literal_vv_suffix >>
      mp_tac (Q.SPECL [`cenv`,`ty`,`Literal ann lit`,`cs`] (cj 1 compile_expr_ci_mono)) >>
      simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def])
  >- simp[EVERY_MEM] >>
  rpt BasicProvers.TOP_CASE_TAC >>
  simp[emit_inst_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       fresh_id_def, emit_def, state_insts_def, all_blocks_def,
       MAP_APPEND, FLAT_APPEND, EVERY_MEM, mk_inst_def] >> rpt strip_tac >> gvs[]
QED

Theorem word_kind_expr_dispatch_eq:
  (^(dispatch_claim ``compile_builtin_dispatch cenv ann ty bi args cs``
                    ``Builtin ann bi args``) ==>
   ^child_claim cenv ty (Builtin ann bi args) cs vv cs' Q WK) /\
  (^(dispatch_claim ``compile_type_builtin_dispatch cenv ann ty tb ret_ty args cs``
                    ``TypeBuiltin ann tb ret_ty args``) ==>
   ^child_claim cenv ty (TypeBuiltin ann tb ret_ty args) cs vv cs' Q WK)
Proof
  simp[expr_type_def, word_kind_expr_builtin_dispatch,
       exprSimHypsTheory.compile_expr_type_builtin_dispatch]
QED

Triviality eq_step_builtin_clause:
  ^(eq_step ``:vyper_value``) Q (?env. ^expr_typed env cenv (Builtin ann bi args))
    (\WK st. T) (compile_builtin_dispatch cenv ann ty bi args) (\r WK st. T) ==>
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty bi args cs``
                    ``Builtin ann bi args``)
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `!cs v cs' WK. _ ==> ?W. _`
    (drule_all_then (qx_choose_then `Weq` strip_assume_tac)) >>
  mp_tac (Q.SPECL [`cenv`,`ann`,`ty`,`bi`,`args`,`cs`,`vv`,`cs'`,`Q`,`WK`]
    (cj 2 (REWRITE_RULE [word_kind_general_claim_def] compile_expr_word_kind_general))) >>
  simp[] >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `Wr` strip_assume_tac) >>
  qexists_tac `Weq UNION Wr` >> simp[word_kind_extension_union] >>
  qx_gen_tac `wtenv` >> strip_tac >>
  SUBGOAL_THEN ``?env. ^expr_typed env cenv (Builtin ann bi args)`` assume_tac
  >- (qexists_tac `wtenv` >> simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (strip_tac >> qpat_x_assum `!env. _ ==> is_word_type _ /\ _`
        (qspec_then `wtenv` mp_tac) >> simp[] >> metis_tac[]) >>
  rpt strip_tac >> fs[] >> metis_tac[IN_UNION]
QED

val sbuiltin_size = ``list_size expr_size args + cenv_defaults_size cenv``
val sbuiltin_typed = ``?env. ^expr_typed env cenv (Builtin ann bi args)``

Triviality eq_step_builtin_body:
  ^(eq_step ``:vyper_value``) Q ^sbuiltin_typed (\WK st. T)
    (compile_builtin_dispatch_body
       (expr_child_callback ^sbuiltin_size compile_expr) cenv ann ty bi args) (\r WK st. T) ==>
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty bi args cs``
                    ``Builtin ann bi args``)
Proof
  simp_tac bool_ss [] >> strip_tac >> mp_tac eq_step_builtin_clause >>
  simp_tac bool_ss [] >> impl_tac
  >- (ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
      first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Triviality eq_step_wrap_stack:
  ^(eq_step ``:operand``) Q P (\WK st. T) m (\r WK st. T) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T) (\st. as_stack_val ann (m st)) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> rpt strip_tac >> Cases_on `m cs` >> gvs[as_stack_val_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[] >> first_assum ACCEPT_TAC
QED

Theorem word_kind_builtin_env_eq:
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty (Env item) args cs``
                    ``Builtin ann (Env item) args``)
Proof
  mp_tac (Q.INST [`bi` |-> `Env item`] eq_step_builtin_body) >>
  simp_tac bool_ss [] >> impl_tac
  >- (simp_tac (srw_ss()) [compile_builtin_dispatch_body_def] >>
      plain_eq_rule eq_step_wrap_stack >>
      Cases_on `item` >> simp[compile_env_var_def] >> eq_abi_tac) >>
  disch_then ACCEPT_TAC
QED

Triviality eq_step_lower_plain:
  ^(eq_step ``:vyper_value``) Q P (\WK st. T) (cfn ce ty e) (\r WK st. T) ==>
  ^(eq_step ``:operand``) Q P (\WK st. T) (lower_value cfn ce ty e) (\r WK st. T)
Proof
  simp_tac (srw_ss()) [lower_value_def] >> strip_tac >>
  plain_eq_rule (Q.INST [`A` |-> `\WK st. T`,`R` |-> `\r WK st. T`]
    (INST_TYPE [Type.alpha |-> ``:vyper_value``,Type.beta |-> ``:operand``] eq_step_bind_plain)) >>
  simp[] >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_unwrap_plain)
QED

Triviality builtin_callback_eq:
  ^child_ih cenv ^sbuiltin_size Q /\
  ((^sbuiltin_typed) ==> MEM e args) ==>
  ^(eq_step ``:vyper_value``) Q ^sbuiltin_typed (\WK st. T)
    (expr_child_callback ^sbuiltin_size compile_expr cenv ty e) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`ce` |-> `cenv:compile_env`,`sz` |-> `^sbuiltin_size`,
                  `P` |-> `^sbuiltin_typed`] eq_step_child_plain) >>
  simp_tac bool_ss [] >> impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      disch_then (fn th => assume_tac th >> strip_assume_tac th) >>
      `MEM e args` by (first_x_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC) >>
      qexists_tac `env` >> simp[] >>
      rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
        qpat_x_assum `well_typed_expr _ (Builtin _ _ _)` mp_tac >>
        simp[well_typed_expr_def] >> strip_tac >>
        metis_tac[exprSimSourceTheory.well_typed_exprs_member]]) >>
  disch_then ACCEPT_TAC
QED

Triviality word_kind_unary_no_own_eq:
  MEM bi [Not;Neg;Ceil;Floor;BlockHash;BlobHash] /\
  (!ct. ^(eq_step ``:operand``) Q P (\WK st. T) (lower_value cfn ce ct (HD args)) (\r WK st. T)) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (compile_builtin_dispatch_body cfn ce ann ty bi args) (\r WK st. T)
Proof
  simp_tac (srw_ss()) [MEM] >> strip_tac >> gvs[compile_builtin_dispatch_body_def, LET_THM] >>
  eq_sequence_tac (FIRST [extcall_let_tac, eq_bind_plain_tac])
    (FIRST [eq_plain_atoms, plain_eq_rule eq_step_wrap_stack,
      first_assum (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.SPEC `ty`)]) >>
  TRY (qmatch_goalsub_abbrev_tac `compile_invert _ _ _` >>
       Cases_on `expr_type (HD args) = BaseT BoolT`) >>
  TRY (qmatch_goalsub_abbrev_tac `compile_neg _ neg_ty` >> Cases_on `type_bounds neg_ty`) >>
  TRY (qmatch_goalsub_abbrev_tac `compile_invert _ inv_ty _` >> Cases_on `inv_ty`) >>
  simp[compile_neg_def, compile_invert_def, builtinMiscTheory.compile_ceil_def, builtinMiscTheory.compile_floor_def,
       builtinMiscTheory.compile_blockhash_def, builtinMiscTheory.compile_blobhash_def, builtinSimpleTheory.compile_select_def,
       LET_THM, comp_ignore_bind_def] >> gvs[] >>
  eq_sequence_tac (FIRST [extcall_let_tac, eq_bind_plain_tac])
    (FIRST [eq_plain_atoms, plain_eq_rule eq_step_wrap_stack])
QED

Theorem word_kind_builtin_unary_eq:
  ^child_ih cenv ^sbuiltin_size Q /\ MEM bi [Not;Neg;Ceil;Floor;BlockHash;BlobHash] ==>
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty bi args cs``
                    ``Builtin ann bi args``)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac eq_step_builtin_body >> simp_tac bool_ss [] >> impl_tac
  >- (plain_eq_rule word_kind_unary_no_own_eq >> conj_tac
      >- (qpat_assum `MEM bi _` mp_tac >> simp_tac (srw_ss()) []) >>
      qx_gen_tac `ct` >> plain_eq_rule eq_step_lower_plain >>
      mp_tac (Q.INST [`e` |-> `HD args`,`ty` |-> `ct:type`] builtin_callback_eq) >>
      simp_tac bool_ss [] >> impl_tac
      >- (Cases_on `args` >> simp[] >> simp[well_typed_expr_def] >>
          qpat_x_assum `MEM bi _` mp_tac >>
          simp[MEM] >> strip_tac >> gvs[well_typed_builtin_app_def]) >>
      disch_then ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED


Theorem eq_step_ptr_load_plain:
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_ptr_load ctor imm loc addr) (\r WK st. T)
Proof
  mp_tac (Q.INST [`needle` |-> `Lit 0w`] eq_step_ptr_load) >>
  simp[word_kind_operand_def] >> rpt strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[] >> first_assum ACCEPT_TAC
QED

Triviality builtin_arg_index:
  (k < LENGTH (args:expr list) ==> MEM (EL k args) args) /\
  (0 < LENGTH args ==> MEM (HD args) args)
Proof
  simp[EL_MEM] >> Cases_on `args` >> simp[]
QED

Theorem word_kind_builtin_simple_eq:
  ^child_ih cenv ^sbuiltin_size Q /\
  MEM bi [CalldataLen;Len;AddMod;MulMod;PowMod256] ==>
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty bi args cs``
                    ``Builtin ann bi args``)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  qabbrev_tac `P = ^sbuiltin_typed` >>
  `(P /\ bi = Len ==> 1 <= LENGTH args) /\
   (P /\ MEM bi [AddMod;MulMod] ==> 3 <= LENGTH args) /\
   (P /\ bi = PowMod256 ==> 2 <= LENGTH args)` by
    (simp[Abbr `P`] >> rpt strip_tac >>
     qpat_x_assum `well_typed_expr _ _` mp_tac >>
     gvs[well_typed_expr_def, well_typed_builtin_app_def, MEM] >>
     strip_tac >> qpat_x_assum `MAP _ _ = _` (mp_tac o AP_TERM ``LENGTH:type list -> num``) >> simp[]) >>
  `!e ct. (P ==> MEM e args) ==>
       ^(eq_step ``:vyper_value``) Q P (\WK st. T)
         (expr_child_callback ^sbuiltin_size compile_expr cenv ct e) (\r WK st. T)` by
    (qx_gen_tac `arg` >> qx_gen_tac `ct` >> strip_tac >>
     mp_tac (Q.INST [`e` |-> `arg:expr`, `ty` |-> `ct:type`] builtin_callback_eq) >>
     qpat_assum `Abbrev (P <=> _)` (fn th =>
       simp_tac bool_ss [GSYM (BETA_RULE (REWRITE_RULE [markerTheory.Abbrev_def] th))]) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  mp_tac eq_step_builtin_body >> simp_tac bool_ss [] >>
  qpat_assum `Abbrev (P <=> _)` (fn th =>
       simp_tac bool_ss [GSYM (BETA_RULE (REWRITE_RULE [markerTheory.Abbrev_def] th))]) >> impl_tac
  >- (qpat_x_assum `MEM bi _` mp_tac >> simp[MEM] >> strip_tac >>
      gvs[compile_builtin_dispatch_body_def, LET_THM,
          builtinSimpleTheory.compile_builtin_calldatasize_def,
          builtinSimpleTheory.compile_builtin_len_def, builtinMathTheory.compile_addmod_def,
          builtinMathTheory.compile_mulmod_def,builtinMathTheory.compile_pow_mod256_def,
          comp_ignore_bind_def, arithmeticTheory.ADD_COMM] >>
      eq_sequence_tac (FIRST [extcall_let_tac, eq_bind_plain_tac])
        (FIRST [eq_plain_atoms, plain_eq_rule eq_step_wrap_stack,
          plain_eq_rule eq_step_lower_plain,
          MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_ptr_load_plain),
          (simp_tac (srw_ss()) [expr_child_callback_def, arithmeticTheory.ADD_COMM] >>
           qpat_assum `!e ct. (P ==> MEM e args) ==> _` ho_match_mp_tac >>
           strip_tac >> irule (cj 1 builtin_arg_index) >> fs[] >> numLib.ARITH_TAC >> NO_TAC),
          (simp_tac (srw_ss()) [expr_child_callback_def, arithmeticTheory.ADD_COMM] >>
           qpat_assum `!e ct. (P ==> MEM e args) ==> _` ho_match_mp_tac >>
           strip_tac >> irule (cj 2 builtin_arg_index) >> fs[] >> numLib.ARITH_TAC >> NO_TAC)])) >>
  disch_then ACCEPT_TAC
QED

Triviality eq_step_call_void:
  (!e ct. MEM e args ==>
     ^(eq_step ``:operand``) Q P (\WK st. T) (lower_value cfn ce ct e) (\r WK st. T)) /\
  (target = RawRevert \/ target = SelfDestructTarget \/ (?g. target = Send g)) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (compile_call cfn ce ann ty target args dflt) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >> gvs[] >>
  Cases_on `args` >> simp[compile_call_def, LET_THM] >>
  TRY (Cases_on `t` >> simp[]) >> TRY (Cases_on `t'` >> simp[]) >>
  simp[builtinSystemTheory.compile_send_def, builtinSystemTheory.compile_raw_revert_def,
       builtinSystemTheory.compile_selfdestruct_def, comp_ignore_bind_def] >>
  eq_sequence_tac (FIRST [extcall_let_tac,eq_bind_plain_tac])
    (FIRST [eq_plain_atoms,
      plain_eq_rule (List.last (CONJUNCTS eq_abi_buffer_atoms)) >> simp[],
      plain_eq_rule (INST_TYPE [Type.alpha |-> ``:unit``, Type.beta |-> ``:vyper_value``]
        eq_step_uncurry_plain),
      (first_assum (fn th => ho_match_mp_tac th >> simp[] >> NO_TAC)),
      BasicProvers.PURE_TOP_CASE_TAC >> simp[]]) >>
  rpt strip_tac >> gvs[] >> qexists_tac `WK` >> simp[] >>
  rpt strip_tac >> fs[]
QED

val simple_call_expr = ``Call ann target args dflt``
val simple_call_size = ``expr_size ^simple_call_expr + cenv_defaults_size cenv``
val simple_call_typed = ``?env. ^expr_typed env cenv ^simple_call_expr``

Triviality simple_call_child_eq:
  ^child_ih cenv ^simple_call_size Q /\ MEM e args /\
  (target = RawRevert \/ target = SelfDestructTarget \/ (?g. target = Send g)) ==>
  ^(eq_step ``:operand``) Q ^simple_call_typed (\WK st. T)
    (lower_value (expr_child_callback ^simple_call_size compile_expr) cenv ct e) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  plain_eq_rule eq_step_lower_plain >>
  mp_tac (Q.INST [`ce` |-> `cenv:compile_env`, `sz` |-> `^simple_call_size`,
                  `ty` |-> `ct:type`, `P` |-> `^simple_call_typed`] eq_step_child_plain) >>
  simp_tac bool_ss [] >> impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      disch_then (qx_choose_then `wtenv` strip_assume_tac) >>
      qexists_tac `wtenv` >> rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
        qpat_x_assum `well_typed_expr _ (Call _ _ _ _)` mp_tac >>
        qpat_x_assum `target = _ \/ _` strip_assume_tac >>
        gvs[well_typed_expr_def] >> strip_tac >>
        metis_tac[exprSimSourceTheory.well_typed_exprs_member]]) >>
  disch_then ACCEPT_TAC
QED

Theorem word_kind_expr_void_call_eq:
  ^child_ih cenv ^simple_call_size Q /\
  (target = RawRevert \/ target = SelfDestructTarget \/ (?g. target = Send g)) ==>
  ^child_claim cenv ty ^simple_call_expr cs vv cs' Q WK
Proof
  simp_tac bool_ss [] >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  mp_tac (Q.INST [`e` |-> `^simple_call_expr`] eq_step_expression_clause) >>
  simp_tac bool_ss [expr_type_def] >> impl_tac
  >- (ONCE_REWRITE_TAC [cj 1 compile_expr_raw_def] >>
      simp_tac std_ss [compile_expr_body_def, expr_type_def, LET_THM, TypeBase.case_def_of ``:expr``] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      mp_tac (Q.INST [`cfn` |-> `expr_child_callback ^simple_call_size compile_expr`,
                      `ce` |-> `cenv:compile_env`, `P` |-> `^simple_call_typed`]
                (INST_TYPE [Type.alpha |-> ``:type``,Type.beta |-> ``:expr option``] eq_step_call_void)) >>
      simp_tac bool_ss [] >> impl_tac
      >- (conj_tac >- (rpt gen_tac >> strip_tac >>
            mp_tac (Q.INST [`e` |-> `e:expr`, `ct` |-> `ct:type`] simple_call_child_eq) >>
            simp_tac bool_ss [] >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
            disch_then ACCEPT_TAC) >>
          first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Triviality eq_step_attribute:
  ^(eq_step ``:vyper_value``) Q P (\WK st. T) (cfn ce ty e) (\r WK st. T) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T) (compile_attribute cfn ce ann ty e fld)
    (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  simp_tac (srw_ss()) [compile_attribute_def, LET_THM] >>
  eq_sequence_tac (FIRST [eq_plain_bind [``:vyper_value``,``:operand``] ``:vyper_value``] >> conj_tac)
    (FIRST [eq_plain_atoms, first_assum ACCEPT_TAC,
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (Q.INST
        [`A` |-> `\WK st. T`,`R` |-> `\r WK st. T`]
        (INST_TYPE [Type.alpha |-> ``:vyper_value``] eq_step_return)))])
QED

Theorem word_kind_expr_attribute_eq:
  ^child_ih cenv (expr_size (Attribute ann e fld) + cenv_defaults_size cenv) Q ==>
  ^child_claim cenv ty (Attribute ann e fld) cs vv cs' Q WK
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`e` |-> `Attribute ann e fld`] eq_step_expression_clause) >>
  simp_tac bool_ss [expr_type_def] >> impl_tac
  >- (ONCE_REWRITE_TAC [cj 1 compile_expr_raw_def] >>
      simp_tac std_ss [compile_expr_body_def, expr_type_def, LET_THM, TypeBase.case_def_of ``:expr``] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      plain_eq_rule eq_step_attribute >>
      mp_tac (Q.INST [`ce` |-> `cenv:compile_env`,
                      `sz` |-> `expr_size (Attribute ann e fld) + cenv_defaults_size cenv`,
                      `P` |-> `?env. ^expr_typed env cenv (Attribute ann e fld)`] eq_step_child_plain) >>
      simp_tac bool_ss [] >> impl_tac
      >- (conj_tac >- first_assum ACCEPT_TAC >>
          disch_then (qx_choose_then `wtenv` strip_assume_tac) >>
          qexists_tac `wtenv` >> rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
            qpat_x_assum `well_typed_expr _ (Attribute _ _ _)` mp_tac >>
            simp[well_typed_expr_def]]) >>
      disch_then ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED


Triviality wrap_result_state:
  SND ((\(r,st). (f r,st)) p) = SND p
Proof
  Cases_on `p` >> simp[]
QED

Theorem word_kind_type_builtin_simple_eq:
  MEM tb [Empty;MaxValue;MinValue;Epsilon] ==>
  ^(dispatch_claim ``compile_type_builtin_dispatch cenv ann ty tb ret_ty args cs``
                     ``TypeBuiltin ann tb ret_ty args``)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`e` |-> `TypeBuiltin ann tb ret_ty args`] no_eq_expression_clause) >>
  simp_tac bool_ss [exprSimHypsTheory.compile_expr_type_builtin_dispatch, expr_type_def] >>
  impl_tac
  >- (qpat_x_assum `MEM tb _` mp_tac >> simp[MEM] >> strip_tac >>
      gvs[Once (cj 3 compile_expr_raw_def), compile_type_builtin_dispatch_body_def, LET_THM] >>
      FIRST [qmatch_goalsub_abbrev_tac `type_bounds ret_ty` >>
             Cases_on `type_bounds ret_ty`,
             Cases_on `is_word_type ret_ty`] >>
      simp[wrap_result_state, EVERY_MEM] >>
      qmatch_goalsub_abbrev_tac `compile_builtin_empty_complex sz bs cs` >>
      simp[GSYM EVERY_MEM] >> irule (SIMP_RULE bool_ss [] suffix_without_eq) >>
      conj_tac
      >- suffix_opcode_tac [] ctorCallFreeMemoryTheory.outcomes_free_builtin_empty_complex_suffix >>
      mp_tac (Q.SPECL [`cenv`,`ann`,`ty`,`Empty`,`ret_ty`,`args`,`cs`] (cj 3 compile_expr_ci_mono)) >>
      simp[Once (cj 3 compile_expr_raw_def), compile_type_builtin_dispatch_body_def, LET_THM,
           wrap_result_state, Abbr `sz`, Abbr `bs`]) >>
  disch_then ACCEPT_TAC
QED

val extcall_expr =
  ``Call ann (ExtCall static skip (name,tys,ret) opts) args dflt``
val extcall_typed = ``?env. ^expr_typed env cenv ^extcall_expr``
val extcall_size = ``expr_size ^extcall_expr + cenv_defaults_size cenv``

Theorem compile_expr_extcall_word_kind_eq:
  ^child_ih cenv ^extcall_size Q /\
  acyclic_struct_metadata cenv.ce_struct_fields ==>
  ^(dispatch_claim ``compile_expr cenv ty ^extcall_expr cs`` extcall_expr)
Proof
  simp_tac bool_ss [] >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  mp_tac (Q.INST [`e` |-> `^extcall_expr`] eq_step_expression_clause) >>
  simp_tac bool_ss [expr_type_def] >>
  impl_tac
  >- (ONCE_REWRITE_TAC [cj 1 compile_expr_raw_def] >>
      simp_tac std_ss [compile_expr_body_def, expr_type_def, LET_THM, TypeBase.case_def_of ``:expr``] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      mp_tac (Q.INST [`cfn` |-> `expr_child_callback ^extcall_size compile_expr`,
                      `ce` |-> `cenv:compile_env`, `P` |-> `^extcall_typed`]
                (INST_TYPE [Type.alpha |-> ``:type``, Type.beta |-> ``:expr option``]
                  word_kind_compile_extcall_eq)) >>
      simp_tac bool_ss [] >> impl_tac
      >- (conj_tac
          >- (rpt gen_tac >> strip_tac >>
              mp_tac (Q.INST [`ce` |-> `cenv:compile_env`, `sz` |-> `^extcall_size`,
                              `P` |-> `^extcall_typed`, `ty` |-> `t:type`] eq_step_child_plain) >>
              simp_tac bool_ss [] >> impl_tac
              >- (conj_tac >- first_assum ACCEPT_TAC >>
                  disch_then (qx_choose_then `wtenv` strip_assume_tac) >>
                  qexists_tac `wtenv` >> simp[] >>
                  qpat_x_assum `well_typed_expr wtenv (Call _ _ _ _)` mp_tac >>
                  simp[well_typed_expr_def] >> strip_tac >>
                  metis_tac[exprSimSourceTheory.well_typed_exprs_member]) >>
              disch_then ACCEPT_TAC) >>
          first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem word_kind_typed_copy_eq:
  acyclic_struct_metadata ce.ce_struct_fields ==>
  ^(eq_step ``:unit``) Q P (\WK st. T)
    (compile_store_memory_typed ce dst dt src sty) (\r WK st. T) /\
  ^(eq_step ``:unit``) Q P (\WK st. T)
    (compile_typed_copy_fields ce dst src dts sts doff soff) (\r WK st. T) /\
  ^(eq_step ``:unit``) Q P (\WK st. T)
    (compile_copy_sarray_typed ce dst dt src sty n) (\r WK st. T) /\
  ^(eq_step ``:unit``) Q P (\WK st. T)
    (compile_copy_dynarray_typed ce dst dt cap src sty) (\r WK st. T) /\
  ^(eq_step ``:unit``) Q P (\WK st. T)
    (compile_struct_typed_copy ce dst src dfs sfs doff soff) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >> rpt conj_tac >> eq_keep_plain ``:unit`` >>
  simp[word_kind_keep_typed_copy] >> gen_tac >>
  irule (SIMP_RULE (srw_ss()) [] suffix_without_eq) >> simp[ci_mono_typed_memory_family] >>
  mp_tac (Q.INST [`P` |-> `\opc. opc <> EQ`,
    `prefix_len` |-> `LENGTH (state_insts cs)`] typed_copy_opcodes_suffix) >>
  simp_tac (srw_ss()) [MEM, DISJ_IMP_THM, FORALL_AND_THM] >>
  disch_then (fn th => FIRST (map (fn case_th => irule case_th >> simp[
    state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]) (CONJUNCTS th)))
QED


Triviality eq_step_simple_builtin_tail:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_slice_calldata a b sz) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_uint2str a n sz) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> conj_tac >>
  eq_keep_plain ``:operand`` >>
  simp[word_kind_keep_slice, word_kind_keep_uint2str] >> gen_tac >>
  simp[builtinBytesTheory.compile_slice_calldata_def, builtinBytesTheory.compile_slice_out_buf_def,
       builtinBytesTheory.compile_assert_slice_bounds_def,
       builtinStringsTheory.compile_uint2str_def, compile_alloc_buffer_def, comp_ignore_bind_def] >>
  REPEAT (FIRST [no_variable_eq_tac >> CHANGED_TAC (simp[EVERY_MEM, mk_inst_def]),
    pairarg_tac >> gvs[], BasicProvers.PURE_TOP_CASE_TAC >> simp[]]) >>
  simp_tac bool_ss [GSYM EVERY_MEM, comp_ignore_bind_def] >>
  no_variable_eq_tac >> simp[EVERY_MEM, mk_inst_def]
QED

Triviality eq_step_wei_tail:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_as_wei_value_int a scale signed) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_as_wei_value_decimal a scale divisor) (\r WK st. T)
Proof
  Cases_on `scale = 1` >> Cases_on `signed` >>
  simp[builtinMiscTheory.compile_as_wei_value_int_def,
       builtinMiscTheory.compile_as_wei_value_decimal_def, comp_ignore_bind_def] >>
  rpt conj_tac >> eq_abi_tac
QED

Triviality eq_step_wrap_ptr:
  ^(eq_step ``:operand``) Q P (\WK st. T) m (\r WK st. T) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (\st. as_ptr_val ann LocMemory (m st)) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> rpt strip_tac >> Cases_on `m cs` >> gvs[as_ptr_val_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[] >> first_assum ACCEPT_TAC
QED

Triviality uncurry_comp_bind:
  UNCURRY f (m cs) = comp_bind m f cs
Proof
  Cases_on `m cs` >> simp[comp_bind_def]
QED

Triviality unary_tail_builtin_eq:
  (!ct. ^(eq_step ``:operand``) Q P (\WK st. T) (lower_value cfn ce ct (HD args)) (\r WK st. T)) /\
  (?item n unit. MEM bi [Acc item;CalldataSlice n;Uint2Str n;AsWeiValue unit;NamedConst]) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (compile_builtin_dispatch_body cfn ce ann ty bi args) (\r WK st. T)
Proof
  simp_tac (srw_ss()) [MEM] >> strip_tac >> gvs[compile_builtin_dispatch_body_def, LET_THM] >>
  eq_sequence_tac (FIRST [extcall_let_tac, eq_bind_plain_tac])
    (FIRST [eq_plain_atoms, plain_eq_rule eq_step_wrap_stack, plain_eq_rule eq_step_wrap_ptr,
      FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [])
        (CONJUNCTS eq_step_simple_builtin_tail @ CONJUNCTS eq_step_wei_tail)),
      first_assum (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.SPEC `ty`)])
  >- (Cases_on `item` >> Cases_on `is_self_addr (HD args)` >>
      simp[compile_acc_def, LET_THM] >> REWRITE_TAC [uncurry_comp_bind] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      eq_sequence_tac eq_bind_plain_tac
        (FIRST [eq_plain_atoms, first_assum (MATCH_ACCEPT_TAC o Q.SPEC `BaseT AddressT`)]) >>
      rpt strip_tac >> gvs[] >> qexists_tac `WK` >> simp[] >> rpt strip_tac >> fs[])
  >- (Cases_on `is_decimal_type (expr_type (HD args))` >> simp[] >>
      plain_eq_rule eq_step_wrap_stack >>
      FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) []) (CONJUNCTS eq_step_wei_tail)))
  >- (Cases_on `is_word_type ann` >> simp[as_stack_val_def, as_ptr_val_def] >>
      rpt strip_tac >> gvs[] >> qexists_tac `WK` >> simp[] >> rpt strip_tac >> fs[])
QED

Theorem word_kind_builtin_unary_tail_eq:
  ^child_ih cenv ^sbuiltin_size Q /\
  (?item n unit. MEM bi [Acc item;CalldataSlice n;Uint2Str n;AsWeiValue unit;NamedConst]) ==>
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty bi args cs``
                    ``Builtin ann bi args``)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac eq_step_builtin_body >> simp_tac bool_ss [] >> impl_tac
  >- (plain_eq_rule unary_tail_builtin_eq >> conj_tac
      >- (qx_gen_tac `ct` >> plain_eq_rule eq_step_lower_plain >>
          mp_tac (Q.INST [`e` |-> `HD args`,`ty` |-> `ct:type`] builtin_callback_eq) >>
          simp_tac bool_ss [] >> impl_tac
          >- (conj_tac >- first_assum ACCEPT_TAC >>
              Cases_on `args` >> simp[] >>
              qpat_x_assum `MEM bi _` mp_tac >>
              simp[MEM, well_typed_expr_def] >> strip_tac >>
              gvs[well_typed_builtin_app_def]) >>
          disch_then ACCEPT_TAC) >>
      map_every qexists_tac [`item`, `n`, `unit`] >> fs[MEM]) >>
  disch_then ACCEPT_TAC
QED

val call_step_types = [``:vyper_value``, ``:operand list``, ``:buffer option``] @ result_types
val call_step_bind_tac = FIRST (map (eq_plain_bind call_step_types) call_step_types) >> conj_tac

Triviality eq_step_stage_args:
  !args flags tys.
    acyclic_struct_metadata ce.ce_struct_fields /\
    (!e. MEM e args ==> ^(eq_step ``:vyper_value``) Q P (\WK st. T)
      (cfn ce (expr_type e) e) (\r WK st. T)) ==>
    ^(eq_step ``:operand list``) Q P (\WK st. T)
      (compile_stage_intcall_args cfn ce args flags tys) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> Induct >> rpt gen_tac >> strip_tac
  >- (simp[compile_stage_intcall_args_def] >>
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
        (Q.INST [`A` |-> `\WK st. T`, `R` |-> `\r WK st. T`]
          (INST_TYPE [Type.alpha |-> ``:operand list``] eq_step_return)))) >>
  rename1 `compile_stage_intcall_args cfn ce (head::args) flags tys _` >>
  `!rest_flags rest_tys. ^(eq_step ``:operand list``) Q P (\WK st. T)
      (compile_stage_intcall_args cfn ce args rest_flags rest_tys) (\r WK st. T)` by
    (rpt gen_tac >>
     qpat_assum `!flags tys. _ ==> _` (qspecl_then [`rest_flags`, `rest_tys`] mp_tac) >>
     simp_tac bool_ss [] >> impl_tac
     >- (conj_tac >- first_assum ACCEPT_TAC >>
         qx_gen_tac `arg` >> strip_tac >>
         qpat_assum `!e. MEM e (head::args) ==> _` (qspec_then `arg` mp_tac) >> simp[]) >>
     disch_then ACCEPT_TAC) >>
  `^(eq_step ``:vyper_value``) Q P (\WK st. T)
      (cfn ce (expr_type head) head) (\r WK st. T)` by
    (qpat_assum `!e. MEM e (head::args) ==> _` (qspec_then `head` mp_tac) >> simp[]) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
  Cases_on `flags` >> Cases_on `tys` >>
  TRY (rename1 `compile_stage_intcall_args cfn ce (head::args) (pass::rest) (_::_) _` >>
       Cases_on `pass`) >>
  simp[compile_stage_intcall_args_def, LET_THM, comp_ignore_bind_def] >>
  eq_sequence_tac call_step_bind_tac
    (FIRST [
      eq_plain_atoms,
      plain_eq_rule eq_step_store_memory >> first_assum ACCEPT_TAC,
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_unwrap_plain),
      plain_eq_rule (Q.INST [`A` |-> `\WK st. T`, `R` |-> `\r WK st. T`]
        (INST_TYPE [Type.alpha |-> ``:operand list``] eq_step_return)) >> simp[],
      first_assum ACCEPT_TAC,
      qpat_assum `!rest_flags rest_tys cs. _` MATCH_ACCEPT_TAC,
      (qmatch_goalsub_abbrev_tac `compile_store_bytestring _ _` >>
       eq_keep_plain ``:unit`` >> simp[word_kind_keep_store_bytestring] >>
       gen_tac >> simp[compile_store_bytestring_def, flat_bytestring_copy_len] >>
       no_variable_eq_tac)]) >>
  rpt strip_tac >> gvs[comp_return_def] >>
  TRY (qexists_tac `WK` >> simp[] >> rpt strip_tac >> fs[]) >>
  simp[EVERY_MEM]
QED

Triviality eq_step_store_multi_results:
  !rs off. ^(eq_step ``:unit``) Q P (\WK st. T)
    (store_multi_results buf rs off) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> Induct >> simp[store_multi_results_def, comp_ignore_bind_def] >> eq_abi_tac >>
  first_assum (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.SPEC `off + 32`)
QED

Triviality eq_step_emit_invoke_multi:
  ^(eq_step ``:operand list``) Q P (\WK st. T)
    (emit_multi_op INVOKE ops n) (\r WK st. T)
Proof
  eq_keep_plain ``:operand list`` >> simp[word_kind_keep_emit_multi] >>
  gen_tac >> irule ctorCallFreeRulesTheory.every_state_insts_emit_multi_op >>
  simp[EVERY_MEM, mk_inst_def]
QED

Theorem word_kind_intcall_frame_eq:
  acyclic_struct_metadata ce.ce_struct_fields /\
  (!e. MEM e args ==> ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (cfn ce (expr_type e) e) (\r WK st. T)) /\
  (!e. MEM e (omitted_defaults ce (nsid_to_string fid) (LENGTH args)) ==>
    ^(eq_step ``:vyper_value``) Q P (\WK st. T)
      (cfn (cenv_without_defaults ce (nsid_to_string fid)) (expr_type e) e) (\r WK st. T)) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (compile_call cfn ce ann ty (IntCall abs fid) args dflt) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  qabbrev_tac `name = nsid_to_string fid` >>
  Cases_on `ce.ce_func_info name` >>
  rename1 `ce.ce_func_info name = (nret,info)` >> Cases_on `info` >>
  rename1 `ce.ce_func_info name = (nret,bs,flags)` >>
  Cases_on `nret = 0` >> Cases_on `bs = 0` >>
  simp[compile_call_def, LET_THM] >> REWRITE_TAC [uncurry_comp_bind] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  REPEAT (FIRST [
    CHANGED_TAC (eq_sequence_tac call_step_bind_tac
      (FIRST [eq_plain_atoms,
        MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_emit_invoke_multi),
        MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_store_multi_results),
        (plain_eq_rule eq_step_stage_args >> conj_tac
         >- fs[cenv_without_defaults_def] >>
         qx_gen_tac `arg` >> strip_tac >>
         first_assum (fn th => mp_tac (Q.SPEC `arg` th) >>
           simp_tac bool_ss [] >> impl_tac >- first_assum ACCEPT_TAC >>
           disch_then ACCEPT_TAC))])),
    (Cases_on `return_buf` >> simp[])]) >>
  rpt strip_tac >> gvs[] >> qexists_tac `WK` >> simp[] >> rpt strip_tac >> fs[]
QED

Triviality intcall_default_typed:
  ^expr_typed env ce (Call ann (IntCall abs fid) args dflt) /\
  MEM d (omitted_defaults ce (nsid_to_string fid) (LENGTH args)) ==>
  ?denv. ^expr_typed denv (cenv_without_defaults ce (nsid_to_string fid)) d
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `fid IN FDOM env.fn_sigs` by
    (Cases_on `fid` >> fs[well_typed_expr_def, FLOOKUP_DEF] >>
     Cases_on `(q,r) IN FDOM env.fn_sigs` >> fs[]) >>
  qpat_x_assum `MEM d (omitted_defaults _ _ _)` mp_tac >>
  simp[omitted_defaults_def, LET_THM] >>
  Cases_on `ALOOKUP ce.ce_func_defaults (nsid_to_string fid)` >> simp[] >>
  strip_tac >> drule rich_listTheory.MEM_DROP_IMP >> strip_tac >>
  qpat_assum `!fid ds d. _ ==> _`
    (qspecl_then [`fid`, `x:expr list`, `d:expr`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `denv` strip_assume_tac) >>
  qexists_tac `denv` >> fs[cenv_without_defaults_def, alistTheory.ALOOKUP_FILTER] >>
  rpt strip_tac >> fs[] >>
  FIRST [first_x_assum drule >> simp[] >> NO_TAC,
    qpat_assum `!fid ds d. _ ==> _` (drule_all_then ACCEPT_TAC)]
QED

val intcall_expr = ``Call ann (IntCall abs fid) args dflt``
val intcall_typed = ``?env. ^expr_typed env cenv ^intcall_expr``
val intcall_size = ``expr_size ^intcall_expr + cenv_defaults_size cenv``

fun intcall_child_tac ce =
  mp_tac (Q.INST [`ce` |-> ce, `P` |-> `^intcall_typed`, `sz` |-> `^intcall_size`,
    `ty` |-> `expr_type arg`, `e` |-> `arg:expr`] eq_step_child_plain) >>
  simp_tac bool_ss [] >> impl_tac

Theorem compile_expr_intcall_word_kind_eq:
  (!ce. acyclic_struct_metadata ce.ce_struct_fields ==> ^child_ih ce ^intcall_size Q) /\
  acyclic_struct_metadata cenv.ce_struct_fields ==>
  ^(dispatch_claim ``compile_expr cenv ty ^intcall_expr cs`` intcall_expr)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`e` |-> `^intcall_expr`] eq_step_expression_clause) >>
  simp_tac bool_ss [expr_type_def] >> impl_tac
  >- (ONCE_REWRITE_TAC [cj 1 compile_expr_raw_def] >>
      simp_tac std_ss [compile_expr_body_def, expr_type_def, LET_THM, TypeBase.case_def_of ``:expr``] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      mp_tac (Q.INST [`ce` |-> `cenv:compile_env`, `P` |-> `^intcall_typed`,
        `cfn` |-> `expr_child_callback ^intcall_size compile_expr`]
        (INST_TYPE [Type.alpha |-> ``:type``, Type.beta |-> ``:expr option``] word_kind_intcall_frame_eq)) >>
      simp_tac bool_ss [] >> impl_tac
      >- (conj_tac >- first_assum ACCEPT_TAC >> conj_tac
          >- (qx_gen_tac `arg` >> strip_tac >> intcall_child_tac `cenv`
              >- (conj_tac
                  >- (qpat_assum `!ce. acyclic_struct_metadata _ ==> _`
                        (qspec_then `cenv` mp_tac) >> simp[]) >>
                  disch_then (qx_choose_then `env` strip_assume_tac) >>
                  qexists_tac `env` >> simp[] >>
                  Cases_on `fid` >> fs[well_typed_expr_def] >>
                  metis_tac[exprSimSourceTheory.well_typed_exprs_member]) >>
              disch_then ACCEPT_TAC) >>
          qx_gen_tac `arg` >> strip_tac >>
          intcall_child_tac `cenv_without_defaults cenv (nsid_to_string fid)`
          >- (conj_tac
              >- (qpat_assum `!ce. acyclic_struct_metadata _ ==> _`
                    (qspec_then `cenv_without_defaults cenv (nsid_to_string fid)` mp_tac) >>
                  `acyclic_struct_metadata
                    (cenv_without_defaults cenv (nsid_to_string fid)).ce_struct_fields`
                    by simp[cenv_without_defaults_def] >> simp_tac bool_ss [ASSUME
                      ``acyclic_struct_metadata
                        (cenv_without_defaults cenv (nsid_to_string fid)).ce_struct_fields``]) >>
              disch_then (qx_choose_then `env` assume_tac) >>
              mp_tac (Q.INST [`ce` |-> `cenv`, `d` |-> `arg`] intcall_default_typed) >>
              simp_tac bool_ss [] >> impl_tac
              >- (conj_tac >> first_assum ACCEPT_TAC) >>
              disch_then ACCEPT_TAC) >>
          disch_then ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

fun aggregate_step_tac ctor =
  eq_sequence_tac call_step_bind_tac
    (FIRST [eq_plain_atoms, plain_eq_rule eq_step_wrap_ptr,
      plain_eq_rule eq_step_store_memory >> first_assum ACCEPT_TAC,
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_unwrap_plain),
      first_assum ACCEPT_TAC,
      qpat_assum `!e. MEM e _ ==> _`
        (qspec_then ctor (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [MEM]))])

Triviality eq_step_make_tuple:
  !es tys off.
    acyclic_struct_metadata ce.ce_struct_fields /\
    (!e. MEM e es ==> ^(eq_step ``:vyper_value``) Q P (\WK st. T)
       (cfn ce (expr_type e) e) (\r WK st. T)) ==>
    ^(eq_step ``:operand``) Q P (\WK st. T)
      (compile_make_tuple cfn ce es tys buf off) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> Induct >> rpt gen_tac >> strip_tac >>
  TRY (rename1 `compile_make_tuple cfn ce (head::es) tys buf off _` >> Cases_on `tys`) >>
  simp[compile_make_tuple_def, LET_THM, comp_ignore_bind_def] >>
  aggregate_step_tac `head` >>
  qpat_assum `!tys off. _ ==> _` (qspecl_then [`t`, `off + type_memory_bytes ce h`] mp_tac) >>
  simp[] >> impl_tac
  >- (rpt strip_tac >> qpat_assum `!e. MEM e (head::es) ==> _` (qspec_then `e` mp_tac) >>
      simp[]) >>
  disch_then ACCEPT_TAC
QED

Triviality eq_step_make_array_elems:
  !es idx.
    acyclic_struct_metadata ce.ce_struct_fields /\
    (!e. MEM e es ==> ^(eq_step ``:vyper_value``) Q P (\WK st. T)
       (cfn ce (expr_type e) e) (\r WK st. T)) ==>
    ^(eq_step ``:operand``) Q P (\WK st. T)
      (compile_make_array_elems cfn ce es elt sz has_length buf idx) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> Induct >> rpt gen_tac >> strip_tac >>
  TRY (rename1 `compile_make_array_elems cfn ce (head::es) _ _ _ _ _ _`) >>
  Cases_on `has_length` >> fs[compile_make_array_elems_def, LET_THM, comp_ignore_bind_def] >>
  aggregate_step_tac `head` >>
  qpat_assum `!idx. _ ==> _` (qspec_then `idx + 1` mp_tac) >>
  simp[] >> (impl_tac
  >- (rpt strip_tac >> qpat_assum `!e. e = head \/ MEM e es ==> _` (qspec_then `e` mp_tac) >>
      simp[]) >>
  disch_then ACCEPT_TAC)
QED

Triviality eq_step_struct_lit:
  !fs off.
    acyclic_struct_metadata ce.ce_struct_fields /\
    (!k e. MEM (k,e) fs ==> ^(eq_step ``:vyper_value``) Q P (\WK st. T)
       (cfn ce (expr_type e) e) (\r WK st. T)) ==>
    ^(eq_step ``:operand``) Q P (\WK st. T)
      (compile_struct_lit cfn ce ty fs buf off) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> Induct >> rpt gen_tac >> strip_tac >>
  TRY (rename1 `compile_struct_lit cfn ce ty (fld::fs) buf off _` >> PairCases_on `fld`) >>
  simp[compile_struct_lit_def, LET_THM, comp_ignore_bind_def] >>
  aggregate_step_tac `fld1`
  >~ [`cfn ce (expr_type fld1) fld1 _`]
  >- (qpat_assum `!k e. MEM (k,e) _ ==> _`
        (qspecl_then [`fld0`, `fld1`] mp_tac) >> simp[]) >>
  qmatch_goalsub_abbrev_tac `compile_struct_lit _ _ _ fs _ offset _` >>
  qpat_assum `!off. _ ==> _` (qspec_then `offset` mp_tac) >>
  simp[] >> impl_tac
  >- (rpt strip_tac >>
      qpat_assum `!k e. MEM (k,e) (_::fs) ==> _` (qspecl_then [`k`, `e`] mp_tac) >>
      simp[]) >>
  disch_then ACCEPT_TAC
QED

Triviality eq_step_make_array:
  acyclic_struct_metadata ce.ce_struct_fields /\
  (!e. MEM e es ==> ^(eq_step ``:vyper_value``) Q P (\WK st. T)
     (cfn ce (expr_type e) e) (\r WK st. T)) ==>
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_make_array cfn ce es elt sz has_length buf) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >> Cases_on `has_length` >>
  simp[compile_make_array_def, comp_ignore_bind_def] >>
  eq_sequence_tac call_step_bind_tac eq_plain_atoms >>
  plain_eq_rule eq_step_make_array_elems >> simp_tac bool_ss [] >> conj_tac >>
  first_assum ACCEPT_TAC
QED

Theorem word_kind_make_array_eq:
  ^child_ih cenv ^sbuiltin_size Q /\ acyclic_struct_metadata cenv.ce_struct_fields ==>
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty (MakeArray elt bd) args cs``
                    ``Builtin ann (MakeArray elt bd) args``)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  map_every (fn q => qabbrev_tac q) [`bi = MakeArray elt bd`, `P = ^sbuiltin_typed`] >>
  `!e. MEM e args ==> ^(eq_step ``:vyper_value``) Q P (\WK st. T)
      (expr_child_callback ^sbuiltin_size compile_expr cenv (expr_type e) e) (\r WK st. T)` by
    (qx_gen_tac `arg` >> strip_tac >>
     mp_tac (Q.INST [`e` |-> `arg:expr`, `ty` |-> `expr_type arg`] builtin_callback_eq) >>
     simp_tac bool_ss [] >> impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
     simp[Abbr `P`]) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
  mp_tac (Q.INST [`bi` |-> `MakeArray elt bd`] eq_step_builtin_body) >>
  simp_tac bool_ss [] >> impl_tac
  >- (qunabbrev_tac `bi` >>
      qpat_assum `Abbrev (P <=> _)` (fn th =>
        simp_tac bool_ss [GSYM (BETA_RULE (REWRITE_RULE [markerTheory.Abbrev_def] th))]) >>
      Cases_on `elt` >> simp[compile_builtin_dispatch_body_def, LET_THM] >>
      REWRITE_TAC [uncurry_comp_bind] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
      eq_sequence_tac call_step_bind_tac
        (FIRST [eq_plain_atoms, plain_eq_rule eq_step_wrap_ptr]) >>
      FIRST [plain_eq_rule eq_step_make_tuple, plain_eq_rule eq_step_make_array] >>
      simp_tac bool_ss [] >> conj_tac >>
      FIRST [first_assum ACCEPT_TAC,
        simp_tac (srw_ss()) [arithmeticTheory.ADD_COMM] >>
        first_assum (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [arithmeticTheory.ADD_COMM])]) >>
  disch_then mp_tac >> simp[Abbr `P`, Abbr `bi`]
QED

Triviality well_typed_named_member:
  !fields. well_typed_named_exprs env fields /\ MEM (name,e) fields ==> well_typed_expr env e
Proof
  Induct >> simp[] >> gen_tac >> PairCases_on `h` >> simp[well_typed_expr_def] >> metis_tac[]
QED

val struct_expr = ``StructLit ann name fields``
val struct_typed = ``?env. ^expr_typed env cenv ^struct_expr``
val struct_size = ``expr_size ^struct_expr + cenv_defaults_size cenv``

Theorem word_kind_struct_eq:
  ^child_ih cenv ^struct_size Q /\ acyclic_struct_metadata cenv.ce_struct_fields ==>
  ^child_claim cenv ty ^struct_expr cs vv cs' Q WK
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `!k e. MEM (k,e) fields ==> ^(eq_step ``:vyper_value``) Q ^struct_typed (\WK st. T)
      (expr_child_callback ^struct_size compile_expr cenv (expr_type e) e) (\r WK st. T)` by
    (rpt gen_tac >> strip_tac >>
     mp_tac (Q.INST [`ce` |-> `cenv:compile_env`, `P` |-> `^struct_typed`,
       `sz` |-> `^struct_size`, `ty` |-> `expr_type e`] eq_step_child_plain) >>
     simp_tac bool_ss [] >> impl_tac
     >- (conj_tac >- first_assum ACCEPT_TAC >>
         disch_then (qx_choose_then `env` strip_assume_tac) >>
         qexists_tac `env` >> simp[] >>
         fs[well_typed_expr_def] >> metis_tac[well_typed_named_member]) >>
     disch_then ACCEPT_TAC) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
  mp_tac (Q.INST [`e` |-> `^struct_expr`] eq_step_expression_clause) >>
  simp_tac bool_ss [expr_type_def] >> impl_tac
  >- (ONCE_REWRITE_TAC [cj 1 compile_expr_raw_def] >>
      simp_tac std_ss [compile_expr_body_def, expr_type_def, LET_THM, TypeBase.case_def_of ``:expr``] >>
      REWRITE_TAC [uncurry_comp_bind] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
      eq_sequence_tac call_step_bind_tac
        (FIRST [eq_plain_atoms, plain_eq_rule eq_step_struct_lit >>
          simp_tac bool_ss [] >> conj_tac >>
          FIRST [first_assum ACCEPT_TAC,
            simp_tac (srw_ss()) [arithmeticTheory.ADD_COMM] >>
            first_assum (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [arithmeticTheory.ADD_COMM])]]) >>
      rpt strip_tac >> gvs[] >> qexists_tac `WK` >> simp[] >> rpt strip_tac >> fs[]) >>
  disch_then ACCEPT_TAC
QED

Triviality eq_step_rawlog:
  (!e. MEM e args \/ MEM e (raw_log_topic_exprs (HD args)) ==>
    ^(eq_step ``:operand``) Q P (\WK st. T) (lower_value cfn ce (expr_type e) e) (\r WK st. T)) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (compile_call cfn ce ann ty RawLog args dflt) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  Cases_on `args` >> simp[compile_call_def, LET_THM] >>
  TRY (Cases_on `t` >> simp[]) >> TRY (Cases_on `t'` >> simp[]) >>
  TRY (Cases_on `expr_type h' = BaseT (BytesT (Fixed 32))` >> simp[]) >>
  REWRITE_TAC [uncurry_comp_bind] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  eq_sequence_tac call_step_bind_tac
    (FIRST [eq_plain_atoms,
      plain_eq_rule eq_step_multi_exprs >> simp_tac bool_ss [] >>
        qx_gen_tac `arg` >> strip_tac >> first_assum
          (fn th => mp_tac (Q.SPEC `arg` th) >> simp[] >> NO_TAC),
      (first_assum (qspec_then `h'` mp_tac) >>
        simp[] >> NO_TAC)]) >>
  rpt strip_tac >> gvs[] >> qexists_tac `WK` >> simp[] >> rpt strip_tac >> fs[]
QED

Triviality well_typed_rawlog_topic:
  well_typed_expr env topics /\ MEM e (raw_log_topic_exprs topics) ==> well_typed_expr env e
Proof
  Cases_on `topics` >> simp[raw_log_topic_exprs_def] >>
  rename1 `Builtin ann bi args` >> Cases_on `bi` >>
  simp[raw_log_topic_exprs_def, well_typed_expr_def] >>
  metis_tac[exprSimSourceTheory.well_typed_exprs_member]
QED

val rawlog_expr = ``Call ann RawLog args dflt``
val rawlog_typed = ``?env. ^expr_typed env cenv ^rawlog_expr``
val rawlog_size = ``expr_size ^rawlog_expr + cenv_defaults_size cenv``

Theorem word_kind_rawlog_eq:
  ^child_ih cenv ^rawlog_size Q ==>
  ^(dispatch_claim ``compile_expr cenv ty ^rawlog_expr cs`` rawlog_expr)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`e` |-> `^rawlog_expr`] eq_step_expression_clause) >>
  simp_tac bool_ss [expr_type_def] >> impl_tac
  >- (ONCE_REWRITE_TAC [cj 1 compile_expr_raw_def] >>
      simp_tac std_ss [compile_expr_body_def, expr_type_def, LET_THM, TypeBase.case_def_of ``:expr``] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      plain_eq_rule eq_step_rawlog >> simp_tac bool_ss [] >> qx_gen_tac `arg` >> strip_tac >>
      (plain_eq_rule eq_step_lower_plain >>
      mp_tac (Q.INST [`ce` |-> `cenv:compile_env`, `P` |-> `^rawlog_typed`,
        `sz` |-> `^rawlog_size`, `ty` |-> `expr_type arg`, `e` |-> `arg:expr`] eq_step_child_plain) >>
      simp_tac bool_ss [] >> impl_tac
      >- (conj_tac >- first_assum ACCEPT_TAC >>
          disch_then (qx_choose_then `env` strip_assume_tac) >>
          qexists_tac `env` >> simp_tac bool_ss [] >>
          rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
          qpat_x_assum `well_typed_expr _ (Call _ RawLog _ _)` mp_tac >>
          Cases_on `args` >> simp[well_typed_expr_def] >> strip_tac >>
          Cases_on `arg = h` >> fs[] >>
          FIRST [
            mp_tac (Q.SPECL [`t`, `env`, `arg`] exprSimSourceTheory.well_typed_exprs_member) >>
            simp[] >> NO_TAC,
            mp_tac (Q.INST [`topics` |-> `h`, `e` |-> `arg`, `env` |-> `env`]
              well_typed_rawlog_topic) >> simp[] >> NO_TAC]) >>
      disch_then ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED

Triviality eq_step_method_id_runtime:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_method_id_runtime t v fixed) (\r WK st. T)
Proof
  eq_keep_plain ``:operand`` >> simp[word_kind_keep_method_id] >>
  gen_tac >> irule (SIMP_RULE bool_ss [] suffix_without_eq) >> conj_tac
  >- suffix_opcode_tac [`ty` |-> `t:type`, `is_bytes4` |-> `fixed:bool`]
       ctorCallFreeMemoryTheory.outcomes_free_compile_method_id_runtime_suffix >>
  Cases_on `fixed` >>
  simp[builtinHashingTheory.compile_method_id_runtime_def, comp_ignore_bind_def] >>
  rpt (FIRST [irule ci_mono_bind, conj_tac, gen_tac,
    CHANGED_TAC (simp[ci_mono_emit_op, ci_mono_emit_void, ci_mono_comp_return,
      ci_mono_compile_alloc_buffer, ci_mono_compile_method_id_hash])])
QED

Triviality eq_step_literal:
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (compile_literal_vv ann lit) (\r WK st. T)
Proof
  eq_keep_plain ``:vyper_value`` >> conj_tac
  >- (gen_tac >> irule word_kind_keep_conseq >>
      qexistsl_tac [`K T`, `\vv st. vv_type vv = ann /\ !t u. vv <> StackValue t (Var u)`] >>
      simp[word_kind_keep_literal_vv]) >>
  gen_tac >> irule (SIMP_RULE bool_ss [] suffix_without_eq) >> conj_tac
  >- suffix_opcode_tac [`ty` |-> `ann:type`] outcomes_free_literal_vv_suffix >>
  mp_tac (Q.SPECL [`ce`, `ann`, `Literal ann lit`, `cs`] (cj 1 compile_expr_ci_mono)) >>
  simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def]
QED

Theorem word_kind_method_id_eq:
  ^child_ih cenv ^sbuiltin_size Q ==>
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty MethodId args cs``
                    ``Builtin ann MethodId args``)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  qabbrev_tac `bi = MethodId` >>
  `!ct. ^(eq_step ``:operand``) Q ^sbuiltin_typed (\WK st. T)
      (lower_value (expr_child_callback ^sbuiltin_size compile_expr) cenv ct (HD args))
      (\r WK st. T)` by
    (simp_tac bool_ss [] >> qx_gen_tac `ct` >> plain_eq_rule eq_step_lower_plain >>
     mp_tac (Q.INST [`e` |-> `HD args`, `ty` |-> `ct:type`] builtin_callback_eq) >>
     simp_tac bool_ss [] >> impl_tac
     >- (conj_tac >- first_assum ACCEPT_TAC >>
         Cases_on `args` >> simp[Abbr `bi`, well_typed_expr_def, well_typed_builtin_app_def]) >>
     disch_then ACCEPT_TAC) >>
  qunabbrev_tac `bi` >> RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
  mp_tac (Q.INST [`bi` |-> `MethodId`] eq_step_builtin_body) >>
  simp_tac bool_ss [] >> impl_tac
  >- (Cases_on `method_id_literal (HD args)` >>
      Cases_on `ann = BaseT (BytesT (Fixed 4))` >>
      fs[compile_builtin_dispatch_body_def, LET_THM, arithmeticTheory.ADD_COMM] >>
      eq_sequence_tac (FIRST [extcall_let_tac, eq_bind_plain_tac])
        (FIRST [plain_eq_rule eq_step_wrap_ptr, plain_eq_rule eq_step_wrap_stack,
          MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_method_id_runtime),
          MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_literal),
          first_assum (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [arithmeticTheory.ADD_COMM] o
            Q.SPEC `expr_type (HD args)`)]) >>
      rpt strip_tac >> gvs[] >> qexists_tac `WK` >> simp[] >> rpt strip_tac >> fs[]) >>
  disch_then ACCEPT_TAC
QED

Triviality eq_step_snapshot:
  acyclic_struct_metadata ce.ce_struct_fields ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (compile_snapshot_vv ce copy vv) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  Cases_on `copy` >> Cases_on `is_word_type (vv_type vv)` >>
  simp[compile_snapshot_vv_def, compile_materialize_vv_def, comp_ignore_bind_def] >>
  eq_sequence_tac call_step_bind_tac
    (FIRST [eq_plain_atoms, plain_eq_rule eq_step_store_memory >> first_assum ACCEPT_TAC,
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_unwrap_plain)]) >>
  rpt strip_tac >> gvs[comp_return_def] >> qexists_tac `WK` >> simp[] >> rpt strip_tac >> fs[]
QED

Triviality eq_step_subscript_atoms:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_mapping_subscript base_op key) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_tuple_subscript base_op off) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_array_subscript base_op idx dyn sc ws elem_sz signed
       (compile_ptr_load ctor imm loc)) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> rpt conj_tac
  >~ [`compile_tuple_subscript _ _ _`]
  >- (simp[compile_tuple_subscript_def] >> eq_plain_atoms) >>
  eq_keep_plain ``:operand`` >>
  simp[word_kind_keep_mapping, word_kind_keep_tuple, word_kind_keep_array,
       word_kind_keep_compile_ptr_load] >>
  gen_tac >> irule (SIMP_RULE bool_ss [] suffix_without_eq) >>
  simp[ci_mono_compile_mapping_subscript, ci_mono_compile_array_subscript,
       ci_mono_compile_ptr_load]
  >- suffix_opcode_tac [`b` |-> `base_op`, `k` |-> `key`]
       ctorCallFreeCallbacksTheory.outcomes_free_mapping_subscript_suffix >>
  mp_tac (Q.INST [`P` |-> `\op. op <> EQ`, `prefix_len` |-> `LENGTH (state_insts cs)`,
      `loader` |-> `compile_ptr_load ctor imm loc`, `b` |-> `base_op`, `i` |-> `idx`,
      `d` |-> `dyn`, `n` |-> `sc`, `sz` |-> `elem_sz`, `sg` |-> `signed`, `s` |-> `cs`]
      ctorCallFreeCallbacksTheory.outcomes_free_array_subscript_suffix) >>
    simp[state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL] >>
    simp[GSYM state_inst_suffix_def, ctorCallFreeValuesTheory.outcomes_free_ptr_load_suffix]
QED

Theorem word_kind_subscript_steps_eq:
  acyclic_struct_metadata ce.ce_struct_fields /\
  ^(eq_step ``:vyper_value``) Q P (\WK st. T) (cfn ce ty base_e) (\r WK st. T) /\
  (!ct. ^(eq_step ``:operand``) Q P (\WK st. T) (lower_value cfn ce ct idx) (\r WK st. T)) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (compile_subscript cfn ce ann ty base_e idx) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  Cases_on `place_type ce base_e` >> TRY (rename1 `place_type ce base_e = ValPT bt` >> Cases_on `bt`) >>
  simp[compile_subscript_def, lower_mapping_key_def, LET_THM] >>
  eq_sequence_tac call_step_bind_tac
    (FIRST [eq_plain_atoms, plain_eq_rule eq_step_snapshot >> first_assum ACCEPT_TAC,
      FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [])
        (Q.INST [`need` |-> `F`] word_kind_bytestring_hash_eq :: CONJUNCTS eq_step_subscript_atoms)),
      first_assum ACCEPT_TAC,
      first_assum (MATCH_ACCEPT_TAC o Q.SPEC `ty`),
      first_assum (MATCH_ACCEPT_TAC o Q.SPEC `expr_type idx`),
      BasicProvers.PURE_TOP_CASE_TAC >> simp[]]) >>
  rpt strip_tac >> gvs[comp_return_def] >> qexists_tac `WK` >> simp[] >> rpt strip_tac >> fs[]
QED

Theorem subscript_child_typing:
  (well_typed_expr env (Subscript ann base_e idx) \/
   (?vt. type_place_expr env (Subscript ann base_e idx) = SOME vt)) ==>
  (well_typed_expr env base_e \/ (?vt. type_place_expr env base_e = SOME vt)) /\
  well_typed_expr env idx
Proof
  simp[Once well_typed_expr_def] >>
  Cases_on `type_place_expr env base_e` >> Cases_on `well_typed_expr env idx` >>
  simp[well_typed_expr_def]
QED

val expr_or_place_typed = ``
  \env ce e. (well_typed_expr env e \/ (?vt. type_place_expr env e = SOME vt)) /\
    ^expr_env_ok env ce``

val subscript_expr = ``Subscript ann base_e idx``
val subscript_size = ``expr_size ^subscript_expr + cenv_defaults_size cenv``
val subscript_typed = ``?env. ^expr_or_place_typed env cenv ^subscript_expr``

val place_child_step = ``\Q ce sz ty child.
  ^(eq_step ``:vyper_value``) Q (?env. ^expr_or_place_typed env ce child) (\WK st. T)
    (expr_child_callback sz compile_expr ce ty child) (\r WK st. T)``

Triviality eq_step_guard_imp:
  ^eq_step_tm Q Pchild A m R /\ (P ==> Pchild) ==> ^eq_step_tm Q P A m R
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  first_x_assum (drule_all_then (qx_choose_then `Wout` strip_assume_tac)) >>
  qexists_tac `Wout` >> simp[] >> metis_tac[]
QED

fun subscript_child_tac child ct =
  mp_tac (Q.INST [`P` |-> `^subscript_typed`,
    `Pchild` |-> `?env. ^expr_or_place_typed env cenv ^child`,
    `A` |-> `\WK st. T`, `R` |-> `\r WK st. T`,
    `m` |-> `expr_child_callback ^subscript_size compile_expr cenv ^ct ^child`]
    (INST_TYPE [Type.alpha |-> ``:vyper_value``] eq_step_guard_imp)) >>
  simp_tac bool_ss [] >> impl_tac

fun subscript_child_env_tac fact =
  disch_then (qx_choose_then `env` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  qexists_tac `env` >> conj_tac
  >- (drule subscript_child_typing >> disch_then (fn th => simp_tac bool_ss [cj fact th])) >>
  first_assum ACCEPT_TAC

Theorem compile_expr_subscript_carry_eq:
  (!ct. ^place_child_step Q cenv ^subscript_size ct base_e) /\
  (!ct. ^place_child_step Q cenv ^subscript_size ct idx) /\
  acyclic_struct_metadata cenv.ce_struct_fields ==>
  ^(eq_step ``:vyper_value``) Q ^subscript_typed (\WK st. T)
    (compile_expr cenv ty ^subscript_expr) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  ONCE_REWRITE_TAC [cj 1 compile_expr_raw_def] >>
  simp_tac std_ss [compile_expr_body_def, expr_type_def, LET_THM, TypeBase.case_def_of ``:expr``] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  mp_tac (Q.INST [`ce` |-> `cenv:compile_env`, `P` |-> `^subscript_typed`,
      `cfn` |-> `expr_child_callback ^subscript_size compile_expr`] word_kind_subscript_steps_eq) >>
  simp_tac bool_ss [] >> impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >> conj_tac
      >- (subscript_child_tac ``base_e:expr`` ``ty:type``
          >- (conj_tac >- first_assum (MATCH_ACCEPT_TAC o Q.SPEC `ty`) >>
              subscript_child_env_tac 1) >>
          disch_then ACCEPT_TAC) >>
      qx_gen_tac `ct` >> plain_eq_rule eq_step_lower_plain >>
      subscript_child_tac ``idx:expr`` ``ct:type``
      >- (conj_tac >- first_assum (MATCH_ACCEPT_TAC o Q.SPEC `ct`) >>
          subscript_child_env_tac 2) >>
      disch_then ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Triviality eq_step_carry_reserved:
  ^eq_step_tm Q P (\WK st. T) m (\r WK st. T) ==>
  ^eq_step_tm Q P (\WK st. word_kind_reserved WK st xs) m
    (\r WK st. word_kind_reserved WK st xs)
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  first_x_assum (drule_all_then (qx_choose_then `Wout` strip_assume_tac)) >>
  qexists_tac `Wout` >> simp[] >>
  fs[word_kind_reserved_def, EVERY_MEM] >>
  metis_tac[word_kind_extension_reserved]
QED

Triviality eq_step_assign_reserved:
  ^(eq_step ``:unit``) Q P (\WK st. word_kind_reserved WK st [v])
    (emit_inst ASSIGN [op] [v]) (\r WK st. word_kind_reserved WK st [v])
Proof
  irule eq_step_preserve_no_variable_eq >> conj_tac
  >- (gen_tac >> irule every_state_insts_emit_inst >> simp[EVERY_MEM, mk_inst_def]) >>
  simp[word_kind_reserved_def,
       SIMP_RULE (srw_ss()) [combinTheory.K_DEF] word_kind_step_assign_reserved]
QED

Triviality eq_step_bind_reserved_var:
  (!v. ^(eq_step Type.alpha) Q P (\WK st. word_kind_reserved WK st [v]) (f v) R) ==>
  ^(eq_step Type.alpha) Q P (\WK st. T) (comp_bind fresh_var f) R
Proof
  simp_tac bool_ss [] >> strip_tac >>
  eq_bind_tac (``:string``,Type.alpha) `\WK st. T`
    `\v WK st. word_kind_reserved WK st [v]` `R`
    (plain_eq_rule (INST_TYPE [Type.alpha |-> ``:string``] eq_step_preserve_no_variable_eq) >>
     conj_tac
     >- simp[word_kind_reserved_def,
          SIMP_RULE (srw_ss()) [combinTheory.K_DEF] word_kind_step_fresh] >>
     gen_tac >> irule every_state_insts_fresh_var >> simp[EVERY_MEM])
    (first_assum ACCEPT_TAC)
QED

fun eq_reserved_bind inputs output =
  FIRST (map (fn input => plain_eq_rule
    (Q.INST [`A` |-> `\WK st. word_kind_reserved WK st xs`, `R` |-> `\r WK st. T`]
      (INST_TYPE [Type.alpha |-> input, Type.beta |-> output] eq_step_bind_plain))) inputs)

val ifexp_bind_tac = eq_reserved_bind
  [``:string``,``:unit``,``:operand``,``:vyper_value``] ``:vyper_value`` >> conj_tac

val ifexp_atoms = FIRST [
  MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_assign_reserved),
  FIRST (map (fn ty => plain_eq_rule (INST_TYPE [Type.alpha |-> ty] eq_step_carry_reserved))
    [``:unit``,``:string``,``:operand``,``:vyper_value``]) >>
    FIRST [eq_plain_atoms, first_assum ACCEPT_TAC],
  MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
    (Q.INST [`A` |-> `\WK st. word_kind_reserved WK st xs`, `R` |-> `\r WK st. T`]
      (INST_TYPE [Type.alpha |-> ``:vyper_value``] eq_step_return)))]

Triviality ifexp_word_steps_eq:
  is_word_type ann /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (lower_value cfn ce (BaseT BoolT) cond_e)
    (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (lower_value cfn ce ty then_e) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (lower_value cfn ce ty else_e) (\r WK st. T) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (compile_expr_body cfn bfn tfn ce ty (IfExp ann cond_e then_e else_e)) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `compile_expr_body cfn bfn tfn ce ty (IfExp ann cond_e then_e else_e) =
    do co <- lower_value cfn ce (BaseT BoolT) cond_e;
       v <- fresh_var;
       tl <- fresh_label "then";
       el <- fresh_label "else";
       xl <- fresh_label "exit";
       _ <- emit_inst JNZ [co; Label tl; Label el] [];
       _ <- new_block tl;
       a <- lower_value cfn ce ty then_e;
       _ <- emit_inst ASSIGN [a] [v];
       _ <- emit_inst JMP [Label xl] [];
       _ <- new_block el;
       b <- lower_value cfn ce ty else_e;
       _ <- emit_inst ASSIGN [b] [v];
       _ <- emit_inst JMP [Label xl] [];
       _ <- new_block xl;
       comp_return (StackValue ann (Var v))
    od` by
    (simp[FUN_EQ_THM, compile_expr_body_def, expr_type_def, compile_ifexp_arm_def,
       ifexp_arm_refs_def, pad_refs_def, merge_else_edge_def, lower_value_def,
       comp_bind_def, comp_return_def, LET_THM] >>
     gen_tac >> rpt (pairarg_tac >> gvs[comp_bind_def, comp_return_def])) >>
  pop_assum SUBST1_TAC >>
  call_step_bind_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> BETA_TAC >> plain_eq_rule (Q.INST [`R` |-> `\r WK st. T`]
    (INST_TYPE [Type.alpha |-> ``:vyper_value``] eq_step_bind_reserved_var)) >>
  eq_sequence_tac ifexp_bind_tac ifexp_atoms
QED

Triviality eq_step_ifexp_arm:
  acyclic_struct_metadata ce.ce_struct_fields ==>
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_ifexp_arm ce ann aty vv) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  simp[compile_ifexp_arm_def, comp_ignore_bind_def] >>
  eq_sequence_tac call_step_bind_tac
    (FIRST [eq_plain_atoms, plain_eq_rule eq_step_store_memory >> first_assum ACCEPT_TAC,
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_unwrap_plain)])
QED

Triviality eq_step_merge_edges:
  ^(eq_step ``:string option list``) Q P (\WK st. word_kind_reserved WK st [v])
    (merge_else_edge refs1 refs2)
    (\vs WK st. word_kind_reserved WK st (MAP THE (FILTER IS_SOME vs))) /\
  ^(eq_step ``:unit``) Q P
    (\WK st. word_kind_reserved WK st (MAP THE (FILTER IS_SOME vs)))
    (merge_then_edge vs refs)
    (\r WK st. word_kind_reserved WK st (MAP THE (FILTER IS_SOME vs)))
Proof
  conj_tac >> irule eq_step_preserve_no_variable_eq >>
  conj_tac
  >~ [`word_kind_step _ _ (merge_else_edge _ _) _`]
  >- simp[word_kind_reserved_def, SIMP_RULE (srw_ss()) [word_kind_reserved_def] word_kind_step_merge_else]
  >~ [`word_kind_step _ _ (merge_then_edge _ _) _`]
  >- simp[SIMP_RULE (srw_ss()) [combinTheory.K_DEF] word_kind_step_merge_then] >>
  gen_tac >> BETA_TAC >> irule (SIMP_RULE (srw_ss()) [] suffix_without_eq) >>
  simp[ci_mono_merge_else_edge, ci_mono_merge_then_edge] >>
  (FIRST [
    mp_tac (Q.INST [`P` |-> `\op. op <> EQ`, `prefix_len` |-> `LENGTH (state_insts cs)`]
      ctorCallFreeCallbacksTheory.opcode_every_merge_else_edge_suffix) >>
    simp[] >> disch_then (qspecl_then [`refs1`, `refs2`, `cs`] mp_tac) >>
    simp[state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL] >> NO_TAC,
    mp_tac (Q.INST [`P` |-> `\op. op <> EQ`, `prefix_len` |-> `LENGTH (state_insts cs)`]
      ctorCallFreeCallbacksTheory.opcode_every_merge_then_edge_suffix) >>
    simp[] >> disch_then (qspecl_then [`vs`, `refs`, `cs`] mp_tac) >>
    simp[state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]])
QED

Triviality eq_step_bind_merge_edge:
  (!vs. ^(eq_step ``:vyper_value``) Q P
     (\WK st. word_kind_reserved WK st (MAP THE (FILTER IS_SOME vs))) (f vs) (\r WK st. T)) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. word_kind_reserved WK st [v])
    (comp_bind (merge_else_edge refs1 refs2) f) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  eq_bind_tac (``:string option list``,``:vyper_value``)
    `\WK st. word_kind_reserved WK st [v]`
    `\vs WK st. word_kind_reserved WK st (MAP THE (FILTER IS_SOME vs))` `\r WK st. T`
    (MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (cj 1 eq_step_merge_edges)))
    (simp_tac bool_ss [] >> first_assum ACCEPT_TAC)
QED

Triviality ifexp_nonword_steps_eq:
  ~is_word_type ann /\ acyclic_struct_metadata ce.ce_struct_fields /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (lower_value cfn ce (BaseT BoolT) cond_e)
    (\r WK st. T) /\
  ^(eq_step ``:vyper_value``) Q P (\WK st. T) (cfn ce ty then_e) (\r WK st. T) /\
  ^(eq_step ``:vyper_value``) Q P (\WK st. T) (cfn ce ty else_e) (\r WK st. T) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (compile_expr_body cfn bfn tfn ce ty (IfExp ann cond_e then_e else_e)) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `compile_expr_body cfn bfn tfn ce ty (IfExp ann cond_e then_e else_e) =
    do co <- lower_value cfn ce (BaseT BoolT) cond_e;
       v <- fresh_var;
       tl <- fresh_label "then";
       el <- fresh_label "else";
       xl <- fresh_label "exit";
       _ <- emit_inst JNZ [co; Label tl; Label el] [];
       _ <- new_block tl;
       tv <- cfn ce ty then_e;
       a <- compile_ifexp_arm ce ann (lowered_value_type ce then_e) tv;
       _ <- emit_inst ASSIGN [a] [v];
       ml <- fresh_label "then_merge";
       _ <- emit_inst JMP [Label ml] [];
       _ <- new_block el;
       ev <- cfn ce ty else_e;
       b <- compile_ifexp_arm ce ann (lowered_value_type ce else_e) ev;
       _ <- emit_inst ASSIGN [b] [v];
       let tr = ifexp_arm_refs ce ann (lowered_value_type ce then_e) tv in
       let er = ifexp_arm_refs ce ann (lowered_value_type ce else_e) ev in
       let n = MAX (LENGTH tr) (LENGTH er) in
       do vs <- merge_else_edge (pad_refs (Lit 0w) n tr) (pad_refs (Lit 0w) n er);
          _ <- emit_inst JMP [Label xl] [];
          _ <- new_block ml;
          _ <- merge_then_edge vs (pad_refs (Lit 0w) n tr);
          _ <- emit_void JMP [Label xl];
          _ <- new_block xl;
          comp_return (LocatedValue ann ((mk_ptr (Var v) LocMemory) with
            ptr_refs := merged_refs (pad_refs (Lit 0w) n tr) vs))
       od
    od` by
    (simp[FUN_EQ_THM, compile_expr_body_def, expr_type_def, comp_bind_def, comp_return_def,
          comp_ignore_bind_def, LET_THM] >>
     gen_tac >> rpt (pairarg_tac >> gvs[comp_bind_def, comp_ignore_bind_def, comp_return_def])) >>
  pop_assum SUBST1_TAC >>
  call_step_bind_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> BETA_TAC >> plain_eq_rule (Q.INST [`R` |-> `\r WK st. T`]
    (INST_TYPE [Type.alpha |-> ``:vyper_value``] eq_step_bind_reserved_var)) >>
  simp[LET_THM] >>
  eq_sequence_tac (FIRST [plain_eq_rule eq_step_bind_merge_edge, ifexp_bind_tac])
    (FIRST [MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (cj 2 eq_step_merge_edges)),
      plain_eq_rule (INST_TYPE [Type.alpha |-> ``:operand``] eq_step_carry_reserved) >>
        plain_eq_rule eq_step_ifexp_arm >> first_assum ACCEPT_TAC,
      ifexp_atoms])
QED

val ifexp_expr = ``IfExp ann cond_e then_e else_e``
val ifexp_size = ``expr_size ^ifexp_expr + cenv_defaults_size cenv``
val ifexp_typed = ``?env. ^expr_or_place_typed env cenv ^ifexp_expr``

Triviality ifexp_child_step:
  ^place_child_step Q cenv ^ifexp_size ct e /\ MEM e [cond_e; then_e; else_e] ==>
  ^(eq_step ``:vyper_value``) Q ^ifexp_typed (\WK st. T)
    (expr_child_callback ^ifexp_size compile_expr cenv ct e) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`P` |-> `^ifexp_typed`,
    `Pchild` |-> `?env. ^expr_or_place_typed env cenv e`,
    `A` |-> `\WK st. T`, `R` |-> `\r WK st. T`,
    `m` |-> `expr_child_callback ^ifexp_size compile_expr cenv ct e`]
    (INST_TYPE [Type.alpha |-> ``:vyper_value``] eq_step_guard_imp)) >>
  simp_tac bool_ss [] >> impl_tac >-
   (conj_tac >- first_assum ACCEPT_TAC >>
    disch_then (qx_choose_then `env` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
    `type_place_expr env ^ifexp_expr = NONE` by simp[Once well_typed_expr_def] >>
    qexists_tac `env` >> conj_tac
    >- (disj1_tac >> qpat_x_assum `well_typed_expr _ _ \/ _` mp_tac >>
        simp[Once well_typed_expr_def] >> fs[MEM] >> metis_tac[]) >>
    first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem compile_expr_ifexp_carry_eq:
  (!ct e. MEM e [cond_e; then_e; else_e] ==> ^place_child_step Q cenv ^ifexp_size ct e) /\
  acyclic_struct_metadata cenv.ce_struct_fields ==>
  ^(eq_step ``:vyper_value``) Q ^ifexp_typed (\WK st. T)
    (compile_expr cenv ty ^ifexp_expr) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `!ct e. MEM e [cond_e; then_e; else_e] ==>
     ^(eq_step ``:vyper_value``) Q ^ifexp_typed (\WK st. T)
       (expr_child_callback ^ifexp_size compile_expr cenv ct e) (\r WK st. T)` by
    (rpt gen_tac >> strip_tac >>
     mp_tac ifexp_child_step >> simp_tac bool_ss [] >>
     impl_tac
     >- (conj_tac >- (first_assum (MATCH_MP_TAC o Q.SPECL [`ct`, `e`]) >>
          first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  ONCE_REWRITE_TAC [cj 1 compile_expr_raw_def] >>
  (Cases_on `is_word_type ann` THENL
    [plain_eq_rule ifexp_word_steps_eq, plain_eq_rule ifexp_nonword_steps_eq]) >>
  simp_tac bool_ss [] >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, plain_eq_rule eq_step_lower_plain, ALL_TAC] >>
  qpat_assum `!ct e. MEM e _ ==> _` (fn th =>
    MAP_EVERY (fn args => mp_tac (SIMP_RULE bool_ss [MEM] (Q.SPECL args th)))
      [[`BaseT BoolT`, `cond_e`], [`ty`, `then_e`], [`ty`, `else_e`]]) >>
  simp[arithmeticTheory.ADD_COMM]
QED

Triviality create_result_no_variable_eq:
  EVERY (^no_variable_eq old) (state_insts st) ==>
  EVERY (^no_variable_eq old) (state_insts (SND (compile_check_create_result v rof st)))
Proof
  Cases_on `rof` >> simp[builtinCreateTheory.compile_check_create_result_def, compile_alloc_buffer_def] >>
  no_variable_eq_tac >> simp[EVERY_MEM, comp_return_def, mk_inst_def]
QED

Triviality create_snapshot_no_variable_eq:
  !st. EVERY (^no_variable_eq old) (state_insts st) ==>
    EVERY (^no_variable_eq old) (state_insts (SND (compile_create_snapshot ce vv bt st)))
Proof
  Cases_on `vv_location vv` >>
  TRY (rename1 `vv_location vv = SOME loc` >> Cases_on `loc`) >>
  simp[compile_create_snapshot_def, LET_THM, compile_copy_memory_dynamic_def,
       compile_slot_to_memory_def, compile_alloc_buffer_def, comp_ignore_bind_def] >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind, ho_match_mp_tac every_state_insts_ignore_bind,
    ho_match_mp_tac every_state_insts_emit_op, ho_match_mp_tac every_state_insts_emit_void,
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [] imm_copy_no_variable_eq),
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [] literal_copy_no_variable_eq),
    conj_tac, gen_tac, strip_tac, first_assum ACCEPT_TAC,
    CHANGED_TAC (simp[comp_return_def, mk_inst_def])]) >> fs[EVERY_MEM, mk_inst_def]
QED

Triviality eq_step_create_atoms:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_create_snapshot ce vv bt) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_create_proxy_buf target) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_create_blueprint_check lit target off) (\r WK st. T) /\
  ^(eq_step ``:unit``) Q P (\WK st. T)
    (compile_copy_memory_dynamic dst src n) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> rpt conj_tac
  >~ [`compile_create_snapshot _ _ _ _`]
  >- (eq_keep_plain ``:operand`` >> simp[word_kind_keep_create_snapshot] >>
      gen_tac >> irule (SIMP_RULE (srw_ss()) [] create_snapshot_no_variable_eq) >> simp[EVERY_MEM]) >>
  FIRST [eq_keep_plain ``:operand``, eq_keep_plain ``:unit``] >>
  simp[word_kind_keep_create_proxy, word_kind_keep_blueprint_check, word_kind_keep_copy_dynamic] >>
  simp[builtinCreateTheory.compile_create_proxy_buf_def, builtinCreateTheory.compile_create_blueprint_check_def,
       compile_copy_memory_dynamic_def, compile_alloc_buffer_def] >>
  gen_tac >> no_variable_eq_tac >> simp[EVERY_MEM, comp_return_def, mk_inst_def]
QED

Triviality create_emit_no_variable_eq:
  (!st. EVERY (^no_variable_eq old) (state_insts st) ==>
    EVERY (^no_variable_eq old) (state_insts (SND (compile_create_dispatch dst sz v salt rof st)))) /\
  (!st. EVERY (^no_variable_eq old) (state_insts st) ==>
    EVERY (^no_variable_eq old) (state_insts (SND (compile_create_copy target v salt rof st)))) /\
  (!st. EVERY (^no_variable_eq old) (state_insts st) ==>
    EVERY (^no_variable_eq old)
      (state_insts (SND (compile_create_blueprint_append target v salt off sz dst n rof st))))
Proof
  rpt conj_tac >>
  Cases_on `salt` >> Cases_on `n = Lit 0w` >>
  simp[builtinCreateTheory.compile_create_dispatch_def, builtinCreateTheory.compile_create_copy_def,
       builtinCreateTheory.compile_create_blueprint_append_def, LET_THM,
       compile_alloc_dynamic_def, compile_copy_memory_dynamic_def, comp_ignore_bind_def] >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind,
    ho_match_mp_tac every_state_insts_emit_op, ho_match_mp_tac every_state_insts_emit_void,
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [] create_result_no_variable_eq),
    conj_tac, gen_tac, strip_tac, first_assum ACCEPT_TAC,
    CHANGED_TAC (simp[comp_return_def, mk_inst_def]), IF_CASES_TAC]) >>
  fs[EVERY_MEM, mk_inst_def]
QED

Triviality eq_step_create_emit:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_create_dispatch dst sz v salt rof) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_create_copy target v salt rof) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_create_blueprint_append target v salt off sz dst n rof) (\r WK st. T)
Proof
  rpt conj_tac >> irule eq_step_preserve_no_variable_eq >>
  conj_tac
  >~ [`word_kind_step _ _ (compile_create_dispatch _ _ _ _ _) _`]
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (Q.INST [`P` |-> `F`] word_kind_step_create_dispatch))
  >~ [`word_kind_step _ _ (compile_create_copy _ _ _ _) _`]
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (Q.INST [`P` |-> `F`] word_kind_step_create_copy))
  >~ [`word_kind_step _ _ (compile_create_blueprint_append _ _ _ _ _ _ _ _) _`]
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (Q.INST [`P` |-> `F`] word_kind_step_blueprint_append)) >>
  gen_tac >> BETA_TAC >> FIRST (map (irule o SIMP_RULE (srw_ss()) [])
    (CONJUNCTS create_emit_no_variable_eq)) >> simp[EVERY_MEM]
QED

val create_step_types = [``:operand option``, ``:operand # operand``, ``:vyper_value list``] @ call_step_types
val create_sequence_tac = eq_sequence_tac
  (FIRST (map (eq_plain_bind create_step_types) create_step_types) >> conj_tac)
val create_atoms_tac = FIRST [eq_plain_atoms,
  FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [])
    (eq_step_abi_encode_values :: eq_step_unwrap_plain ::
      CONJUNCTS eq_step_create_atoms @ CONJUNCTS eq_step_create_emit)),
  FIRST (map (fn ty => MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
    (Q.INST [`A` |-> `\WK st. T`, `R` |-> `\r WK st. T`]
      (INST_TYPE [Type.alpha |-> ty] eq_step_return)))) create_step_types)]

val expr_arg_step = ``\Q P cfn (ce:compile_env) e.
  ^(eq_step ``:vyper_value``) Q P (\WK st. T) (cfn ce (expr_type e) e) (\r WK st. T)``

Triviality eq_step_create_salt:
  (!e. salt = SOME e ==> ^expr_arg_step Q P cfn ce e) ==>
  ^(eq_step ``:operand option``) Q P (\WK st. T)
    (compile_create_salt cfn ce salt) (\r WK st. T)
Proof
  Cases_on `salt` >> simp[compile_create_salt_def] >> strip_tac >>
  create_sequence_tac (FIRST [create_atoms_tac, plain_eq_rule eq_step_lower_plain >> first_assum ACCEPT_TAC])
QED

Triviality eq_step_create_ctor_args:
  !es. acyclic_struct_metadata ce.ce_struct_fields /\
    (!e. MEM e es ==> ^expr_arg_step Q P cfn ce e) ==>
    ^(eq_step ``:vyper_value list``) Q P (\WK st. T)
      (compile_create_ctor_args cfn ce es) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> Induct
  >- (simp[compile_create_ctor_args_def] >> strip_tac >> create_atoms_tac) >>
  simp[compile_create_ctor_args_def] >> strip_tac >> strip_tac >>
  create_sequence_tac (FIRST [create_atoms_tac, plain_eq_rule eq_step_snapshot >> first_assum ACCEPT_TAC,
    first_assum (MATCH_ACCEPT_TAC o SIMP_RULE bool_ss [] o Q.SPEC `h:expr`),
    first_assum (fn th => MATCH_MP_TAC th >> conj_tac >- first_assum ACCEPT_TAC >>
      gen_tac >> strip_tac >> first_assum (MATCH_MP_TAC o Q.SPEC `e:expr`) >> simp[])])
QED

Triviality eq_step_create_blueprint_args:
  acyclic_struct_metadata ce.ce_struct_fields /\
  (!e. MEM e es ==> ^expr_arg_step Q P cfn ce e) ==>
  ^(eq_step ``:operand # operand``) Q P (\WK st. T)
    (compile_create_blueprint_args cfn ce raw later es) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  Cases_on `raw` >> Cases_on `es` >> simp[compile_create_blueprint_args_def, LET_THM, comp_ignore_bind_def] >>
  TRY (qpat_assum `!e. MEM e (h::t) ==> _` (K (Cases_on `t`)) >> simp[]) >>
  create_sequence_tac (FIRST [create_atoms_tac, plain_eq_rule eq_step_snapshot >> first_assum ACCEPT_TAC,
    plain_eq_rule eq_step_create_ctor_args >> conj_tac >> first_assum ACCEPT_TAC,
    first_assum (MATCH_MP_TAC o Q.SPEC `h:expr`) >> simp[]])
QED

Triviality eq_step_raw_create:
  acyclic_struct_metadata ce.ce_struct_fields /\
  ^expr_arg_step Q P cfn ce bytecode /\ ^expr_arg_step Q P cfn ce value /\
  (!e. MEM e es ==> ^expr_arg_step Q P cfn ce e) /\
  (!e. salt = SOME e ==> ^expr_arg_step Q P cfn ce e) ==>
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_raw_create cfn ce bytecode value es salt rof) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >> Cases_on `es = []` >>
  simp[compile_raw_create_def, LET_THM, comp_ignore_bind_def] >>
  create_sequence_tac (FIRST [create_atoms_tac, first_assum ACCEPT_TAC,
    plain_eq_rule eq_step_lower_plain >> first_assum ACCEPT_TAC,
    plain_eq_rule eq_step_create_salt >> first_assum ACCEPT_TAC,
    plain_eq_rule eq_step_create_ctor_args >> conj_tac >> first_assum ACCEPT_TAC])
QED

Triviality eq_step_create_offset:
  ^expr_arg_step Q P cfn ce e ==>
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (case offset_e of Literal _ (IntL i) => comp_return (Lit (i2w i))
                    | _ => lower_value cfn ce (expr_type e) e) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >> Cases_on `offset_e` >>
  simp[] >> FIRST [create_atoms_tac, plain_eq_rule eq_step_lower_plain >> first_assum ACCEPT_TAC,
    BasicProvers.PURE_TOP_CASE_TAC >> simp[] >>
    FIRST [create_atoms_tac, plain_eq_rule eq_step_lower_plain >> first_assum ACCEPT_TAC]]
QED

Theorem word_kind_create_steps_eq:
  acyclic_struct_metadata ce.ce_struct_fields /\
  (!e. MEM e args ==> ^expr_arg_step Q P cfn ce e) ==>
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_create_call cfn ce ck has_salt rof args) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  namedCases_on `args` ["", "target remaining"] >>
  simp[compile_create_call_def, comp_ignore_bind_def] >>
  TRY (namedCases_on `remaining` ["", "value rest"] >> simp[compile_create_call_def, comp_ignore_bind_def]) >>
  TRY (Cases_on `ck` >> Cases_on `has_salt` >> namedCases_on `rest` ["", "head rest_tail"]) >>
  simp[compile_create_call_def, LET_THM, comp_ignore_bind_def, pairTheory.ELIM_UNCURRY] >>
  TRY (qmatch_goalsub_abbrev_tac `(if SUC (LENGTH rest_tail) < 2 then invalid_path else valid_path) _ = _` >>
       Cases_on `rest_tail` >> fs[Abbr `invalid_path`, Abbr `valid_path`]) >>
  create_sequence_tac (FIRST [create_atoms_tac,
    plain_eq_rule eq_step_raw_create, plain_eq_rule eq_step_create_blueprint_args,
    plain_eq_rule eq_step_create_salt, plain_eq_rule eq_step_create_offset,
    plain_eq_rule eq_step_lower_plain]) >>
  rpt conj_tac >>
  TRY (fn (asl,g) => if is_forall g andalso type_of (fst (dest_forall g)) = ``:expr``
    then qx_gen_tac `e` (asl,g) else NO_TAC (asl,g)) >>
  TRY DISCH_TAC >>
  FIRST [first_assum ACCEPT_TAC,
    qmatch_goalsub_abbrev_tac `cfn ce (expr_type child) child _ = _` >>
    first_assum (MATCH_MP_TAC o Q.SPEC `child:expr`) >>
    fs[Abbr `child`] >>
    FIRST [drule rich_listTheory.MEM_FRONT >> simp[],
      qpat_x_assum `LAST _ = _` (SUBST_ALL_TAC o SYM) >>
      mp_tac (ISPECL [``head:expr``, ``rest_tail:expr list``] rich_listTheory.MEM_LAST) >> simp[]]]
QED

val create_expr = ``Call ann (CreateTarget ck hs rof other) args dflt``
val create_size = ``expr_size ^create_expr + cenv_defaults_size cenv``
val create_typed = ``?env. ^expr_or_place_typed env cenv ^create_expr``

Theorem compile_expr_create_carry_eq:
  (!e. MEM e args ==> ^place_child_step Q cenv ^create_size (expr_type e) e) /\
  acyclic_struct_metadata cenv.ce_struct_fields ==>
  ^(eq_step ``:vyper_value``) Q ^create_typed (\WK st. T)
    (compile_expr cenv ty ^create_expr) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  ONCE_REWRITE_TAC [cj 1 compile_expr_raw_def] >>
  simp_tac std_ss [compile_expr_body_def, expr_type_def, LET_THM, TypeBase.case_def_of ``:expr``] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  simp_tac std_ss [compile_call_def] >>
  plain_eq_rule eq_step_wrap_stack >>
  mp_tac (Q.INST [`ce` |-> `cenv:compile_env`, `P` |-> `^create_typed`,
    `cfn` |-> `expr_child_callback ^create_size compile_expr`, `has_salt` |-> `hs`] word_kind_create_steps_eq) >>
  simp_tac bool_ss [] >> impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      qx_gen_tac `e` >> strip_tac >>
      mp_tac (Q.INST [`P` |-> `^create_typed`,
        `Pchild` |-> `?env. ^expr_or_place_typed env cenv e`,
        `A` |-> `\WK st. T`, `R` |-> `\r WK st. T`,
        `m` |-> `expr_child_callback ^create_size compile_expr cenv (expr_type e) e`]
        (INST_TYPE [Type.alpha |-> ``:vyper_value``] eq_step_guard_imp)) >>
      simp_tac bool_ss [] >> impl_tac
      >- (conj_tac
          >- (first_assum (MATCH_MP_TAC o Q.SPEC `e:expr`) >> first_assum ACCEPT_TAC) >>
          disch_then (qx_choose_then `env` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
          `type_place_expr env ^create_expr = NONE` by simp[Once well_typed_expr_def] >>
          qexists_tac `env` >> conj_tac
          >- (disj1_tac >> qpat_x_assum `well_typed_expr _ _ \/ _` mp_tac >>
              simp[Once well_typed_expr_def] >>
              metis_tac[exprSimSourceTheory.well_typed_exprs_member]) >>
          first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Triviality eq_step_bool_chain_ops:
  !es:expr list. (!e. MEM e es ==> ^(eq_step ``:operand``) Q P (\WK st. T)
    (lower_value cfn ce (BaseT BoolT) e) (\r WK st. T)) ==>
  ^(eq_step ``:unit``) Q P (\WK st. word_kind_reserved WK st [result])
    (compile_bool_chain_ops cfn ce is_and result exit es)
    (\r WK st. word_kind_reserved WK st [result])
Proof
  simp_tac bool_ss [] >> Induct
  >- (simp[compile_bool_chain_ops_def, comp_return_def] >> rpt strip_tac >> qexists_tac `WK` >> simp[] >> rpt strip_tac >> fs[]) >>
  strip_tac >> Cases_on `es` >> Cases_on `is_and` >>
  simp[Once compile_bool_chain_ops_def, comp_ignore_bind_def] >> strip_tac >>
  eq_sequence_tac
    (FIRST (map (fn ty => plain_eq_rule (Q.INST
      [`A` |-> `\WK st. word_kind_reserved WK st [result]`,
       `R` |-> `\r WK st. word_kind_reserved WK st [result]`]
      (INST_TYPE [Type.alpha |-> ty, Type.beta |-> ``:unit``] eq_step_bind_plain)))
      [``:unit``, ``:string``, ``:operand``, ``:string # string``]) >> conj_tac)
    (FIRST [ifexp_atoms,
      plain_eq_rule (INST_TYPE [Type.alpha |-> ``:operand``] eq_step_carry_reserved) >>
        first_assum (MATCH_ACCEPT_TAC o SIMP_RULE bool_ss [] o Q.SPEC `h:expr`),
      plain_eq_rule (INST_TYPE [Type.alpha |-> ``:string # string``] eq_step_carry_reserved) >>
        eq_sequence_tac (FIRST (map (eq_plain_bind [``:string``]) [``:string # string``]) >> conj_tac)
          (FIRST [eq_plain_atoms, MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
            (Q.INST [`A` |-> `\WK st. T`, `R` |-> `\r WK st. T`]
              (INST_TYPE [Type.alpha |-> ``:string # string``] eq_step_return)))])]) >>
  first_assum MATCH_MP_TAC >> gen_tac >> strip_tac >>
  first_assum (MATCH_MP_TAC o Q.SPEC `e:expr`) >> fs[]
QED

Triviality bool_chain_steps_eq:
  (!e. MEM e (bool_chain_operands b (n - 1) (HD args)) ==>
    ^(eq_step ``:operand``) Q P (\WK st. T) (lower_value cfn ce (BaseT BoolT) e) (\r WK st. T)) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (compile_builtin_dispatch_body cfn ce ann ty (BoolChain b n) args) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `compile_builtin_dispatch_body cfn ce ann ty (BoolChain b n) args =
    do result <- fresh_var;
       exit <- fresh_label "bool_exit";
       _ <- compile_bool_chain_ops cfn ce b result exit (bool_chain_operands b (n - 1) (HD args));
       _ <- new_block exit;
       comp_return (StackValue ann (Var result))
    od` by
    (simp[FUN_EQ_THM, compile_builtin_dispatch_body_def, LET_THM, comp_bind_def, comp_return_def] >>
     gen_tac >> rpt (pairarg_tac >> gvs[])) >>
  pop_assum SUBST1_TAC >>
  plain_eq_rule (Q.INST [`R` |-> `\r WK st. T`]
    (INST_TYPE [Type.alpha |-> ``:vyper_value``] eq_step_bind_reserved_var)) >>
  eq_sequence_tac ifexp_bind_tac (FIRST [ifexp_atoms,
    plain_eq_rule eq_step_bool_chain_ops >> first_assum ACCEPT_TAC])
QED

val chain_expr = ``Builtin ann (BoolChain b n) args``
val chain_typed = ``?env. ^expr_typed env cenv ^chain_expr``

Theorem word_kind_bool_chain_eq:
  ^child_ih cenv ^sbuiltin_size Q ==>
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty (BoolChain b n) args cs`` chain_expr)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`bi` |-> `BoolChain b n`] eq_step_builtin_body) >>
  simp_tac bool_ss [] >> impl_tac
  >- (plain_eq_rule bool_chain_steps_eq >> qx_gen_tac `e` >> strip_tac >>
      plain_eq_rule eq_step_lower_plain >>
      mp_tac (Q.INST [`ce` |-> `cenv:compile_env`, `sz` |-> `^sbuiltin_size`,
          `ty` |-> `BaseT BoolT`, `P` |-> `^chain_typed`] eq_step_child_plain) >>
      simp_tac bool_ss [] >> impl_tac
      >- (conj_tac >- first_assum ACCEPT_TAC >>
          disch_then (qx_choose_then `env` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
          qexists_tac `env` >> conj_tac
          >- (qpat_x_assum `well_typed_expr env ^chain_expr` mp_tac >>
              Cases_on `args` >> simp[well_typed_expr_def, well_typed_builtin_app_def] >>
              strip_tac >> gvs[] >>
              mp_tac (Q.INST [`is_and` |-> `b`, `env` |-> `env`] word_kind_bool_chain_typed) >>
              disch_then (qspecl_then [`n - 1`, `h:expr`] mp_tac) >>
              simp[is_word_type_def, EVERY_MEM] >> strip_tac >>
              first_x_assum drule >> simp[]) >>
          first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

val target_ptr_ty = ``:operand # data_location option # place_ty option``
val target_ref_ty = ``: (operand # data_location option # place_ty option) #
  (operand # operand # data_location) list``
val target_step_types = [target_ptr_ty, target_ref_ty] @ call_step_types

Triviality eq_step_target_reference:
  !bt. (!e. MEM e (target_indices bt) ==> ^expr_arg_step Q P cfn ce e) ==>
  ^(eq_step target_ref_ty) Q P (\WK st. T) (compile_target_reference cfn ce bt) (\r WK st. T)
Proof
  simp_tac bool_ss [] >>
  ho_match_mp_tac targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
  simp[compile_target_reference_def, supportedExprsTheory.target_indices_def, MEM_APPEND, LET_THM] >>
  rpt conj_tac >>
  rpt (fn (asl,g) => if is_forall g andalso type_of (fst (dest_forall g)) <> ``:compile_state``
    then gen_tac (asl,g) else NO_TAC (asl,g)) >>
  TRY (DISCH_THEN ASSUME_TAC >> DISCH_THEN ASSUME_TAC) >>
  eq_sequence_tac (FIRST (map (eq_plain_bind target_step_types) target_step_types) >> conj_tac)
    (FIRST [eq_plain_atoms,
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`need` |-> `F`] word_kind_bytestring_hash_eq)),
      FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) []) (CONJUNCTS eq_step_subscript_atoms)),
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
        (Q.INST [`A` |-> `\WK st. T`, `R` |-> `\r WK st. T`]
          (INST_TYPE [Type.alpha |-> target_ref_ty] eq_step_return))),
      CHANGED_TAC (simp[lower_mapping_key_def]),
      plain_eq_rule eq_step_lower_plain >>
        first_assum (MATCH_ACCEPT_TAC o SIMP_RULE bool_ss [] o Q.SPEC `e:expr`),
      BasicProvers.PURE_TOP_CASE_TAC >> simp[]]) >>
  first_assum MATCH_MP_TAC >> qx_gen_tac `arg` >> strip_tac >>
  first_assum (MATCH_MP_TAC o Q.SPEC `arg:expr`) >> simp[]
QED

Theorem eq_step_pop_atoms:
  ((!e. MEM e (target_indices bt) ==> ^expr_arg_step Q P cfn ce e) ==>
    ^(eq_step target_ptr_ty) Q P (\WK st. T) (compile_get_target_ptr cfn ce bt) (\r WK st. T)) /\
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_dynarray_pop base_op ws es ctor imm loc) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> conj_tac
  >- (strip_tac >> simp[compile_get_target_ptr_def] >>
      eq_plain_bind [target_ref_ty] target_ptr_ty >> conj_tac
      >- (plain_eq_rule eq_step_target_reference >> first_assum ACCEPT_TAC) >>
      gen_tac >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
        (Q.INST [`A` |-> `\WK st. T`, `R` |-> `\r WK st. T`]
          (INST_TYPE [Type.alpha |-> target_ptr_ty] eq_step_return)))) >>
  eq_keep_plain ``:operand`` >> simp[word_kind_keep_pop] >>
  gen_tac >> irule (SIMP_RULE (srw_ss()) [] suffix_without_eq) >>
  simp[ci_mono_compile_dynarray_pop] >>
  suffix_opcode_tac [`b` |-> `base_op`, `sz` |-> `es`] outcomes_free_dynarray_pop
QED

Theorem pop_target_indices_typed:
  well_typed_expr env (Pop ann bt) /\ MEM e (target_indices bt) ==> well_typed_expr env e
Proof
  `!bt. IS_SOME (type_place_target env bt) ==>
    !e. MEM e (target_indices bt) ==> well_typed_expr env e` suffices_by
    (simp[Once well_typed_expr_def, optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
  ho_match_mp_tac targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
  simp[optionTheory.IS_SOME_EXISTS, supportedExprsTheory.target_indices_def, MEM_APPEND,
       vyperTypeEnvTheory.type_place_target_AttributeTarget,
       vyperTypeEnvTheory.type_place_target_SubscriptTarget] >> metis_tac[]
QED

val pop_expr = ``Pop ann bt``
val pop_size = ``expr_size ^pop_expr + cenv_defaults_size cenv``

Theorem compile_expr_pop_carry_eq:
  (!e. MEM e (target_indices bt) ==> ^expr_arg_step Q (?env. ^expr_typed env cenv ^pop_expr)
    (expr_child_callback ^pop_size compile_expr) cenv e) ==>
  ^(eq_step ``:vyper_value``) Q (?env. ^expr_typed env cenv ^pop_expr) (\WK st. T)
    (compile_expr cenv ty ^pop_expr) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  ONCE_REWRITE_TAC [cj 1 compile_expr_raw_def] >>
  simp_tac std_ss [compile_expr_body_def, expr_type_def, LET_THM,
    TypeBase.case_def_of ``:expr``, uncurry_comp_bind] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  eq_sequence_tac (FIRST (map (eq_plain_bind target_step_types) target_step_types) >> conj_tac)
    (FIRST [plain_eq_rule (cj 1 eq_step_pop_atoms) >> first_assum ACCEPT_TAC,
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (cj 2 eq_step_pop_atoms))]) >>
  rpt strip_tac >> gvs[] >> qexists_tac `WK` >> simp[] >> rpt strip_tac >> fs[]
QED

val raw_call_types = [``:operand # operand``, ``:string``] @ extcall_types
val raw_bind_tac = FIRST (map (eq_plain_bind raw_call_types) raw_call_types) >> conj_tac
val raw_atoms_tac = FIRST [eq_plain_atoms, FIRST (map eq_plain_return raw_call_types)]

Triviality eq_step_raw_call_atoms:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_raw_call_finish addr data len gas value ct mx rof outv outp) (\r WK st. T) /\
  ^(eq_step ``:operand # operand``) Q P (\WK st. T)
    (compile_raw_call_outbuf mx) (\r WK st. T) /\
  ^(eq_step ``:operand # operand``) Q P (\WK st. T)
    compile_msg_data_to_memory (\r WK st. T)
Proof
  simp_tac bool_ss [] >> rpt conj_tac
  >~ [`compile_raw_call_finish _ _ _ _ _ _ _ _ _ _ _`]
  >- (Cases_on `ct` >> Cases_on `rof` >> Cases_on `mx > 0` >>
      simp[builtinSystemTheory.compile_raw_call_finish_def, builtinSimpleTheory.compile_select_def,
           LET_THM, comp_ignore_bind_def] >> eq_sequence_tac raw_bind_tac raw_atoms_tac) >>
  simp[builtinSystemTheory.compile_raw_call_outbuf_def, builtinSystemTheory.compile_msg_data_to_memory_def,
       compile_alloc_dynamic_def, LET_THM, comp_ignore_bind_def] >>
  eq_sequence_tac raw_bind_tac raw_atoms_tac
QED

Triviality eq_step_raw_gas_let:
  (!v. ^(eq_step ``:vyper_value``) Q P (\WK st. T) (tail_action v) (\r WK st. T)) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (\st. UNCURRY tail_action (case gas of SOME g => (g,st) | NONE => emit_op GAS [] st))
    (\r WK st. T)
Proof
  simp_tac bool_ss [] >> disch_tac >>
  mp_tac (Q.INST
    [`A` |-> `\WK st. T`, `R` |-> `\r WK st. T`, `f` |-> `tail_action:operand -> vyper_value compiler`, `m` |-> `\st. case gas of SOME g => (g,st) | NONE => emit_op GAS [] st`]
    (INST_TYPE [Type.alpha |-> ``:operand``, Type.beta |-> ``:vyper_value``]
      eq_step_bind_plain)) >>
  simp_tac (srw_ss()) [comp_bind_def, LET_THM, pairTheory.UNCURRY] >> impl_tac
  >- (conj_tac >- MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_call_gas) >>
      first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

val raw_call_tac =
  eq_sequence_tac (FIRST [extcall_triple_tac, extcall_let_tac, raw_bind_tac])
    (FIRST [eq_plain_atoms,
      plain_eq_rule eq_step_raw_gas_let,
      FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [])
        (eq_step_unwrap_plain :: eq_step_call_gas :: CONJUNCTS eq_step_raw_call_atoms)),
      plain_eq_rule (INST_TYPE [Type.alpha |-> ``:operand``, Type.beta |-> ``:vyper_value``]
        eq_step_uncurry_plain),
      plain_eq_rule eq_step_ext_call_kwargs >> qx_gen_tac `arg` >> qx_gen_tac `arg_ty` >>
        strip_tac >> first_assum (MATCH_MP_TAC o Q.SPECL [`arg:expr`, `arg_ty:type`]) >> fs[],
      first_assum (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.SPEC `h`),
      first_assum (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.SPEC `h'`),
      CHANGED_TAC (simp[uncurry_comp_bind])])

Theorem word_kind_compile_raw_call_eq:
  (!e ct. MEM e args ==> ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (cfn ce ct e) (\r WK st. T)) /\
  (target = RawCallTarget rcf \/ target = RawCallCalldataTarget rcf) ==>
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (compile_call cfn ce ann ty target args dflt) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  gvs[] >> Cases_on `args` >> simp[compile_call_def, LET_THM] >>
  TRY (qpat_assum `!e ct. MEM e (h::t) ==> _` (K (Cases_on `t`)) >> simp[]) >>
  simp[lower_value_def] >>
  raw_call_tac >> TRY (Cases_on `rcf.rcf_max_outsize = 0` >> simp[]) >>
  rpt strip_tac >> TRY pairarg_tac >> gvs[] >>
  qexists_tac `WK` >> simp[] >> rpt strip_tac >> fs[]
QED

val raw_expr = ``Call ann target args dflt``
val raw_size = ``expr_size ^raw_expr + cenv_defaults_size cenv``

Theorem compile_expr_raw_call_carry_eq:
  ^child_ih cenv ^raw_size Q /\ (target = RawCallTarget rcf \/ target = RawCallCalldataTarget rcf) ==>
  ^(dispatch_claim ``compile_expr cenv ty ^raw_expr cs`` raw_expr)
Proof
  simp_tac bool_ss [] >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  mp_tac (Q.INST [`e` |-> `^raw_expr`] eq_step_expression_clause) >>
  simp_tac bool_ss [expr_type_def] >> impl_tac
  >- (ONCE_REWRITE_TAC [cj 1 compile_expr_raw_def] >>
      simp_tac std_ss [compile_expr_body_def, expr_type_def, LET_THM, TypeBase.case_def_of ``:expr``] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      mp_tac (Q.INST [`cfn` |-> `expr_child_callback ^raw_size compile_expr`, `ce` |-> `cenv:compile_env`,
          `P` |-> `?env. ^expr_typed env cenv ^raw_expr`]
        (INST_TYPE [Type.alpha |-> ``:type``, Type.beta |-> ``:expr option``] word_kind_compile_raw_call_eq)) >>
      simp_tac bool_ss [] >> impl_tac
      >- (conj_tac >- (qx_gen_tac `e` >> qx_gen_tac `ct` >> strip_tac >>
            mp_tac (Q.INST [`ce` |-> `cenv:compile_env`, `sz` |-> `^raw_size`,
              `ty` |-> `ct:type`, `P` |-> `?env. ^expr_typed env cenv ^raw_expr`] eq_step_child_plain) >>
            simp_tac bool_ss [] >> impl_tac
            >- (conj_tac >- first_assum ACCEPT_TAC >>
                disch_then (qx_choose_then `env` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
                qexists_tac `env` >> conj_tac
                >- (qpat_x_assum `target = _ \/ _` strip_assume_tac >>
                    gvs[well_typed_expr_def] >>
                    metis_tac[exprSimSourceTheory.well_typed_exprs_member]) >>
                first_assum ACCEPT_TAC) >>
            disch_then ACCEPT_TAC) >>
          first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

val type_builtin_expr = ``TypeBuiltin ann tb ret_ty args``
val type_builtin_typed = ``?env. ^expr_typed env cenv ^type_builtin_expr``

Triviality type_builtin_callback_eq:
  ^child_ih cenv ^sbuiltin_size Q /\ (^type_builtin_typed ==> MEM e args) ==>
  ^(eq_step ``:vyper_value``) Q ^type_builtin_typed (\WK st. T)
    (expr_child_callback ^sbuiltin_size compile_expr cenv ty e) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`ce` |-> `cenv:compile_env`, `sz` |-> `^sbuiltin_size`,
    `P` |-> `^type_builtin_typed`] eq_step_child_plain) >>
  simp_tac bool_ss [] >> impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      disch_then (fn th => assume_tac th >> strip_assume_tac th) >>
      `MEM e args` by (first_x_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC) >>
      qexists_tac `env` >> simp[] >> rpt conj_tac >>
      FIRST [first_assum ACCEPT_TAC,
        qpat_x_assum `well_typed_expr _ (TypeBuiltin _ _ _ _)` mp_tac >>
        simp[well_typed_expr_def] >> strip_tac >>
        metis_tac[exprSimSourceTheory.well_typed_exprs_member]]) >>
  disch_then ACCEPT_TAC
QED

Triviality eq_step_type_builtin_body:
  ^(eq_step ``:vyper_value``) Q ^type_builtin_typed (\WK st. T)
    (compile_type_builtin_dispatch_body (expr_child_callback ^sbuiltin_size compile_expr)
       cenv ann ty tb ret_ty args) (\r WK st. T) ==>
  ^(dispatch_claim ``compile_type_builtin_dispatch cenv ann ty tb ret_ty args cs``
                     type_builtin_expr)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`e` |-> `^type_builtin_expr`,
                  `m` |-> `compile_type_builtin_dispatch cenv ann ty tb ret_ty args`]
          eq_step_expression_clause) >>
  simp_tac bool_ss [exprSimHypsTheory.compile_expr_type_builtin_dispatch, expr_type_def] >>
  impl_tac
  >- (ONCE_REWRITE_TAC [cj 3 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
      simp_tac bool_ss [] >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Triviality eq_step_bytestring_src:
  ^(eq_step ``:operand # operand``) Q P (\WK st. T) (compile_bytestring_src src) (\r WK st. T)
Proof
  simp[builtinBytesTheory.compile_bytestring_src_def] >>
  eq_sequence_tac raw_bind_tac raw_atoms_tac
QED

Triviality eq_step_extract32_load:
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_extract32_load len data off) (\r WK st. T)
Proof
  simp[builtinBytesTheory.compile_extract32_load_def,
       builtinBytesTheory.compile_assert_slice_bounds_def, comp_ignore_bind_def] >> eq_abi_tac
QED

Triviality eq_step_extract32_clamp:
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_clamp_basetype raw ret_ty) (\r WK st. T)
Proof
  Cases_on `ret_ty` >> simp[compile_clamp_basetype_def] >>
  TRY (qmatch_goalsub_rename_tac `compile_clamp_basetype raw (BaseT bt)` >>
       Cases_on `bt` >> simp[compile_clamp_basetype_def]) >>
  TRY (qmatch_goalsub_rename_tac `compile_clamp_basetype raw (BaseT (BytesT b))` >>
       Cases_on `b` >> simp[compile_clamp_basetype_def]) >>
  simp[comp_ignore_bind_def] >> eq_sequence_tac eq_bind_plain_tac
    (FIRST [eq_plain_atoms, MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_checked_clamp)])
QED

Theorem compile_type_builtin_extract32_carry_eq:
  ^child_ih cenv ^sbuiltin_size Q ==>
  ^(dispatch_claim ``compile_type_builtin_dispatch cenv ann ty Extract32 ret_ty args cs``
                     ``TypeBuiltin ann Extract32 ret_ty args``)
Proof
  simp_tac bool_ss [] >> strip_tac >> plain_eq_rule eq_step_type_builtin_body >>
  simp[compile_type_builtin_dispatch_body_def, LET_THM, uncurry_comp_bind] >>
  eq_sequence_tac raw_bind_tac (FIRST [raw_atoms_tac, plain_eq_rule eq_step_wrap_stack,
    MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_bytestring_src),
    MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_extract32_load),
    MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_extract32_clamp)]) >>
  plain_eq_rule eq_step_lower_plain >>
  ONCE_REWRITE_TAC [Q.SPECL [`cenv_defaults_size cenv`, `list_size expr_size args`] arithmeticTheory.ADD_COMM] >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`tb` |-> `Extract32`] type_builtin_callback_eq)) >>
  (conj_tac >- first_assum ACCEPT_TAC >>
    rpt strip_tac >> qpat_x_assum `well_typed_expr _ (TypeBuiltin _ _ _ _)` mp_tac >>
    simp[well_typed_expr_def, well_typed_type_builtin_args_def] >>
    Cases_on `args` >> simp[] >> Cases_on `t` >> simp[])
QED

Triviality eq_step_slice_tails:
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_slice_code off n sz) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_slice_extcode addr off n sz) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_slice_data len data off n sz) (\r WK st. T)
Proof
  simp[builtinBytesTheory.compile_slice_code_def, builtinBytesTheory.compile_slice_extcode_def,
       builtinBytesTheory.compile_slice_data_def, builtinBytesTheory.compile_slice_out_buf_def,
       builtinBytesTheory.compile_assert_slice_bounds_def, comp_ignore_bind_def] >>
  rpt conj_tac >> eq_sequence_tac raw_bind_tac raw_atoms_tac
QED

Triviality extcode_address_typed:
  is_extcode src /\ well_typed_expr env src ==> well_typed_expr env (extcode_addr_expr src)
Proof
  Cases_on `src` >> simp[is_extcode_def] >>
  rename1 `is_extcode (Builtin ann bi args)` >> Cases_on `bi` >> simp[is_extcode_def] >>
  rename1 `is_extcode (Builtin ann (Acc item) args)` >> Cases_on `item` >>
  simp[is_extcode_def] >> Cases_on `args` >> simp[is_extcode_def] >>
  Cases_on `t` >> simp[is_extcode_def, extcode_addr_expr_def, well_typed_expr_def]
QED

val slice_typed = ``?env. ^expr_typed env cenv (Builtin ann (Slice n) args)``

Triviality eq_step_slice_addr:
  ^child_ih cenv ^sbuiltin_size Q /\ is_extcode (HD args) ==>
  ^(eq_step ``:vyper_value``) Q ^slice_typed (\WK st. T)
    (expr_child_callback ^sbuiltin_size compile_expr cenv ty (extcode_addr_expr (HD args)))
    (\r WK st. T)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  mp_tac (Q.INST [`ce` |-> `cenv:compile_env`, `sz` |-> `^sbuiltin_size`,
    `P` |-> `^slice_typed`, `e` |-> `extcode_addr_expr (HD args)`] eq_step_child_plain) >>
  simp_tac bool_ss [] >> impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      disch_then (qx_choose_then `env` strip_assume_tac) >>
      qexists_tac `env` >> simp[] >> rpt conj_tac >>
      FIRST [first_assum ACCEPT_TAC, irule extcode_address_typed >> simp[] >>
        qpat_x_assum `well_typed_expr _ (Builtin _ _ _)` mp_tac >>
        Cases_on `args` >> simp[well_typed_expr_def, well_typed_builtin_app_def]]) >>
  disch_then ACCEPT_TAC
QED

Theorem compile_builtin_slice_carry_eq:
  ^child_ih cenv ^sbuiltin_size Q ==>
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty (Slice n) args cs``
                     ``Builtin ann (Slice n) args``)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`bi` |-> `Slice n`] eq_step_builtin_body)) >>
  Cases_on `is_self_code (HD args)` >> Cases_on `is_extcode (HD args)` >>
  Cases_on `is_bytestring_type (expr_type (HD args))` >>
  simp[compile_builtin_dispatch_body_def, LET_THM, uncurry_comp_bind] >>
  eq_sequence_tac raw_bind_tac (FIRST [raw_atoms_tac, plain_eq_rule eq_step_wrap_ptr,
    FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [])
      (eq_step_bytestring_src :: CONJUNCTS eq_step_slice_tails))]) >>
  plain_eq_rule eq_step_lower_plain >>
  ONCE_REWRITE_TAC [Q.SPECL [`cenv_defaults_size cenv`, `list_size expr_size args`] arithmeticTheory.ADD_COMM] >>
  FIRST [MATCH_MP_TAC (SIMP_RULE bool_ss [] eq_step_slice_addr) >> conj_tac >> first_assum ACCEPT_TAC,
    MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`bi` |-> `Slice n`] builtin_callback_eq)) >>
    conj_tac >- first_assum ACCEPT_TAC >>
    rpt strip_tac >> qpat_x_assum `well_typed_expr _ (Builtin _ _ _)` mp_tac >>
    simp[well_typed_expr_def, well_typed_builtin_app_def] >>
    Cases_on `args` >> simp[] >> Cases_on `t` >> simp[] >>
    qmatch_goalsub_rename_tac `MEM (HD tail) tail` >> Cases_on `tail` >> simp[]]
QED

Triviality eq_step_concat_args:
  !es infos.
    (!e ct. MEM e es ==> ^(eq_step ``:vyper_value``) Q P (\WK st. T)
      (cfn ce ct e) (\r WK st. T)) ==>
    ^(eq_step ``:unit``) Q P (\WK st. T) (compile_concat cfn ce es dst infos off) (\r WK st. T)
Proof
  Induct >> simp[compile_concat_def] >- eq_plain_return ``:unit`` >>
  gen_tac >> Cases_on `infos` >> simp[compile_concat_def] >> strip_tac
  >- eq_plain_return ``:unit`` >>
  qmatch_goalsub_rename_tac `compile_concat cfn ce (_::_) dst (info::rest) off` >>
  PairCases_on `info` >> simp[compile_concat_def, comp_ignore_bind_def] >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
  eq_sequence_tac eq_bind_plain_tac (FIRST [eq_plain_atoms,
    plain_eq_rule eq_step_lower_plain >>
      first_assum (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o Q.SPEC `h:expr`)]) >>
  first_assum MATCH_MP_TAC >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`e:expr`, `ct:type`] mp_tac) >> simp[]
QED

Theorem compile_builtin_concat_carry_eq:
  ^child_ih cenv ^sbuiltin_size Q ==>
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty (Concat n) args cs``
                    ``Builtin ann (Concat n) args``)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`bi` |-> `Concat n`] eq_step_builtin_body)) >>
  simp[compile_builtin_dispatch_body_def, LET_THM, uncurry_comp_bind] >>
  eq_sequence_tac raw_bind_tac raw_atoms_tac
  >~ [`compile_concat _ _ _ _ _ _ _`]
  >- (plain_eq_rule eq_step_concat_args >> rpt gen_tac >> disch_tac >>
      ONCE_REWRITE_TAC [Q.SPECL [`cenv_defaults_size cenv`, `list_size expr_size args`]
        arithmeticTheory.ADD_COMM] >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`bi` |-> `Concat n`] builtin_callback_eq)) >>
      conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  rpt strip_tac >> gvs[] >> qexists_tac `WK` >> simp[] >> rpt strip_tac >> fs[]
QED

Triviality eq_step_abi_encode_payload:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_abi_encode_payload ce single vals tys dst) (\r WK st. T)
Proof
  Cases_on `single` >> simp[compile_abi_encode_payload_def, comp_ignore_bind_def] >>
  eq_extcall_tac [eq_step_abi_encode_values, eq_step_unwrap_plain, eq_step_abi_encode_to_buf]
QED

Triviality eq_step_lower_abi_encode:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (lower_abi_encode mid maxlen (compile_abi_encode_payload ce single vals tys)) (\r WK st. T)
Proof
  Cases_on `mid` >> simp[builtinAbiTheory.lower_abi_encode_def, LET_THM, comp_ignore_bind_def] >>
  eq_extcall_tac [eq_step_abi_encode_payload]
QED

Theorem compile_type_builtin_abiencode_carry_eq:
  ^child_ih cenv ^sbuiltin_size Q ==>
  ^(dispatch_claim ``compile_type_builtin_dispatch cenv ann ty (AbiEncode ens mid) ret_ty args cs``
                    ``TypeBuiltin ann (AbiEncode ens mid) ret_ty args``)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`tb` |-> `AbiEncode ens mid`] eq_step_type_builtin_body)) >>
  simp[compile_type_builtin_dispatch_body_def, LET_THM, uncurry_comp_bind, compile_abi_encode_args_def] >>
  eq_sequence_tac raw_bind_tac (FIRST [plain_eq_rule eq_step_wrap_ptr,
    MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_lower_abi_encode)]) >>
  plain_eq_rule eq_step_ext_call_args >> rpt gen_tac >> disch_tac >>
  ONCE_REWRITE_TAC [Q.SPECL [`cenv_defaults_size cenv`, `list_size expr_size args`] arithmeticTheory.ADD_COMM] >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`tb` |-> `AbiEncode ens mid`] type_builtin_callback_eq)) >>
  conj_tac >- first_assum ACCEPT_TAC >> simp[]
QED

Triviality eq_step_hash_shift_atoms:
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_keccak256_word w) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_keccak256_bytesm w m) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_keccak256_bytes w) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_sha256_word w) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_sha256_bytesm w m) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_sha256_bytes w) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_ecrecover w a b d) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_shift w a sg sa) (\r WK st. T)
Proof
  Cases_on `sg` >> Cases_on `sa` >>
  simp[builtinHashingTheory.compile_keccak256_word_def,
       builtinHashingTheory.compile_keccak256_bytesm_def,
       builtinHashingTheory.compile_keccak256_bytes_def,
       builtinHashingTheory.compile_sha256_word_def,
       builtinHashingTheory.compile_sha256_bytesm_def,
       builtinHashingTheory.compile_sha256_bytes_def,
       builtinMiscTheory.compile_ecrecover_def, builtinMathTheory.compile_shift_def,
       builtinSimpleTheory.compile_select_def, comp_ignore_bind_def] >>
  rpt conj_tac >> eq_abi_tac
QED

fun indexed_builtin_callback_tac builtin =
  ONCE_REWRITE_TAC [Q.SPECL [`cenv_defaults_size cenv`, `list_size expr_size args`] arithmeticTheory.ADD_COMM] >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`bi` |-> builtin] builtin_callback_eq)) >>
  (conj_tac >- first_assum ACCEPT_TAC >>
   rpt strip_tac >> qpat_x_assum `well_typed_expr _ (Builtin _ _ _)` mp_tac >>
   simp[well_typed_expr_def, well_typed_builtin_app_def] >> strip_tac >>
   FIRST [irule listTheory.EL_MEM >> simp[],
     Cases_on `args` >> fs[]])

val hash_shift_tail_tac =
  eq_sequence_tac raw_bind_tac (FIRST [plain_eq_rule eq_step_wrap_stack,
    FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) []) (CONJUNCTS eq_step_hash_shift_atoms)),
    BasicProvers.PURE_TOP_CASE_TAC >> simp[]])

fun split_builtin_cases th =
  if is_disj (concl th) then DISJ_CASES_THEN split_builtin_cases th else SUBST1_TAC th

Theorem compile_builtin_hash_shift_carry_eq:
  ^child_ih cenv ^sbuiltin_size Q /\ MEM bi [Keccak256;Sha256;ECRecover;Shift] ==>
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty bi args cs``
                    ``Builtin ann bi args``)
Proof
  simp_tac bool_ss [MEM] >>
  (disch_then (CONJUNCTS_THEN2 assume_tac split_builtin_cases) >| map (fn bi_term =>
    MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`bi` |-> bi_term] eq_step_builtin_body)) >>
    simp[compile_builtin_dispatch_body_def, LET_THM, uncurry_comp_bind] >>
    hash_shift_tail_tac >>
    plain_eq_rule eq_step_lower_plain >> indexed_builtin_callback_tac bi_term)
    [`Keccak256`, `Sha256`, `ECRecover`, `Shift`])
QED

Triviality eq_step_ecpoint_atoms:
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_ecadd_points a b) (\r WK st. T) /\
  ^(eq_step ``:operand``) Q P (\WK st. T) (compile_ecmul_point a b) (\r WK st. T)
Proof
  simp[builtinMiscTheory.compile_ecadd_points_def, builtinMiscTheory.compile_ecmul_point_def,
       comp_ignore_bind_def] >> conj_tac >> eq_abi_tac
QED

Theorem compile_builtin_ecpoint_carry_eq:
  ^child_ih cenv ^sbuiltin_size Q /\ MEM bi [ECAdd;ECMul] ==>
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty bi args cs``
                    ``Builtin ann bi args``)
Proof
  simp_tac bool_ss [MEM] >>
  (disch_then (CONJUNCTS_THEN2 assume_tac split_builtin_cases) >| map (fn bi_term =>
    MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`bi` |-> bi_term] eq_step_builtin_body)) >>
    simp[compile_builtin_dispatch_body_def, LET_THM, uncurry_comp_bind] >>
    eq_sequence_tac raw_bind_tac (FIRST [plain_eq_rule eq_step_wrap_stack,
      FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [])
        (eq_step_unwrap_plain :: CONJUNCTS eq_step_ecpoint_atoms))]) >>
    TRY (plain_eq_rule eq_step_lower_plain) >> indexed_builtin_callback_tac bi_term)
    [`ECAdd`, `ECMul`])
QED

Triviality eq_step_invalid_expr_call:
  ^(eq_step ``:vyper_value``) Q P (\WK st. T) (invalid_expr_call e) (\r WK st. T)
Proof
  simp[invalid_expr_call_def, LET_THM, comp_ignore_bind_def, uncurry_comp_bind] >>
  eq_sequence_tac raw_bind_tac raw_atoms_tac >>
  rpt strip_tac >> gvs[] >> qexists_tac `WK` >> simp[] >> rpt strip_tac >> fs[]
QED

Triviality eq_step_top_level_name_place:
  ^(eq_step ``:vyper_value``) Q P (\WK st. T)
    (compile_expr cenv ty (TopLevelName ann ns)) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> ONCE_REWRITE_TAC [cj 1 compile_expr_raw_def] >>
  simp_tac std_ss [compile_expr_body_def, expr_type_def, LET_THM, uncurry_comp_bind, TypeBase.case_def_of ``:expr``] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  eq_sequence_tac raw_bind_tac (FIRST [raw_atoms_tac,
    BasicProvers.PURE_TOP_CASE_TAC >> simp[]]) >>
  rpt strip_tac >> TRY pairarg_tac >> gvs[] >> qexists_tac `WK` >> simp[] >>
  rpt strip_tac >> fs[]
QED

Triviality eq_step_value_only_child:
  ^child_ih cenv sz Q /\ ((?env. ^expr_or_place_typed env cenv e) ==> ?env. ^expr_typed env cenv e) ==>
  ^place_child_step Q cenv sz ty e
Proof
  simp_tac bool_ss [] >> MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (Q.INST
    [`ce` |-> `cenv:compile_env`, `P` |-> `?env. ^expr_or_place_typed env cenv e`]
    eq_step_child_plain))
QED

fun place_subscript_ih_tac child =
  qx_gen_tac `ct` >>
  qpat_assum `!y. expr_size y < expr_size (Subscript _ _ _) ==> _`
    (qspec_then child mp_tac) >>
  impl_tac >- simp[expr_size_def] >>
  disch_then (qspecl_then [`^subscript_size`, `ct:type`] mp_tac) >>
  impl_tac
  >- (conj_tac >- (rpt gen_tac >> strip_tac >> first_assum MATCH_MP_TAC >> decide_tac) >>
      first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC

Theorem eq_step_place_child_from_ih:
  !e sz ty.
    ^child_ih cenv sz Q /\ acyclic_struct_metadata cenv.ce_struct_fields ==>
    ^place_child_step Q cenv sz ty e
Proof
  gen_tac >> measureInduct_on `expr_size e` >> rpt gen_tac >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >> simp_tac bool_ss [] >> strip_tac >>
  Cases_on `e`
  >~ [`expr_child_callback _ compile_expr _ _ (TopLevelName _ _) _`]
  >- (qmatch_goalsub_rename_tac `TopLevelName ann ns` >>
      Cases_on `expr_size (TopLevelName ann ns) + cenv_defaults_size cenv < sz` >>
      asm_simp_tac bool_ss [expr_child_callback_def] >>
      FIRST [MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_top_level_name_place),
        MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_invalid_expr_call)])
  >~ [`expr_child_callback _ compile_expr _ _ (Subscript _ _ _) _`]
  >- (rename1 `Subscript ann base_e idx` >>
      Cases_on `^subscript_size < sz` >>
      asm_simp_tac bool_ss [expr_child_callback_def] >>
      TRY (MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_invalid_expr_call) >> NO_TAC) >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [] compile_expr_subscript_carry_eq) >>
      (rpt conj_tac >| [place_subscript_ih_tac `base_e`,
        place_subscript_ih_tac `idx`, first_assum ACCEPT_TAC])) >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] eq_step_value_only_child) >>
  (conj_tac >- first_assum ACCEPT_TAC >>
   disch_then (qx_choose_then `env` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
   qexists_tac `env` >> conj_tac >- (
     qpat_x_assum `well_typed_expr _ _ \/ _` strip_assume_tac >>
     FIRST [first_assum ACCEPT_TAC,
       qpat_x_assum `type_place_expr _ _ = SOME _` mp_tac >> simp[well_typed_expr_def]]) >>
   first_assum ACCEPT_TAC)
QED

Theorem eq_step_place_expression_clause:
  ^(eq_step ``:vyper_value``) Q (?env. ^expr_or_place_typed env cenv e)
    (\WK st. T) (compile_expr cenv ty e) (\r WK st. T) ==>
  ^child_claim cenv ty e cs vv cs' Q WK
Proof
  simp_tac bool_ss [] >> strip_tac >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`ann` |-> `expr_type e`]
    eq_step_expression_clause)) >>
  mp_tac (Q.INST [`P` |-> `?env. ^expr_typed env cenv e`,
    `Pchild` |-> `?env. ^expr_or_place_typed env cenv e`,
    `A` |-> `\WK st. T`, `R` |-> `\r WK st. T`, `m` |-> `compile_expr cenv ty e`]
    (INST_TYPE [Type.alpha |-> ``:vyper_value``] eq_step_guard_imp)) >>
  simp_tac bool_ss [] >> impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      disch_then (qx_choose_then `env` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
      qexists_tac `env` >> simp_tac bool_ss [] >>
      conj_tac >- (disj1_tac >> first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem word_kind_expr_pop_from_ih:
  ^child_ih cenv ^pop_size Q ==>
  ^child_claim cenv ty ^pop_expr cs vv cs' Q WK
Proof
  simp_tac bool_ss [expr_type_def] >> strip_tac >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [expr_type_def] (Q.INST [`e` |-> `^pop_expr`]
    eq_step_expression_clause)) >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] compile_expr_pop_carry_eq) >>
  qx_gen_tac `e` >> strip_tac >>
  mp_tac (Q.INST [`ce` |-> `cenv:compile_env`, `sz` |-> `^pop_size`,
    `P` |-> `?env. ^expr_typed env cenv ^pop_expr`, `ty` |-> `expr_type e`]
    eq_step_child_plain) >>
  simp_tac bool_ss [] >> impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      disch_then (qx_choose_then `env` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
      qexists_tac `env` >> conj_tac
      >- (irule pop_target_indices_typed >> qexists_tac `ann` >> qexists_tac `bt` >>
          conj_tac >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

val dispatch_builtin_assumption = ``
  !cenv ann ty bi args cs vv cs' Q WK.
    ^child_ih cenv ^sbuiltin_size Q /\ acyclic_struct_metadata cenv.ce_struct_fields ==>
    ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty bi args cs``
                      ``Builtin ann bi args``)``

val dispatch_type_builtin_assumption = ``
  !cenv ann ty tb ret_ty args cs vv cs' Q WK.
    ^child_ih cenv ^sbuiltin_size Q /\ acyclic_struct_metadata cenv.ce_struct_fields ==>
    ^(dispatch_claim ``compile_type_builtin_dispatch cenv ann ty tb ret_ty args cs``
                      type_builtin_expr)``

val expr_size_bound = ``expr_size e + cenv_defaults_size cenv``

val dispatch_expr_assumption = ``
  !cenv ty e cs vv cs' Q WK.
    (!ce. acyclic_struct_metadata ce.ce_struct_fields ==> ^child_ih ce ^expr_size_bound Q) /\
    acyclic_struct_metadata cenv.ce_struct_fields /\
    (!child ct. ^place_child_step Q cenv ^expr_size_bound ct child) /\
    (!bi ann args. e = Builtin ann bi args ==>
       ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty bi args cs``
                         ``Builtin ann bi args``)) /\
    (!tb ann ret_ty args. e = TypeBuiltin ann tb ret_ty args ==>
       ^(dispatch_claim ``compile_type_builtin_dispatch cenv ann ty tb ret_ty args cs``
                         type_builtin_expr)) ==>
    ^child_claim cenv ty e cs vv cs' Q WK``

fun bounded_expr_ih_tac env_term =
  qx_genl_tac [`arg`, `ct`, `entry`, `result`, `out`, `Warg`] >> disch_tac >>
  qpat_assum `!arg ce ct entry. expr_size arg + cenv_defaults_size ce < _ ==> _`
    (qspecl_then [`arg:expr`, env_term, `ct:type`, `entry:compile_state`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`result:vyper_value`, `out:compile_state`, `Q:num -> bool`, `Warg:string set`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then ACCEPT_TAC

fun dispatch_child_ih_tac th_args =
  disch_then SUBST_ALL_TAC >>
  FIRST [
    qpat_assum `!args ce ann ty bi cs. list_size expr_size args + cenv_defaults_size ce < _ ==> _`
      (qspecl_then th_args mp_tac),
    qpat_assum `!args ce ann ty tb ret_ty cs. list_size expr_size args + cenv_defaults_size ce < _ ==> _`
      (qspecl_then th_args mp_tac)] >>
  impl_tac >- simp[expr_size_def] >>
  disch_then (qspecl_then [`vv:vyper_value`, `cs':compile_state`, `Q:num -> bool`, `WK:string set`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then ACCEPT_TAC

Theorem compile_expr_word_kind_eq_from_dispatch:
  ^dispatch_expr_assumption /\ ^dispatch_builtin_assumption /\ ^dispatch_type_builtin_assumption ==>
  ((!cenv ty e cs vv cs' Q WK. acyclic_struct_metadata cenv.ce_struct_fields ==>
      ^child_claim cenv ty e cs vv cs' Q WK) /\
   (!cenv ann ty bi args cs vv cs' Q WK. acyclic_struct_metadata cenv.ce_struct_fields ==>
      ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty bi args cs``
                        ``Builtin ann bi args``)) /\
   (!cenv ann ty tb ret_ty args cs vv cs' Q WK. acyclic_struct_metadata cenv.ce_struct_fields ==>
      ^(dispatch_claim ``compile_type_builtin_dispatch cenv ann ty tb ret_ty args cs``
                        type_builtin_expr)))
Proof
  BETA_TAC >> REWRITE_TAC [] >> strip_tac >>
  (ho_match_mp_tac compile_expr_ind >> rpt conj_tac)
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      qpat_assum `!ce (ct:type) (e:expr) (cs:compile_state) (v:vyper_value)
                     (cs':compile_state) (Q:num -> bool) (WK:string set). _`
        (qspecl_then [`cenv`, `ty`, `e`, `cs`, `vv`, `cs'`, `Q`, `WK`] mp_tac) >>
      impl_tac
      >- (rpt conj_tac >| [
          qx_gen_tac `ce` >> disch_tac >> bounded_expr_ih_tac `ce:compile_env`,
          first_assum ACCEPT_TAC,
          rpt gen_tac >> MATCH_MP_TAC (SIMP_RULE bool_ss [] eq_step_place_child_from_ih) >>
            (conj_tac >- bounded_expr_ih_tac `cenv:compile_env` >> first_assum ACCEPT_TAC),
          qx_genl_tac [`bi`, `ann`, `args`] >>
            dispatch_child_ih_tac [`args`, `cenv`, `ann`, `ty`, `bi`, `cs`],
          qx_genl_tac [`tb`, `ann`, `ret_ty`, `args`] >>
            dispatch_child_ih_tac [`args`, `cenv`, `ann`, `ty`, `tb`, `ret_ty`, `cs`]]) >>
      disch_then ACCEPT_TAC)
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      first_assum MATCH_MP_TAC >>
      conj_tac >- bounded_expr_ih_tac `cenv:compile_env` >> first_assum ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_assum MATCH_MP_TAC >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
  conj_tac >- bounded_expr_ih_tac `cenv:compile_env` >> first_assum ACCEPT_TAC
QED

val builtin_dispatch_goal = dispatch_claim
  ``compile_builtin_dispatch cenv ann ty bi args cs`` ``Builtin ann bi args``

val type_dispatch_goal = dispatch_claim
  ``compile_type_builtin_dispatch cenv ann ty tb ret_ty args cs`` type_builtin_expr

val call_dispatch_goal = dispatch_claim ``compile_expr cenv ty ^raw_expr cs`` raw_expr

Theorem word_kind_dispatch_acc:
  ^child_ih cenv ^sbuiltin_size Q /\ bi = Acc item ==> ^builtin_dispatch_goal
Proof
  simp_tac bool_ss [] >> strip_tac >> qpat_x_assum `bi = _` SUBST_ALL_TAC >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] word_kind_builtin_unary_tail_eq) >>
  conj_tac >- first_assum ACCEPT_TAC >> simp[]
QED

Theorem word_kind_dispatch_make_array:
  ^child_ih cenv ^sbuiltin_size Q /\ bi = MakeArray elt bd /\
  acyclic_struct_metadata cenv.ce_struct_fields ==> ^builtin_dispatch_goal
Proof
  simp_tac bool_ss [] >> strip_tac >> qpat_x_assum `bi = _` SUBST_ALL_TAC >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] word_kind_make_array_eq) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem word_kind_dispatch_bytes:
  ^child_ih cenv ^sbuiltin_size Q /\
  (?n. MEM bi [MethodId;CalldataSlice n;Uint2Str n;Slice n;Concat n]) ==>
  ^builtin_dispatch_goal
Proof
  simp_tac bool_ss [MEM] >> disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `n` split_builtin_cases)) >>
  FIRST (map (fn th => MATCH_MP_TAC (SIMP_RULE bool_ss [] th) >> first_assum ACCEPT_TAC)
    [word_kind_method_id_eq, compile_builtin_slice_carry_eq, compile_builtin_concat_carry_eq] @
    [MATCH_MP_TAC (SIMP_RULE bool_ss [] word_kind_builtin_unary_tail_eq) >>
     (conj_tac >- first_assum ACCEPT_TAC) >> simp[]])
QED

Theorem word_kind_dispatch_abi:
  ^child_ih cenv ^sbuiltin_size Q /\ (?b mid. MEM tb [AbiEncode b mid;AbiDecode b]) ==>
  ^type_dispatch_goal
Proof
  simp_tac bool_ss [MEM] >> disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`b`, `mid`] split_builtin_cases)) >>
  FIRST (map (fn th => MATCH_MP_TAC (SIMP_RULE bool_ss [] th) >> first_assum ACCEPT_TAC)
    [compile_type_builtin_abiencode_carry_eq, compile_type_builtin_dispatch_abidecode_word_kind_eq])
QED

Theorem word_kind_dispatch_complex_type:
  ^child_ih cenv ^sbuiltin_size Q /\ (?b mid. MEM tb [Extract32;AbiEncode b mid;AbiDecode b]) ==>
  ^type_dispatch_goal
Proof
  simp_tac bool_ss [MEM] >> disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`b`, `mid`] split_builtin_cases))
  >~ [`compile_type_builtin_dispatch _ _ _ Extract32 _ _ _`]
  >- (MATCH_MP_TAC (SIMP_RULE bool_ss [] compile_type_builtin_extract32_carry_eq) >>
      first_assum ACCEPT_TAC) >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] word_kind_dispatch_abi) >>
  (conj_tac >- first_assum ACCEPT_TAC) >> simp[]
QED

Theorem word_kind_dispatch_selfdestruct_create:
  ^child_ih cenv ^raw_size Q /\ acyclic_struct_metadata cenv.ce_struct_fields /\
  (target = SelfDestructTarget \/ (?k hs rof kis. target = CreateTarget k hs rof kis)) /\
  (!e. MEM e args ==> ^place_child_step Q cenv ^raw_size (expr_type e) e) ==>
  ^call_dispatch_goal
Proof
  simp_tac bool_ss [] >> strip_tac >> qpat_x_assum `target = _` SUBST_ALL_TAC
  >~ [`compile_expr _ _ (Call _ SelfDestructTarget _ _) _`]
  >- (MATCH_MP_TAC (SIMP_RULE bool_ss [expr_type_def] word_kind_expr_void_call_eq) >>
      conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  rename1 `CreateTarget ck hs rof other` >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [expr_type_def]
    (Q.INST [`e` |-> `^create_expr`] eq_step_place_expression_clause)) >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] compile_expr_create_carry_eq) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem word_kind_dispatch_call:
  (!ce. acyclic_struct_metadata ce.ce_struct_fields ==> ^child_ih ce ^raw_size Q) /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  (!e. MEM e args ==> ^place_child_step Q cenv ^raw_size (expr_type e) e) ==>
  ^call_dispatch_goal
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `^child_ih cenv ^raw_size Q` by
    (qpat_assum `!ce. acyclic_struct_metadata _ ==> _` (qspec_then `cenv` mp_tac) >>
     asm_simp_tac bool_ss []) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
  Cases_on `target`
  >~ [`compile_expr _ _ (Call _ (IntCall _ _) _ _) _`]
  >- (MATCH_MP_TAC (SIMP_RULE bool_ss [] compile_expr_intcall_word_kind_eq) >>
      conj_tac >> first_assum ACCEPT_TAC)
  >~ [`compile_expr _ _ (Call _ (ExtCall _ _ _ _) _ _) _`]
  >- (rename1 `ExtCall _ _ call_sig _` >> PairCases_on `call_sig` >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [] compile_expr_extcall_word_kind_eq) >>
      conj_tac >> first_assum ACCEPT_TAC)
  >~ [`compile_expr _ _ (Call _ RawLog _ _) _`]
  >- (MATCH_MP_TAC (SIMP_RULE bool_ss [] word_kind_rawlog_eq) >> first_assum ACCEPT_TAC)
  >~ [`compile_expr _ _ (Call _ (CreateTarget _ _ _ _) _ _) _`]
  >- (rename1 `CreateTarget ck hs rof other` >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [expr_type_def]
        (Q.INST [`e` |-> `^create_expr`] eq_step_place_expression_clause)) >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [] compile_expr_create_carry_eq) >>
      conj_tac >> first_assum ACCEPT_TAC)
  >~ [`compile_expr _ _ (Call _ (RawCallTarget _) _ _) _`]
  >- (rename1 `RawCallTarget flags` >>
      MATCH_MP_TAC (SIMP_RULE bool_ss []
        (Q.INST [`rcf` |-> `flags`] compile_expr_raw_call_carry_eq)) >>
      conj_tac >- first_assum ACCEPT_TAC >> simp[])
  >~ [`compile_expr _ _ (Call _ (RawCallCalldataTarget _) _ _) _`]
  >- (rename1 `RawCallCalldataTarget flags` >>
      MATCH_MP_TAC (SIMP_RULE bool_ss []
        (Q.INST [`rcf` |-> `flags`] compile_expr_raw_call_carry_eq)) >>
      conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [expr_type_def] word_kind_expr_void_call_eq) >>
  (conj_tac >- first_assum ACCEPT_TAC) >> simp[]
QED

Triviality eq_step_abs_emit:
  ^(eq_step ``:vyper_value``) Q P (\WK st. P ==> word_kind_operand WK operand)
    (\st. as_stack_val ann (compile_builtin_abs operand st)) (\r WK st. T)
Proof
  simp_tac bool_ss [] >> rpt strip_tac >>
  Cases_on `compile_builtin_abs operand cs` >> gvs[as_stack_val_def] >>
  `word_kind_keep Q WK (K T) (compile_builtin_abs operand) (K (K T))` by
    (simp[builtinSimpleTheory.compile_builtin_abs_def, builtinSimpleTheory.compile_select_def,
          comp_ignore_bind_def] >> keep_no_output_tac) >>
  qpat_x_assum `word_kind_keep _ _ _ _ _`
    (mp_tac o SIMP_RULE (srw_ss()) [word_kind_keep_def]) >>
  disch_then (drule_all_then strip_assume_tac) >>
  qexists_tac `WK` >> simp[] >> rpt strip_tac >>
  qpat_x_assum `compile_builtin_abs _ _ = _` mp_tac >>
  simp[builtinSimpleTheory.compile_builtin_abs_def, builtinSimpleTheory.compile_select_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def, emit_op_def, emit_void_def,
       emit_inst_def, fresh_var_def, fresh_id_def, emit_def, state_insts_def, all_blocks_def,
       MAP_APPEND, FLAT_APPEND, mk_inst_def] >>
  rpt strip_tac >>
  gvs[state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND, mk_inst_def,
      word_kind_operand_def]
QED

Triviality word_kind_dispatch_abs:
  ^child_ih cenv ^sbuiltin_size Q ==>
  ^(dispatch_claim ``compile_builtin_dispatch cenv ann ty Abs args cs``
                   ``Builtin ann Abs args``)
Proof
  simp_tac bool_ss [] >> strip_tac >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`bi` |-> `Abs`] eq_step_builtin_body)) >>
  simp_tac std_ss [compile_builtin_dispatch_body_def, LET_THM, TypeBase.case_def_of ``:builtin``] >>
  qabbrev_tac `P = ?env. ^expr_typed env cenv (Builtin ann Abs args)` >>
  qpat_assum `Abbrev (P <=> _)`
    (fn th => REWRITE_TAC [GSYM (SIMP_RULE bool_ss [markerTheory.Abbrev_def] th)]) >>
  `P ==> (?env. ^expr_typed env cenv (HD args)) /\ is_word_type (expr_type (HD args))` by
    (simp_tac bool_ss [Abbr `P`] >>
     disch_then (qx_choose_then `env` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
     Cases_on `args` >> fs[well_typed_expr_def, well_typed_builtin_app_def] >>
     simp[is_word_type_def] >> qexists_tac `env` >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
  REWRITE_TAC [uncurry_comp_bind] >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`P` |-> `P`,
    `A` |-> `\WK st. T`, `post` |-> `^tracked_operand`, `R` |-> `\r WK st. T`]
    (INST_TYPE [Type.alpha |-> ``:operand``, Type.beta |-> ``:vyper_value``] eq_step_bind))) >>
  conj_tac
  >- (MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`need` |-> `P`, `P` |-> `P`,
       `ce` |-> `cenv:compile_env`, `sz` |-> `^sbuiltin_size`, `e` |-> `HD args`]
       eq_step_lower_child)) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >> strip_tac >>
     qpat_assum `P ==> _ /\ _` (fn th =>
       CONJUNCTS_THEN ASSUME_TAC (MP th (ASSUME ``P:bool``))) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  gen_tac >> BETA_TAC >> MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] eq_step_abs_emit)
QED

Theorem word_kind_dispatch_builtin:
  ^child_ih cenv ^sbuiltin_size Q /\ acyclic_struct_metadata cenv.ce_struct_fields ==>
  ^builtin_dispatch_goal
Proof
  simp_tac bool_ss [] >> strip_tac >> Cases_on `bi`
  >~ [`compile_builtin_dispatch _ _ _ (Bop _) _ _`]
  >- (rename1 `Bop bop` >> ASM_CASES_TAC ``^membership_bop \/ ^hash_bop``
      >- (MATCH_MP_TAC (SIMP_RULE bool_ss [] compile_builtin_dispatch_bop_word_kind_eq_cases) >>
          conj_tac >> first_assum ACCEPT_TAC) >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [] compile_builtin_dispatch_bop_word_kind_eq_scalar) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `~(_ \/ _)` (ACCEPT_TAC o REWRITE_RULE [DE_MORGAN_THM]))
  >~ [`compile_builtin_dispatch _ _ _ (BoolChain _ _) _ _`]
  >- (MATCH_MP_TAC (SIMP_RULE bool_ss [] word_kind_bool_chain_eq) >> first_assum ACCEPT_TAC)
  >~ [`compile_builtin_dispatch _ _ _ (Env _) _ _`]
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] word_kind_builtin_env_eq)
  >~ [`compile_builtin_dispatch _ _ _ Abs _ _`]
  >- (MATCH_MP_TAC (SIMP_RULE bool_ss [] word_kind_dispatch_abs) >> first_assum ACCEPT_TAC)
  >~ [`compile_builtin_dispatch _ _ _ (Acc _) _ _`]
  >- (rename1 `Acc item` >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`bi` |-> `Acc item`] word_kind_dispatch_acc)) >>
      first_assum ACCEPT_TAC)
  >~ [`compile_builtin_dispatch _ _ _ (MakeArray _ _) _ _`]
  >- (rename1 `MakeArray elt bd` >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`bi` |-> `MakeArray elt bd`]
        word_kind_dispatch_make_array)) >> conj_tac >> first_assum ACCEPT_TAC) >>
  FIRST (map (fn th => MATCH_MP_TAC (SIMP_RULE bool_ss [] th) >>
    (conj_tac >- first_assum ACCEPT_TAC) >> simp[] >> NO_TAC)
    [word_kind_builtin_simple_eq, word_kind_builtin_unary_eq, word_kind_dispatch_bytes,
     word_kind_builtin_unary_tail_eq, compile_builtin_hash_shift_carry_eq,
     compile_builtin_ecpoint_carry_eq])
QED

Theorem word_kind_dispatch_type_builtin:
  ^child_ih cenv ^sbuiltin_size Q /\
  (tb = Convert ==> ^type_dispatch_goal) ==>
  ^type_dispatch_goal
Proof
  simp_tac bool_ss [] >> strip_tac >> Cases_on `tb` >>
  FIRST [first_assum (ACCEPT_TAC o SIMP_RULE bool_ss []),
    MATCH_MP_TAC (SIMP_RULE bool_ss [] word_kind_type_builtin_simple_eq) >> simp[] >> NO_TAC,
    MATCH_MP_TAC (SIMP_RULE bool_ss [] word_kind_dispatch_complex_type) >>
      (conj_tac >- first_assum ACCEPT_TAC) >> simp[]]
QED

Theorem word_kind_dispatch_expr:
  (!ce. acyclic_struct_metadata ce.ce_struct_fields ==>
     ^child_ih ce (expr_size e + cenv_defaults_size cenv) Q) /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  (!child ct. ^place_child_step Q cenv (expr_size e + cenv_defaults_size cenv) ct child) /\
  (!bi ann args. e = Builtin ann bi args ==> ^builtin_dispatch_goal) /\
  (!tb ann ret_ty args. e = TypeBuiltin ann tb ret_ty args ==> ^type_dispatch_goal) ==>
  ^child_claim cenv ty e cs vv cs' Q WK
Proof
  simp_tac bool_ss [] >> strip_tac >>
  `^child_ih cenv ^expr_size_bound Q` by
    (qpat_assum `!ce. acyclic_struct_metadata _ ==> _` (qspec_then `cenv` mp_tac) >>
     asm_simp_tac bool_ss []) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
  Cases_on `e` >> simp_tac bool_ss [expr_type_def]
  >~ [`compile_expr _ _ (Call _ _ _ _) _`]
  >- (MATCH_MP_TAC (SIMP_RULE bool_ss [] word_kind_dispatch_call) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >> qx_gen_tac `arg` >> strip_tac >>
      first_assum (ACCEPT_TAC o Q.SPECL [`arg`, `expr_type arg`]))
  >~ [`compile_expr _ _ (Subscript _ _ _) _`]
  >- (rename1 `Subscript ann base_e idx` >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [expr_type_def]
        (Q.INST [`e` |-> `^subscript_expr`] eq_step_place_expression_clause)) >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [] compile_expr_subscript_carry_eq) >>
      conj_tac >- (qx_gen_tac `ct` >> first_assum (ACCEPT_TAC o Q.SPECL [`base_e`, `ct`])) >>
      conj_tac >- (qx_gen_tac `ct` >> first_assum (ACCEPT_TAC o Q.SPECL [`idx`, `ct`])) >>
      first_assum ACCEPT_TAC)
  >~ [`compile_expr _ _ (IfExp _ _ _ _) _`]
  >- (rename1 `IfExp ann cond_e then_e else_e` >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [expr_type_def]
        (Q.INST [`e` |-> `^ifexp_expr`] eq_step_place_expression_clause)) >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [] compile_expr_ifexp_carry_eq) >>
      conj_tac >- (qx_genl_tac [`ct`, `arg`] >> strip_tac >>
        first_assum (ACCEPT_TAC o Q.SPECL [`arg`, `ct`])) >>
      first_assum ACCEPT_TAC)
  >~ [`compile_expr _ _ (Builtin _ _ _) _`]
  >- (rename1 `Builtin ann bi args` >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [expr_type_def] (cj 1 word_kind_expr_dispatch_eq)) >>
      qpat_assum `!bi ann args. Builtin _ _ _ = _ ==> _`
        (qspecl_then [`bi`, `ann`, `args`] mp_tac) >> simp_tac bool_ss [])
  >~ [`compile_expr _ _ (TypeBuiltin _ _ _ _) _`]
  >- (rename1 `TypeBuiltin ann tb ret_ty args` >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [expr_type_def] (cj 2 word_kind_expr_dispatch_eq)) >>
      qpat_assum `!tb ann ret_ty args. TypeBuiltin _ _ _ _ = _ ==> _`
        (qspecl_then [`tb`, `ann`, `ret_ty`, `args`] mp_tac) >> simp_tac bool_ss [])
  >~ [`compile_expr _ _ (Attribute _ _ _) _`]
  >- (MATCH_MP_TAC (SIMP_RULE bool_ss [expr_type_def] word_kind_expr_attribute_eq) >>
      first_assum ACCEPT_TAC)
  >~ [`compile_expr _ _ (StructLit _ _ _) _`]
  >- (MATCH_MP_TAC (SIMP_RULE bool_ss [expr_type_def] word_kind_struct_eq) >>
      conj_tac >> first_assum ACCEPT_TAC)
  >~ [`compile_expr _ _ (Pop _ _) _`]
  >- (MATCH_MP_TAC (SIMP_RULE bool_ss [expr_type_def] word_kind_expr_pop_from_ih) >>
      first_assum ACCEPT_TAC) >>
  FIRST (map (MATCH_ACCEPT_TAC o SIMP_RULE bool_ss [expr_type_def])
    (CONJUNCTS word_kind_expr_leaf_eq))
QED

Theorem eq_step_compile_type_convert_word:
  (P ==> well_formed_type tenv src /\ valid_conversion src dst /\ is_word_type dst) ==>
  ^(eq_step ``:operand``) Q P
    (\WK st. P /\ is_word_type src ==> word_kind_operand WK v)
    (compile_type_convert v (mk_convert_op src dst)) ^tracked_operand
Proof
  simp_tac bool_ss [] >> strip_tac >> qx_genl_tac [`cs`,`r`,`cs'`,`WK`] >> strip_tac >>
  mp_tac (Q.INST [`conv` |-> `mk_convert_op src dst`] word_kind_step_convert) >>
  simp_tac bool_ss [word_kind_step_def] >>
  disch_then (qspecl_then [`cs`,`r`,`cs'`,`WK`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `Wout` (CONJUNCTS_THEN ASSUME_TAC)) >>
  `P ==> (?s n in_n d lo hi m. MEM (mk_convert_op src dst)
            [ConvBytestringToBool; ConvBytestringToInt s n in_n;
             ConvBytestringToDecimal d lo hi in_n; ConvBytestringToBytesM m]) \/
         word_kind_operand Wout v` by
    (disch_then (fn typed =>
       qpat_assum `P ==> well_formed_type _ _ /\ _`
         (strip_assume_tac o C MATCH_MP typed) >> assume_tac typed) >>
     Cases_on `~is_word_type src`
     >- (`is_bytestring_type src` by metis_tac[valid_conversion_nonword_source] >>
         disj1_tac >> irule mk_convert_op_bytestring_word >> simp[]) >>
     disj2_tac >> irule word_kind_operand_mono >>
     qexists_tac `WK` >> fs[word_kind_extension_def]) >>
  `P ==> word_kind_operand Wout r` by metis_tac[MEM] >>
  qexists_tac `Wout` >> simp[] >> rpt strip_tac >>
  drule_all int_to_bytesm_eq_operands >> strip_tac >> gvs[word_kind_operand_def]
QED

Theorem compile_type_builtin_dispatch_convert_flag_word_kind_eq:
  ^child_ih cenv (list_size expr_size args + cenv_defaults_size cenv) Q ==>
  ^(dispatch_claim ``compile_type_builtin_dispatch cenv ann ty Convert (FlagT members) args cs``
                   ``TypeBuiltin ann Convert (FlagT members) args``)
Proof
  simp_tac bool_ss [] >> strip_tac >> strip_tac >>
  qabbrev_tac `P = ?env. ^expr_typed env cenv (TypeBuiltin ann Convert (FlagT members) args)` >>
  `P ==> (?env. ^expr_typed env cenv (HD args)) /\ is_word_type ann /\
         is_word_type (expr_type (HD args))` by
    (simp[Abbr `P`] >> strip_tac >>
     drule typed_convert_child >> strip_tac >> gvs[is_word_type_def] >>
     `valid_conversion (expr_type arg) (FlagT members)` by
       gvs[well_typed_expr_def, well_typed_type_builtin_args_def] >>
     `expr_type arg = BaseT (UintT 256)` by
       (Cases_on `expr_type arg` >> gvs[valid_conversion_def] >>
        rename1 `BaseT bt` >> Cases_on `bt` >> gvs[valid_conversion_def]) >>
     gvs[is_word_type_def] >> qexists_tac `env` >> simp[] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `^(eq_step ``:operand``) Q P (\WK st. T)
       (lower_value (expr_child_callback ^sbuiltin_size compile_expr)
          cenv (expr_type (HD args)) (HD args)) ^tracked_operand` by
    (mp_tac (Q.INST [`e` |-> `HD args`, `ty` |-> `expr_type (HD args)`,
                    `sz` |-> `^sbuiltin_size`, `need` |-> `P`, `ce` |-> `cenv`]
       eq_step_lower_child) >> simp[] >> impl_tac
     >- (gs[] >> first_assum ACCEPT_TAC) >> simp[]) >>
  `!op. ^(eq_step ``:operand``) Q P (\WK st. P ==> word_kind_operand WK op)
          (compile_type_convert op (ConvToFlag (cenv.ce_flag_n_members (nsid_to_string members))))
          ^tracked_operand` by
    (gen_tac >> irule eq_step_no_new_eq >> conj_tac
     >- (rpt strip_tac >> CCONTR_TAC >> drule_all int_to_bytesm_eq_operands >> simp[]) >>
     simp_tac bool_ss [word_kind_step_def] >>
     qx_genl_tac [`st`,`r`,`st'`,`Wbefore`] >> strip_tac >>
     mp_tac (Q.INST [`v` |-> `op`,
        `conv` |-> `ConvToFlag (cenv.ce_flag_n_members (nsid_to_string members))`]
        word_kind_step_convert) >>
     simp_tac bool_ss [word_kind_step_def] >>
     disch_then (qspecl_then [`st`,`r`,`st'`,`Wbefore`] mp_tac) >> simp[] >>
     disch_then (qx_choose_then `Wout` strip_assume_tac) >>
     qexists_tac `Wout` >> simp[] >>
     fs[word_kind_extension_def] >> metis_tac[word_kind_operand_mono]) >>
  `^(eq_step ``:vyper_value``) Q P (\WK st. T)
      (compile_type_builtin_dispatch cenv ann ty Convert (FlagT members) args) ^stack_word` by
    (simp_tac bool_ss [] >> ONCE_REWRITE_TAC [cj 3 compile_expr_raw_def] >>
     simp[compile_type_builtin_dispatch_body_def, is_word_type_def, is_bytestring_type_def, LET_THM] >>
     qabbrev_tac `empty_source =
        (is_bytestring_type (expr_type (HD args)) /\
        (lowered_value_type cenv (HD args) = BaseT (BytesT (Dynamic 0)) \/
         lowered_value_type cenv (HD args) = BaseT (StringT 0)))` >>
     qmatch_goalsub_abbrev_tac `compile_type_convert _ flag_op` >>
     `!op. ^(eq_step ``:vyper_value``) Q P
          (\WK st. P ==> word_kind_operand WK op)
          (\st. if empty_source then (StackValue ann (Lit 0w),st)
                else as_stack_val ann (compile_type_convert op flag_op st)) ^stack_word` by
       (qx_gen_tac `op` >> Cases_on `empty_source` >> simp[]
        >- (qx_genl_tac [`mid`,`Wmid`] >> strip_tac >>
            qexists_tac `Wmid` >> simp[vv_type_def] >> rpt strip_tac >> fs[]) >>
        mp_tac (Q.INST [`A` |-> `\WK st. P ==> word_kind_operand WK op`,
                        `m` |-> `compile_type_convert op flag_op`] eq_step_stack_val) >>
        simp[Abbr `flag_op`]) >>
     eq_let_tac (``:operand``,``:vyper_value``) `\WK st. T` `^tracked_operand` `^stack_word`
       `lower_value (expr_child_callback ^sbuiltin_size compile_expr)
          cenv (expr_type (HD args)) (HD args)`
       `\op st. if empty_source then (StackValue ann (Lit 0w),st)
                 else as_stack_val ann (compile_type_convert op flag_op st)`
       (gs[arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC)
       (gs[] >> first_assum ACCEPT_TAC) >>
     simp[lower_value_def, comp_bind_def, Abbr `empty_source`, Abbr `flag_op`,
          arithmeticTheory.ADD_COMM, LET_THM] >>
     disch_then (fn step =>
       qx_genl_tac [`s_in`,`result`,`s_out`,`W_in`] >>
       qspecl_then [`s_in`,`result`,`s_out`,`W_in`] mp_tac step) >>
     Cases_on `expr_size (HD args) < list_size expr_size args` >> simp[] >>
     rpt (pairarg_tac >> gvs[])) >>
  mp_tac (Q.INST [`e` |-> `TypeBuiltin ann Convert (FlagT members) args`,
                  `m` |-> `compile_type_builtin_dispatch cenv ann ty Convert (FlagT members) args`]
    eq_step_dispatch_claim) >> simp[GSYM (ASSUME ``P = ?env.
      ^expr_typed env cenv (TypeBuiltin ann Convert (FlagT members) args)``)] >>
  impl_tac
  >- (conj_tac >- (gs[] >> first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  simp[]
QED

val convert_dispatch_goal =
  dispatch_claim ``compile_type_builtin_dispatch cenv ann ty Convert ret_ty args cs``
                 ``TypeBuiltin ann Convert ret_ty args``

val convert_zero_capacity = ``
  is_bytestring_type (expr_type (HD args)) /\ is_word_type ret_ty /\
  (lowered_value_type cenv (HD args) = BaseT (BytesT (Dynamic 0)) \/
   lowered_value_type cenv (HD args) = BaseT (StringT 0))``

val convert_bytestring_pair = ``
  is_bytestring_type (expr_type (HD args)) /\ is_bytestring_type ret_ty``

val convert_widens = ``
  type_memory_bytes cenv (lowered_value_type cenv (HD args)) <
  type_memory_bytes cenv ret_ty``

Theorem convert_word_dispatch_claim:
  ^child_ih cenv ^sbuiltin_size Q /\
  ~^convert_zero_capacity /\ ~^convert_bytestring_pair /\
  (!members. ret_ty <> FlagT members) ==> ^convert_dispatch_goal
Proof
  simp_tac bool_ss [] >> disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >> strip_tac >>
  qabbrev_tac `P = ?env. ^expr_typed env cenv (TypeBuiltin ann Convert ret_ty args)` >>
  `P ==> (?env. ^expr_typed env cenv (HD args) /\
                  well_formed_type env.type_defs (expr_type (HD args))) /\
         valid_conversion (expr_type (HD args)) ret_ty /\
         is_word_type ret_ty /\ is_word_type ann` by
    (simp_tac bool_ss [Abbr `P`] >> strip_tac >>
     drule typed_convert_child >> strip_tac >>
     qpat_x_assum `ann = ret_ty` SUBST_ALL_TAC >>
     qpat_x_assum `args = [arg]` SUBST_ALL_TAC >> fs[] >>
     `valid_conversion (expr_type arg) ret_ty /\ well_formed_type env.type_defs ret_ty` by
       (qpat_x_assum `well_typed_expr env (TypeBuiltin _ Convert _ _)` mp_tac >>
        simp[well_typed_expr_def, well_typed_type_builtin_args_def, type_builtin_result_ok_def]) >>
     `is_word_type ret_ty` by
       (Cases_on `ret_ty` >> gvs[valid_conversion_def, is_word_type_def] >>
        Cases_on `expr_type arg` >> gvs[valid_conversion_def, is_bytestring_type_def] >>
        rename1 `is_word_type (BaseT target)` >> Cases_on `target` >>
        gvs[valid_conversion_def, is_word_type_def, is_bytestring_type_def] >>
        TRY (rename1 `BytesT bd` >> Cases_on `bd` >>
             gvs[well_formed_type_def, evaluate_type_def, is_word_type_def,
                 valid_conversion_def, is_bytestring_type_def]) >>
        rename1 `valid_conversion (BaseT source) _` >> Cases_on `source` >>
        gvs[valid_conversion_def, is_bytestring_type_def] >>
        rename1 `BytesT bd` >> Cases_on `bd` >>
        gvs[valid_conversion_def, is_bytestring_type_def]) >>
     `well_formed_type env.type_defs (expr_type arg)` by
       (irule (Q.INST [`env` |-> `env`, `e` |-> `arg`] well_typed_expr_type_well_formed) >>
        simp[] >> first_assum ACCEPT_TAC) >>
     simp[] >> qexists_tac `env` >> simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `^(eq_step ``:operand``) Q P (\WK st. T)
      (lower_value (expr_child_callback ^sbuiltin_size compile_expr)
        cenv (expr_type (HD args)) (HD args))
      (\r WK st. P /\ is_word_type (expr_type (HD args)) ==> word_kind_operand WK r)` by
    (mp_tac (Q.INST [`e` |-> `HD args`, `ty` |-> `expr_type (HD args)`,
                    `sz` |-> `^sbuiltin_size`,
                    `need` |-> `P /\ is_word_type (expr_type (HD args))`, `ce` |-> `cenv`]
       eq_step_lower_child) >> simp[] >> impl_tac
     >- (conj_tac >- (gs[] >> first_assum ACCEPT_TAC) >>
         strip_tac >> qpat_assum `P ==> (?env. _ /\ _) /\ _`
           (mp_tac o C MATCH_MP (ASSUME ``P:bool``)) >>
         simp_tac bool_ss [] >> strip_tac >> qexists_tac `env` >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  `?tenv. P ==> well_formed_type tenv (expr_type (HD args)) /\
                valid_conversion (expr_type (HD args)) ret_ty /\ is_word_type ret_ty` by
    (Cases_on `~P` >- simp[] >>
     `P` by (qpat_assum `~~P` mp_tac >> simp[]) >>
     qpat_assum `P ==> (?env. _ /\ _) /\ _`
       (mp_tac o C MATCH_MP (ASSUME ``P:bool``)) >>
     simp_tac bool_ss [] >> strip_tac >> qexists_tac `env.type_defs` >> simp[]) >>
  `^(eq_step ``:vyper_value``) Q P (\WK st. T)
      (compile_type_builtin_dispatch cenv ann ty Convert ret_ty args) ^stack_word` by
    (simp_tac bool_ss [] >> ONCE_REWRITE_TAC [cj 3 compile_expr_raw_def] >>
     `~(is_bytestring_type (expr_type (HD args)) /\ is_bytestring_type ret_ty /\
         ^convert_widens)` by
       (qpat_assum `~is_bytestring_type (expr_type (HD args)) \/ ~is_bytestring_type ret_ty`
          (DISJ_CASES_THEN ASSUME_TAC) >> simp[]) >>
     `~^convert_zero_capacity` by
       (REWRITE_TAC [DE_MORGAN_THM] >> first_assum ACCEPT_TAC) >>
     `~^convert_bytestring_pair` by
       (REWRITE_TAC [DE_MORGAN_THM] >> first_assum ACCEPT_TAC) >>
     simp_tac (srw_ss()) [compile_type_builtin_dispatch_body_def, LET_THM,
       ASSUME ``~^convert_zero_capacity``, ASSUME ``~^convert_bytestring_pair``,
       ASSUME ``~(is_bytestring_type (expr_type (HD args)) /\ is_bytestring_type ret_ty /\
                 ^convert_widens)``] >>
     `!op. ^(eq_step ``:vyper_value``) Q P
           (\WK st. P /\ is_word_type (expr_type (HD args)) ==> word_kind_operand WK op)
           (\st. as_stack_val ann (compile_type_convert op
             (mk_convert_op (expr_type (HD args)) ret_ty) st)) ^stack_word` by
       (qx_gen_tac `op` >>
        mp_tac (Q.INST [`A` |-> `\WK st. P /\ is_word_type (expr_type (HD args)) ==>
                                    word_kind_operand WK op`,
                        `m` |-> `compile_type_convert op (mk_convert_op (expr_type (HD args)) ret_ty)`]
         eq_step_stack_val) >> simp[] >>
        impl_tac
        >- (mp_tac (Q.INST [`tenv` |-> `tenv`, `P` |-> `P`, `v` |-> `op`,
                            `src` |-> `expr_type (HD args)`, `dst` |-> `ret_ty`]
               eq_step_compile_type_convert_word) >> simp[]) >> simp[]) >>
     eq_let_tac (``:operand``,``:vyper_value``) `\WK st. T`
       `\r WK st. P /\ is_word_type (expr_type (HD args)) ==> word_kind_operand WK r`
       `^stack_word`
       `lower_value (expr_child_callback ^sbuiltin_size compile_expr)
          cenv (expr_type (HD args)) (HD args)`
       `\op st. as_stack_val ann (compile_type_convert op (mk_convert_op (expr_type (HD args)) ret_ty) st)`
       (gs[arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC)
       (gs[] >> first_assum ACCEPT_TAC) >>
     simp[lower_value_def, comp_bind_def, arithmeticTheory.ADD_COMM, LET_THM] >>
     disch_then (fn step =>
       qx_genl_tac [`s_in`,`result`,`s_out`,`W_in`] >>
       qspecl_then [`s_in`,`result`,`s_out`,`W_in`] mp_tac step) >>
     Cases_on `expr_size (HD args) < list_size expr_size args` >> simp[] >>
     Cases_on `ret_ty` >> simp[pairTheory.ELIM_UNCURRY] >> fs[]) >>
  mp_tac (Q.INST [`e` |-> `TypeBuiltin ann Convert ret_ty args`,
                  `m` |-> `compile_type_builtin_dispatch cenv ann ty Convert ret_ty args`]
    eq_step_dispatch_claim) >> simp[GSYM (ASSUME ``P = ?env.
      ^expr_typed env cenv (TypeBuiltin ann Convert ret_ty args)``)] >>
  impl_tac
  >- (conj_tac >- (gs[] >> first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  simp[]
QED

val convert_callback_tac =
  ONCE_REWRITE_TAC [Q.SPECL [`cenv_defaults_size cenv`, `list_size expr_size args`]
    arithmeticTheory.ADD_COMM] >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`tb` |-> `Convert`] type_builtin_callback_eq)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >> drule typed_convert_child >> strip_tac >> simp[]

Triviality eq_step_widen_copy:
  ^(eq_step ``:operand``) Q P (\WK st. T)
    (compile_bytestring_widen_copy dst v src) (\r WK st. T)
Proof
  simp[compile_bytestring_widen_copy_def, comp_ignore_bind_def] >>
  eq_plain_bind [``:buffer``] ``:operand`` >> conj_tac
  >- MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (cj 1 eq_abi_buffer_atoms)) >>
  gen_tac >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
  eq_plain_bind [``:unit``] ``:operand`` >> conj_tac
  >- (eq_keep_plain ``:unit`` >> simp[word_kind_keep_copy_memory] >>
      gen_tac >> irule (SIMP_RULE (srw_ss()) [] suffix_without_eq) >>
      simp[ci_mono_compile_copy_memory] >>
      MATCH_MP_TAC (SIMP_RULE (srw_ss()) [] (Q.INST [`P` |-> `\opc. opc <> EQ`]
         outcomes_free_copy_memory_suffix)) >>
      simp[state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]) >>
  gen_tac >> CONV_TAC (DEPTH_CONV BETA_CONV) >> eq_plain_return ``:operand``
QED

Theorem convert_widen_copy_dispatch_claim:
  ^child_ih cenv ^sbuiltin_size Q /\ ^convert_bytestring_pair /\ ^convert_widens ==>
  ^convert_dispatch_goal
Proof
  simp_tac bool_ss [] >> strip_tac >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`tb` |-> `Convert`] eq_step_type_builtin_body)) >>
  `~is_word_type ret_ty` by metis_tac[valueCopyBytesTheory.is_bytestring_word_type] >>
  simp[compile_type_builtin_dispatch_body_def, LET_THM, uncurry_comp_bind] >>
  eq_sequence_tac extcall_bind_tac
    (FIRST [plain_eq_rule eq_step_wrap_ptr,
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_widen_copy),
      MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_unwrap_plain)]) >>
  convert_callback_tac
QED

Theorem convert_cast_dispatch_claim:
  ^child_ih cenv ^sbuiltin_size Q /\ ^convert_bytestring_pair /\ ~^convert_widens ==>
  ^convert_dispatch_goal
Proof
  simp_tac bool_ss [] >> strip_tac >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`tb` |-> `Convert`] eq_step_type_builtin_body)) >>
  `~is_word_type ret_ty` by metis_tac[valueCopyBytesTheory.is_bytestring_word_type] >>
  `~(?sg b m. mk_convert_op (expr_type (HD args)) ret_ty = ConvIntToBytesM sg b m)` by
    (Cases_on `ret_ty` >> fs[is_bytestring_type_def] >>
     rename1 `BaseT target` >> Cases_on `target` >> fs[is_bytestring_type_def, mk_convert_op_def] >>
     rename1 `BytesT bd` >> Cases_on `bd` >> fs[is_bytestring_type_def, mk_convert_op_def]) >>
  `!op. ^(eq_step ``:operand``) Q (?env. ^expr_typed env cenv (TypeBuiltin ann Convert ret_ty args)) (\WK st. T)
        (compile_type_convert op (mk_convert_op (expr_type (HD args)) ret_ty)) (\r WK st. T)` by
    (gen_tac >> irule eq_step_no_new_eq >> conj_tac
     >- (rpt strip_tac >> CCONTR_TAC >> drule_all int_to_bytesm_eq_operands >>
         disch_then (fn th => qpat_assum `~(?sg b m. _ = ConvIntToBytesM sg b m)`
           (fn no_case => ACCEPT_TAC (MP (NOT_ELIM no_case) (CONJUNCT1 th))))) >>
     simp_tac bool_ss [word_kind_step_def] >>
     qx_genl_tac [`st`,`r`,`st'`,`Wbefore`] >> strip_tac >>
     mp_tac (Q.INST [`v` |-> `op`, `conv` |-> `mk_convert_op (expr_type (HD args)) ret_ty`]
       word_kind_step_convert) >>
     simp_tac bool_ss [word_kind_step_def] >>
     disch_then (qspecl_then [`st`,`r`,`st'`,`Wbefore`] mp_tac) >>
     simp[] >> disch_then (qx_choose_then `Wout` strip_assume_tac) >> qexists_tac `Wout` >> simp[]) >>
  simp[compile_type_builtin_dispatch_body_def, LET_THM, uncurry_comp_bind] >>
  eq_plain_bind [``:vyper_value``] ``:vyper_value`` >> conj_tac
  >- convert_callback_tac >>
  gen_tac >> simp_tac (srw_ss()) [] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  eq_plain_bind [``:operand``] ``:vyper_value`` >> conj_tac
  >- MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_unwrap_plain) >>
  gen_tac >> simp_tac (srw_ss()) [] >>
  eq_plain_bind [``:operand``] ``:vyper_value`` >> conj_tac
  >- (qpat_assum `!op. ^(eq_step ``:operand``) _ _ _ (compile_type_convert op _) _`
        (MATCH_ACCEPT_TAC o SIMP_RULE (srw_ss()) [])) >>
  gen_tac >> simp_tac (srw_ss()) [] >>
  MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [comp_return_def]
    (Q.INST [`A` |-> `\WK st. T`, `R` |-> `\r WK st. T`]
      (INST_TYPE [Type.alpha |-> ``:vyper_value``] eq_step_return)))
QED

Theorem convert_zero_capacity_dispatch_claim:
  ^child_ih cenv ^sbuiltin_size Q /\ ^convert_zero_capacity ==>
  ^convert_dispatch_goal
Proof
  simp_tac bool_ss [] >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] (Q.INST [`tb` |-> `Convert`] eq_step_type_builtin_body)) >>
  simp_tac (srw_ss()) [compile_type_builtin_dispatch_body_def, LET_THM, uncurry_comp_bind,
    ASSUME ``^convert_zero_capacity``] >>
  eq_plain_bind [``:vyper_value``] ``:vyper_value`` >> conj_tac
  >- convert_callback_tac >>
  gen_tac >> simp_tac (srw_ss()) [] >>
  eq_plain_bind [``:operand``] ``:vyper_value`` >> conj_tac
  >- MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] eq_step_unwrap_plain) >>
  gen_tac >> simp_tac (srw_ss()) [] >>
  MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [comp_return_def]
    (Q.INST [`A` |-> `\WK st. T`, `R` |-> `\r WK st. T`]
      (INST_TYPE [Type.alpha |-> ``:vyper_value``] eq_step_return)))
QED

Triviality convert_dispatch_claim_from_children:
  ^child_ih cenv ^sbuiltin_size Q ==> ^convert_dispatch_goal
Proof
  simp_tac bool_ss [] >> strip_tac >>
  ASM_CASES_TAC ``^convert_zero_capacity``
  >- (MATCH_MP_TAC (SIMP_RULE bool_ss [] convert_zero_capacity_dispatch_claim) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  ASM_CASES_TAC ``^convert_bytestring_pair``
  >- (ASM_CASES_TAC ``^convert_widens``
      >- (MATCH_MP_TAC (SIMP_RULE bool_ss [] convert_widen_copy_dispatch_claim) >>
          conj_tac >- first_assum ACCEPT_TAC >> conj_tac >> first_assum ACCEPT_TAC) >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [] convert_cast_dispatch_claim) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `?members. ret_ty = FlagT members`
  >- (qpat_x_assum `?members. _` (qx_choose_then `members` SUBST_ALL_TAC) >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [] compile_type_builtin_dispatch_convert_flag_word_kind_eq) >>
      first_assum ACCEPT_TAC) >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] convert_word_dispatch_claim) >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
    first_assum (ACCEPT_TAC o REWRITE_RULE [DE_MORGAN_THM]),
    qpat_assum `~(?members. ret_ty = FlagT members)` mp_tac >> simp[]]
QED

Theorem compile_expr_word_kind_eq_checked:
  (!cenv ty e cs vv cs' Q WK. acyclic_struct_metadata cenv.ce_struct_fields ==>
     ^child_claim cenv ty e cs vv cs' Q WK) /\
  (!cenv ann ty bi args cs vv cs' Q WK. acyclic_struct_metadata cenv.ce_struct_fields ==>
     ^builtin_dispatch_goal) /\
  (!cenv ann ty tb ret_ty args cs vv cs' Q WK. acyclic_struct_metadata cenv.ce_struct_fields ==>
     ^type_dispatch_goal)
Proof
  MATCH_MP_TAC compile_expr_word_kind_eq_from_dispatch >> simp_tac bool_ss [] >>
  rpt conj_tac >> rpt gen_tac
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] word_kind_dispatch_expr)
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] word_kind_dispatch_builtin) >>
  strip_tac >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] word_kind_dispatch_type_builtin) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disch_then SUBST_ALL_TAC >>
  MATCH_MP_TAC (SIMP_RULE bool_ss [] convert_dispatch_claim_from_children) >>
  first_assum ACCEPT_TAC
QED
