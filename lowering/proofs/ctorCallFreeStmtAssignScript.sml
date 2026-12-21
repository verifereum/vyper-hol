(* Assignment constructor preservation. Private scaffolding is kept here. *)
Theory ctorCallFreeStmtAssign
Ancestors
  list pair stmtLowering context compileEnv exprLowering venomInst loweringShapeDefs
  ctorCallFreeRules ctorCallFreeValues ctorCallFreeCallbacks ctorCallFreeOps
  ctorCallFreeStmtStorage ctorCallFreeStmtTargets supportedExprTraverse
  supportedStmtTraverse e2eDeployDefs loweringShapeProps

(* Discharge precise opcode premises from the complement-of-seven premise;
   c7 also discharges generator callbacks with the given precise lemmas. *)
val base7_tm = ``!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
  opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
  opc <> RETURNDATACOPY /\
  (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> (P:opcode -> bool) opc``;
fun b7 th = SIMP_RULE (srw_ss()) [ASSUME base7_tm, DISJ_IMP_THM, FORALL_AND_THM] th;
fun c7 ths th = SIMP_RULE (srw_ss()) (map b7 ths) (b7 th);

Theorem outcomes_free_dynarray_append:
  (!opc. MEM opc [MLOAD; SLOAD; TLOAD; ILOAD; DLOAD; CALLDATALOAD;
     MSTORE; SSTORE; TSTORE; ISTORE; INVALID; LT; ASSERT; ADD; MUL] ==> P opc) /\
  (!ce a b ty sty st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_store_memory ce a b ty sty st)))) /\
  (!ce src slot ty tr st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_store_slots ce src slot ty tr st)))) ==>
  !ce a b ws sz ty sty cap prim loc s.
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len s) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_dynarray_append ce a b ws sz ty sty cap prim loc s)))
Proof
  strip_tac >> rpt gen_tac >> qid_spec_tac `s` >>
  simp[compile_dynarray_append_def] >>
  rpt (FIRST [ho_match_mp_tac ctorCallFreeRulesTheory.every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac ctorCallFreeRulesTheory.every_state_insts_ignore_bind_suffix >> conj_tac,
    gen_tac, IF_CASES_TAC >> qid_spec_tac `s`,
    CHANGED_TAC (simp[opcode_every_emit_op_suffix, opcode_every_emit_void_suffix, opcode_every_emit_inst_suffix,
        every_state_insts_return_suffix,
      outcomes_free_ptr_load_suffix, outcomes_free_ptr_store, outcomes_free_imm_store_words]),
    first_assum irule])
QED

Theorem outcomes_free_tuple_unpack_from_expr[local]:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!ce ty e st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists extra_root e ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) ==>
  !ce.
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) ==>
  !ty stage targets src st.
  ~supported_assignments_exists R targets /\
  ~supported_assignments_exists extra_root targets ==>
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_tuple_unpack ce ty stage targets src st)))
  )
Proof
  strip_tac >>
  strip_tac >> gen_tac >> strip_tac >>
  match_mp_tac (b7 outcomes_free_tuple_unpack) >>
  simp[(c7 [outcomes_free_load_memory] outcomes_free_compile_tuple_load_all)] >>
  match_mp_tac (b7 outcomes_free_tuple_store_all) >>
  simp[(c7 [outcomes_free_alloc_buffer_suffix, outcomes_free_store_memory, outcomes_free_typed_copy, outcomes_free_copy_memory_suffix, outcomes_free_store_slots_mutual, outcomes_free_imm_store, outcomes_free_store_immutable_bytestring, outcomes_free_imm_store_words] outcomes_free_compile_assign_value), (c7 [outcomes_free_imm_store] outcomes_free_compile_store_at_loc)] >>
  metis_tac[(UNDISCH outcomes_free_get_target_ptr)]
QED

Theorem outcomes_free_stmt_annassign:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!ce ty e st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists extra_root e ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) ==>
  !ce lc ty id vt e.
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
  ~supported_stmt_expr_exists R (AnnAssign id vt e) /\
  ~supported_stmt_expr_exists extra_root (AnnAssign id vt e) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty (AnnAssign id vt e) st)))
  )
Proof
  strip_tac >>
  strip_tac >> rpt gen_tac >> simp[supported_stmt_expr_exists_def] >> strip_tac >>
  simp[Once compile_stmt_def] >>
  ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac
  >- simp[(b7 outcomes_free_emit_local_alloca)] >>
  ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
  >- metis_tac[] >>
  gen_tac >> ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
  >- (IF_CASES_TAC >> simp[every_state_insts_return_suffix, (b7 outcomes_free_unwrap_value)]) >>
  gen_tac >> ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
  >- simp[every_state_insts_return_suffix] >>
  gen_tac >> Cases_on `FLOOKUP ce.ce_vars id`
  >- simp[opcode_every_emit_void_suffix] >>
  rename1 `FLOOKUP ce.ce_vars id = SOME loc` >> Cases_on `loc` >>
  simp[opcode_every_emit_void_suffix] >>
  Cases_on `has_length_word vt /\ is_empty_value_expr e` >>
  simp[opcode_every_emit_void_suffix, (c7 [outcomes_free_alloc_buffer_suffix, outcomes_free_store_memory, outcomes_free_typed_copy, outcomes_free_copy_memory_suffix, outcomes_free_store_slots_mutual, outcomes_free_imm_store, outcomes_free_store_immutable_bytestring, outcomes_free_imm_store_words] outcomes_free_compile_assign_value)]
QED

Theorem opcode_every_stmt_annassign:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!ce ty e st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists extra_root e ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) ==>
  !ce lc ty id vt e.
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
  ~supported_stmt_expr_exists R (AnnAssign id vt e) /\
  ~supported_stmt_expr_exists extra_root (AnnAssign id vt e) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty (AnnAssign id vt e) st)))
  )
Proof
  strip_tac >> match_mp_tac outcomes_free_stmt_annassign >> simp[] >>
  rpt strip_tac >> first_x_assum irule >> simp[]
QED

Theorem outcomes_free_clear_slots_mutual:
  (!opc. MEM opc [ADD; MUL; ASSIGN; JMP; LT; ISZERO; JNZ; INVALID] ==> P opc) ==>
  (!ce slot ty store_op. P store_op ==>
    !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
      EVERY (\i. P i.inst_opcode)
        (state_inst_suffix prefix_len (SND (compile_store_empty_slots ce slot ty store_op st)))) /\
  (!ce slot tys off store_op. P store_op ==>
    !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
      EVERY (\i. P i.inst_opcode)
        (state_inst_suffix prefix_len (SND (compile_clear_slot_members ce slot tys off store_op st))))
Proof
  simp[DISJ_IMP_THM, FORALL_AND_THM] >> strip_tac >>
  `!n store_op slot off. P store_op ==>
     !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
       EVERY (\i. P i.inst_opcode)
         (state_inst_suffix prefix_len (SND (clear_slot_words store_op slot off n st)))` by
    (Induct >> simp[clear_slot_words_def, every_state_insts_return_suffix] >>
     rpt gen_tac >> strip_tac >>
     ho_match_mp_tac every_state_insts_bind_suffix >> simp[opcode_every_emit_op_suffix] >>
     gen_tac >> ho_match_mp_tac every_state_insts_ignore_bind_suffix >>
     simp[opcode_every_emit_void_suffix]) >>
  `!prefix count st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
     EVERY (\i. P i.inst_opcode)
       (state_inst_suffix prefix_len (SND (begin_slot_loop prefix count st)))` by
    (gen_tac >> gen_tac >> simp[begin_slot_loop_def] >>
     rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
                 ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
                 CHANGED_TAC (simp[every_state_insts_fresh_label_suffix,
                   every_state_insts_fresh_var_suffix, every_state_insts_new_block_suffix,
                   every_state_insts_return_suffix, opcode_every_emit_inst_suffix,
                   opcode_every_emit_op_suffix]), gen_tac])) >>
  `!loop st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
     EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (end_slot_loop loop st)))` by
    (PairCases >> simp[end_slot_loop_def] >>
     ho_match_mp_tac every_state_insts_bind_suffix >> simp[opcode_every_emit_op_suffix] >>
     gen_tac >>
     rpt (ho_match_mp_tac every_state_insts_ignore_bind_suffix >>
          simp[opcode_every_emit_inst_suffix, every_state_insts_new_block_suffix,
               every_state_insts_return_suffix])) >>
  ho_match_mp_tac compile_store_empty_slots_ind >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> disch_tac >> simp[Once compile_store_empty_slots_def] >>
      IF_CASES_TAC >- simp[opcode_every_emit_void_suffix] >>
      Cases_on `is_abi_dynamic ce.ce_struct_fields ty` >> simp[]
      >- (Cases_on `acyclic_struct_metadata ce.ce_struct_fields` >> simp[opcode_every_emit_void_suffix] >>
          Cases_on `ty` >> gvs[opcode_every_emit_void_suffix] >>
          TRY (rename1 `ArrayT elem kind` >> Cases_on `kind` >> gvs[opcode_every_emit_void_suffix]) >>
          rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
                      ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
                      CHANGED_TAC (simp[opcode_every_emit_op_suffix]),
                      gen_tac, first_assum (fn th => irule th >> simp[] >> NO_TAC)])) >>
      IF_CASES_TAC >> simp[] >>
      rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
                  ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
                  CHANGED_TAC (simp[opcode_every_emit_op_suffix, opcode_every_emit_void_suffix]),
                  gen_tac, first_assum (fn th => irule th >> simp[] >> NO_TAC)])) >>
  conj_tac >- simp[Once compile_store_empty_slots_def, every_state_insts_return_suffix] >>
  rpt gen_tac >> strip_tac >> disch_tac >> simp[Once compile_store_empty_slots_def] >>
  ho_match_mp_tac every_state_insts_bind_suffix >> simp[opcode_every_emit_op_suffix] >>
  gen_tac >> ho_match_mp_tac every_state_insts_ignore_bind_suffix >> simp[]
QED

Theorem outcomes_free_stmt_assign_base:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!ce ty e st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists extra_root e ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) ==>
  !ce lc ty bt e.
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
  ~supported_stmt_expr_exists R (Assign (BaseTarget bt) e) /\
  ~supported_stmt_expr_exists extra_root (Assign (BaseTarget bt) e) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty (Assign (BaseTarget bt) e) st)))
  )
Proof
  strip_tac >>
  strip_tac >> drule (UNDISCH outcomes_free_get_target_ptr) >> disch_then assume_tac >>
  rpt gen_tac >>
  simp[supported_stmt_expr_exists_def, supported_assignment_exists_def] >> strip_tac >>
  `!st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
     EVERY (\i. P i.inst_opcode)
       (state_inst_suffix prefix_len (SND (compile_expr ce (expr_type e) e st)))` by
    (rpt strip_tac >> first_assum irule >> simp[] >> first_assum ACCEPT_TAC) >>
  `!st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
     EVERY (\i. P i.inst_opcode)
       (state_inst_suffix prefix_len (SND (compile_get_target_ptr compile_expr ce bt st)))` by
    (rpt strip_tac >> first_assum irule >> simp[] >> first_assum ACCEPT_TAC) >>
  simp[Once compile_stmt_def] >> IF_CASES_TAC
  >- (ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac >- simp[] >>
      PairCases >> simp[] >>
      IF_CASES_TAC >- simp[c7 [outcomes_free_imm_store] outcomes_free_compile_store_at_loc] >>
      IF_CASES_TAC >> simp[CONJUNCT1 (b7 outcomes_free_clear_slots_mutual)]) >>
  ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac >- simp[] >>
  gen_tac >> ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
  >- (IF_CASES_TAC >> simp[every_state_insts_return_suffix,
        c7 [outcomes_free_unwrap_value, outcomes_free_alloc_buffer_suffix,
            outcomes_free_store_memory] outcomes_free_snapshot]) >>
  gen_tac >> ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac >- simp[] >>
  gen_tac >> simp[fragFuelTheory.comp_bind_return] >>
  ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
  >- simp[b7 outcomes_free_unwrap_value] >>
  gen_tac >> Cases_on `FST (SND tgt_result)` >> simp[opcode_every_emit_void_suffix,
    c7 [outcomes_free_alloc_buffer_suffix, outcomes_free_store_memory,
        outcomes_free_typed_copy, outcomes_free_copy_memory_suffix,
        outcomes_free_store_slots_mutual, outcomes_free_imm_store,
        outcomes_free_store_immutable_bytestring, outcomes_free_imm_store_words]
       outcomes_free_compile_assign_value]
QED

Theorem opcode_every_stmt_assign_base:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!ce ty e st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists extra_root e ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) ==>
  !ce lc ty bt e.
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
  ~supported_stmt_expr_exists R (Assign (BaseTarget bt) e) /\
  ~supported_stmt_expr_exists extra_root (Assign (BaseTarget bt) e) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty (Assign (BaseTarget bt) e) st)))
  )
Proof
  strip_tac >> match_mp_tac outcomes_free_stmt_assign_base >> simp[] >>
  rpt strip_tac >> first_x_assum irule >> simp[]
QED

Theorem outcomes_free_stmt_assign_tuple:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!ce ty e st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists extra_root e ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) ==>
  !ce lc ty targets e.
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
  ~supported_stmt_expr_exists R (Assign (TupleTarget targets) e) /\
  ~supported_stmt_expr_exists extra_root (Assign (TupleTarget targets) e) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty (Assign (TupleTarget targets) e) st)))
  )
Proof
  strip_tac >>
  strip_tac >> drule (UNDISCH outcomes_free_tuple_unpack_from_expr) >> disch_then assume_tac >>
  rpt gen_tac >> simp[supported_stmt_expr_exists_def, supported_assignment_exists_def] >>
  strip_tac >> simp[Once compile_stmt_def] >>
  ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac >- metis_tac[] >>
  gen_tac >> ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
  >- simp[(b7 outcomes_free_unwrap_value)] >> metis_tac[]
QED

Theorem opcode_every_stmt_assign_tuple:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!ce ty e st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists extra_root e ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) ==>
  !ce lc ty targets e.
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
  ~supported_stmt_expr_exists R (Assign (TupleTarget targets) e) /\
  ~supported_stmt_expr_exists extra_root (Assign (TupleTarget targets) e) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty (Assign (TupleTarget targets) e) st)))
  )
Proof
  strip_tac >> match_mp_tac outcomes_free_stmt_assign_tuple >> simp[] >>
  rpt strip_tac >> first_x_assum irule >> simp[]
QED

Theorem outcomes_free_stmt_augassign:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!ce ty e st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists extra_root e ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) ==>
  !ce lc ty vt bt bop e.
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
  ~supported_stmt_expr_exists R (AugAssign vt bt bop e) /\
  ~supported_stmt_expr_exists extra_root (AugAssign vt bt bop e) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty (AugAssign vt bt bop e) st)))
  )
Proof
  strip_tac >>
  strip_tac >> drule (UNDISCH outcomes_free_get_target_ptr) >> disch_then assume_tac >>
  rpt gen_tac >> simp[supported_stmt_expr_exists_def] >> strip_tac >>
  simp[Once compile_stmt_def] >>
  ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac >- metis_tac[] >>
  gen_tac >> ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
  >- simp[every_state_insts_return_suffix] >>
  gen_tac >> ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
  >- simp[every_state_insts_return_suffix] >> gen_tac >>
  Cases_on `dst_loc_opt` >- simp[opcode_every_emit_void_suffix] >>
  rename1 `SOME loc` >> Cases_on `loc` >>
  simp[] >>
  simp[Once comp_bind_def, comp_return_def] >>
  simp[Once comp_bind_def, comp_return_def] >>
  qid_spec_tac `st` >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    gen_tac, CHANGED_TAC (simp[every_state_insts_return_suffix,
      opcode_every_emit_op_suffix, opcode_every_emit_void_suffix, (b7 outcomes_free_binop),
      (b7 outcomes_free_ptr_load_suffix), (b7 outcomes_free_ptr_store)]),
    qid_spec_tac `st` >> ho_match_mp_tac every_state_insts_lower_value >>
      simp[(b7 outcomes_free_unwrap_value)]]) >> metis_tac[]
QED

Theorem opcode_every_stmt_augassign:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!ce ty e st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists extra_root e ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) ==>
  !ce lc ty vt bt bop e.
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
  ~supported_stmt_expr_exists R (AugAssign vt bt bop e) /\
  ~supported_stmt_expr_exists extra_root (AugAssign vt bt bop e) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty (AugAssign vt bt bop e) st)))
  )
Proof
  strip_tac >> match_mp_tac outcomes_free_stmt_augassign >> simp[] >>
  rpt strip_tac >> first_x_assum irule >> simp[]
QED

Theorem outcomes_free_recheck_target:
  (!opc. MEM opc [ADD; MLOAD; SLOAD; TLOAD; ILOAD; DLOAD; CALLDATALOAD; LT; ASSERT] ==> P opc) ==>
  !ancestors ce st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_recheck_target ce ancestors st)))
Proof
  simp[DISJ_IMP_THM, FORALL_AND_THM] >> strip_tac >> Induct >>
  simp[compile_recheck_target_def, every_state_insts_return_suffix] >>
  PairCases >> simp[compile_recheck_target_def] >> gen_tac >>
  ho_match_mp_tac every_state_insts_bind_suffix >> simp[outcomes_free_ptr_load_suffix] >>
  gen_tac >> ho_match_mp_tac every_state_insts_bind_suffix >> simp[opcode_every_emit_op_suffix] >>
  gen_tac >> ho_match_mp_tac every_state_insts_ignore_bind_suffix >> simp[opcode_every_emit_void_suffix]
QED

Theorem outcomes_free_target_reference[local]:
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_get_target_ptr compile_expr ce target st))) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_target_reference compile_expr ce target st)))
Proof
  simp[compile_get_target_ptr_def, comp_bind_def, comp_return_def, pairTheory.ELIM_UNCURRY]
QED

Theorem outcomes_free_stmt_append:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!ce ty e st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists extra_root e ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) ==>
  !ce lc ty target e.
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
  ~supported_stmt_expr_exists R (Append target e) /\
  ~supported_stmt_expr_exists extra_root (Append target e) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty (Append target e) st)))
  )
Proof
  strip_tac >>
  strip_tac >> rpt gen_tac >> simp[supported_stmt_expr_exists_def] >> strip_tac >>
  simp[Once compile_stmt_def] >>
  ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
  >- (rpt strip_tac >> irule outcomes_free_target_reference >>
      irule (UNDISCH outcomes_free_get_target_ptr) >>
      conj_tac >- (qexists_tac `R` >> simp[] >> metis_tac[]) >> simp[]) >>
  Cases >> simp[pairTheory.UNCURRY, LET_THM] >>
  ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
  >- metis_tac[] >>
  gen_tac >> ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
  >- simp[b7 outcomes_free_unwrap_value] >>
  gen_tac >> ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac
  >- (IF_CASES_TAC >> simp[every_state_insts_return_suffix, (b7 outcomes_free_recheck_target)]) >>
  ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
  >- (IF_CASES_TAC >> qid_spec_tac `st` >>
      rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
        ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
        gen_tac, CHANGED_TAC (simp[every_state_insts_return_suffix,
          (b7 outcomes_free_unwrap_value),
          (b7 outcomes_free_alloc_buffer_suffix), (b7 outcomes_free_store_memory)])])) >>
  gen_tac >> ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
  >- simp[every_state_insts_return_suffix] >> gen_tac >>
  simp[(c7 [outcomes_free_store_memory, outcomes_free_store_slots_mutual] outcomes_free_dynarray_append)]
QED

Theorem outcomes_free_stage_extend_source[local]:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !ce src src_ty elem st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (stage_extend_source ce src src_ty elem st)))
Proof
  strip_tac >> ntac 4 gen_tac >> Cases_on `src_ty = elem` >>
  simp_tac bool_ss [stage_extend_source_def, LET_THM, compile_alloc_dynamic_def,
    begin_slot_loop_def, end_slot_loop_def, comp_ignore_bind_def, comp_bind_assoc,
    fragFuelTheory.comp_bind_return, pairTheory.UNCURRY] >> simp_tac (srw_ss()) [] >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    gen_tac, disch_tac, irule every_state_insts_bind_suffix >> conj_tac,
    CHANGED_TAC (simp[ASSUME base7_tm, opcode_every_emit_op_suffix, opcode_every_emit_void_suffix,
      opcode_every_emit_inst_suffix, every_state_insts_return_suffix, every_state_insts_fresh_label_suffix,
      every_state_insts_new_block_suffix, every_state_insts_fresh_var_suffix, b7 outcomes_free_copy_memory_dynamic,
      b7 (cj 1 outcomes_free_typed_copy)])])
QED

Theorem outcomes_free_compile_extend_array[local]:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !ce dst loc elem cap src_ty vv st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_extend_array ce dst loc elem cap src_ty vv st)))
Proof
  strip_tac >> ntac 7 gen_tac >> Cases_on `loc` >>
  simp_tac bool_ss [compile_extend_array_def, LET_THM, data_location_case_def] >>
  rpt (FIRST [ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac, gen_tac, disch_tac, irule every_state_insts_bind_suffix >> conj_tac,
    CHANGED_TAC (simp[ASSUME base7_tm, opcode_every_emit_op_suffix, opcode_every_emit_void_suffix,
      every_state_insts_return_suffix, b7 outcomes_free_unwrap_value, b7 outcomes_free_ptr_load_suffix,
      b7 outcomes_free_ptr_store, b7 outcomes_free_copy_memory_dynamic,
      b7 outcomes_free_stage_extend_source, b7 (cj 3 outcomes_free_store_slots_mutual),
      c7 [outcomes_free_ptr_load_suffix, outcomes_free_ptr_store] outcomes_free_word_copy_base_suffix])]) >>
  irule (UNDISCH outcomes_free_stage_extend_source) >> simp[]
QED

Theorem outcomes_free_stmt_extend:
  (!opc. opc <> CALL /\ opc <> STATICCALL /\ opc <> DELEGATECALL /\
         opc <> CREATE /\ opc <> CREATE2 /\ opc <> INVOKE /\
         opc <> RETURNDATACOPY /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!ce ty e st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists extra_root e ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) ==>
  !ce lc ty target e.
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
  ~supported_stmt_expr_exists R (Extend target e) /\
  ~supported_stmt_expr_exists extra_root (Extend target e) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty (Extend target e) st)))
  )
Proof
  strip_tac >>
  strip_tac >> rpt gen_tac >> simp[supported_stmt_expr_exists_def] >> strip_tac >>
  simp[Once compile_stmt_def] >>
  ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
  >- (rpt strip_tac >> irule outcomes_free_target_reference >>
      irule (UNDISCH outcomes_free_get_target_ptr) >>
      conj_tac >- (qexists_tac `R` >> simp[] >> metis_tac[]) >> simp[]) >>
  PairCases >> simp[pairTheory.UNCURRY, LET_THM] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[ASSUME base7_tm, opcode_every_emit_void_suffix]) >>
  (ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
   >- metis_tac[] >> gen_tac >>
   simp[UNDISCH outcomes_free_compile_extend_array, b7 outcomes_free_recheck_target,
     every_state_insts_ignore_bind_suffix, every_state_insts_return_suffix])
QED

Theorem opcode_every_stmt_append:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (
  (!ce ty e st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_expr_exists R e /\
    ~supported_expr_exists extra_root e ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) ==>
  !ce lc ty target e.
  (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
    EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                 ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
  ~supported_stmt_expr_exists R (Append target e) /\
  ~supported_stmt_expr_exists extra_root (Append target e) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
  EVERY (\i. P i.inst_opcode)
    (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty (Append target e) st)))
  )
Proof
  strip_tac >> match_mp_tac outcomes_free_stmt_append >> simp[] >>
  rpt strip_tac >> first_x_assum irule >> simp[]
QED
