Theory runtimeSymSrcAssignConstructors
Ancestors
  runtimeSymSrcInterfaces runtimeSymSrcEmission stmtLowering compileEnv
  supportedStmts supportedStmtTraverse context venomInst stackPlanTypes
  runtimeSymSrcBlockEmission runtimeSymSrcContextCopy

(* Ledger: expression callbacks belong to C1.1.4; unwrap and snapshot to
   C1.1.3.2. Local alloca, assign-value, store-at-location and tuple-unpack
   implications are discharged by the assignment/statement joins. *)
Theorem runtime_sym_stmt_annassign:
  runtime_sym_expr_contract tops compile_expr ce (expr_type e) e /\
  (!s s'. EVERY runtime_sym_inst (state_insts s) /\
    emit_local_alloca ce id s = ((),s') ==>
    EVERY runtime_sym_inst (state_insts s')) /\
  (!v s op s'. runtime_sym_env tops ce /\ runtime_sym_value v /\ EVERY runtime_sym_inst (state_insts s) /\
    unwrap_value ce v s = (op,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand op) /\
  (!d loc v prim sl dt st n s u s'.
    ~is_label_operand d /\ ~is_label_operand v /\
    (!b. ce.ce_imm_alloca = SOME b ==> ~is_label_operand b) /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_assign_value ce d loc v prim sl dt st n s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) ==>
  runtime_sym_stmt_contract tops bindings compile_stmt ce lc ty (AnnAssign id vtyp e)
Proof
  strip_tac >> simp[runtime_sym_stmt_contract_def] >> rpt strip_tac >>
  fs[supported_stmt_def, supported_stmt_expr_exists_def] >>
  (qpat_x_assum `compile_stmt _ _ _ _ _ = _` mp_tac >>
  simp[Once compile_stmt_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >>
  rename1 `emit_local_alloca ce id s = (u,sa)` >> Cases_on `u` >>
  first_assum drule_all >> strip_tac >>
  fs[runtime_sym_expr_contract_def] >>
  qpat_x_assum `!s v s'. _` drule_all >> strip_tac >>
  qpat_x_assum `!d loc v prim sl dt st n s s'. _` (mk_asm "assign") >>
  Cases_on `has_length_word vtyp /\ is_empty_value_expr e` >> simp[]
  >- (rpt strip_tac >>
      Cases_on `FLOOKUP ce.ce_vars id` >> gvs[comp_return_def]
      >- (drule_at (Pat `emit_void _ _ _ = _`) runtime_sym_emit_void >> simp[]) >>
      Cases_on `x` >> gvs[] >>
      drule_at (Pat `emit_void _ _ _ = _`) runtime_sym_emit_void >>
      simp[is_label_operand_def] >>
      metis_tac[runtime_sym_env_local, runtime_sym_loc_def]) >>
  qpat_x_assum `~(has_length_word _ /\ _)` kall_tac >>
  pairarg_tac >> simp[] >> rpt strip_tac >>
  first_assum drule_all >> strip_tac >>
  Cases_on `FLOOKUP ce.ce_vars id` >> gvs[]
  >- (drule_at (Pat `emit_void _ _ _ = _`) runtime_sym_emit_void >> simp[]) >>
  (Cases_on `x` >> gvs[])
  >>~- ([`emit_void INVALID [] _ = _`],
        drule_at (Pat `emit_void _ _ _ = _`) runtime_sym_emit_void >> simp[]) >>
  `~is_label_operand (Lit 0w)` by simp[is_label_operand_def] >>
  imp_res_tac runtime_sym_env_local >>
  fs[runtime_sym_loc_def, runtime_sym_env_def] >>
  asm "assign" (drule_at (Pat `compile_assign_value _ _ _ _ _ _ _ _ _ _ = _`)) >>
  simp[is_label_operand_def])
QED

Theorem runtime_sym_stmt_tupleassign:
  runtime_sym_expr_contract tops compile_expr ce (expr_type e) e /\
  (!v s op s'. runtime_sym_env tops ce /\ runtime_sym_value v /\ EVERY runtime_sym_inst (state_insts s) /\
    unwrap_value ce v s = (op,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand op) /\
  (!st mem op s u s'.
    runtime_sym_env tops ce /\
    supported_assignment tops bindings (TupleTarget targets) e /\
    ~supported_assignments_exists is_self_code targets /\
    ~is_label_operand op /\
    (!b. ce.ce_imm_alloca = SOME b ==> ~is_label_operand b) /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_tuple_unpack ce st mem targets op s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) ==>
  runtime_sym_stmt_contract tops bindings compile_stmt ce lc ty
    (Assign (TupleTarget targets) e)
Proof
  strip_tac >> simp[runtime_sym_stmt_contract_def] >> rpt strip_tac >>
  fs[supported_stmt_def, supported_assignment_def,
     supported_stmt_expr_exists_def, supported_assignment_exists_def,
     runtime_sym_expr_contract_def] >>
  qpat_x_assum `compile_stmt _ _ _ _ _ = _` mp_tac >>
  simp[Once compile_stmt_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >> strip_tac >>
  qpat_x_assum `!s v s'. _` drule_all >> strip_tac >>
  first_assum drule_all >> strip_tac >>
  fs[runtime_sym_env_def] >>
  first_assum (drule_at (Pat `compile_tuple_unpack _ _ _ _ _ _ = _`)) >>
  simp[supported_assignment_def, runtime_sym_env_def]
QED

Theorem runtime_sym_begin_slot_loop_clear[local]:
  ~is_label_operand count_op /\ EVERY runtime_sym_inst (state_insts s) /\
  begin_slot_loop prefix count_op s = ((counter,cond_lbl,exit_lbl),s') ==>
  EVERY runtime_sym_inst (state_insts s') /\ runtime_sym_label cond_lbl
Proof
  simp[begin_slot_loop_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  imp_res_tac runtime_sym_fresh_label >> imp_res_tac runtime_sym_fresh_var >>
  drule_at (Pat `emit_inst ASSIGN _ _ _ = _`) runtime_sym_assign >>
  simp[is_label_operand_def] >> strip_tac >>
  drule_all runtime_sym_jump >> strip_tac >>
  imp_res_tac runtime_sym_new_block_result >>
  qpat_x_assum `emit_op LT _ _ = _` (mp_then Any mp_tac runtime_sym_emit_op_result) >>
  simp[is_label_operand_def] >> strip_tac >>
  qpat_x_assum `emit_op ISZERO _ _ = _` (mp_then Any mp_tac runtime_sym_emit_op_result) >>
  simp[] >> strip_tac >>
  drule_all runtime_sym_jnz >> simp[]
QED

Theorem runtime_sym_end_slot_loop_clear[local]:
  runtime_sym_label cond_lbl /\ EVERY runtime_sym_inst (state_insts s) /\
  end_slot_loop (counter,cond_lbl,exit_lbl) s = (u,s') ==>
  EVERY runtime_sym_inst (state_insts s')
Proof
  simp[end_slot_loop_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  drule runtime_sym_emit_op_result >>
  simp[is_label_operand_def] >> strip_tac >>
  drule_all runtime_sym_assign >> strip_tac >>
  drule_all runtime_sym_jump >> strip_tac >>
  imp_res_tac runtime_sym_new_block_result >> simp[]
QED

Theorem runtime_sym_clear_slot_words[local]:
  !n off s u s'.
    ~is_label_operand slot /\ store_op <> CODESIZE /\ store_op <> CODECOPY /\
    EVERY runtime_sym_inst (state_insts s) /\
    clear_slot_words store_op slot off n s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')
Proof
  Induct >> simp[clear_slot_words_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt gen_tac >> rpt (pairarg_tac >> simp[]) >> strip_tac >>
  drule runtime_sym_emit_op_result >>
  simp[is_label_operand_def] >> strip_tac >>
  drule_at (Pat `emit_void _ _ _ = _`) runtime_sym_emit_void >>
  simp[is_label_operand_def] >> strip_tac >>
  first_x_assum irule >> metis_tac[]
QED

Theorem runtime_sym_clear_slots_mutual[local]:
  (!c slot ty store_op s u s'.
    ~is_label_operand slot /\ store_op <> CODESIZE /\ store_op <> CODECOPY /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_store_empty_slots c slot ty store_op s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) /\
  (!c slot tys off store_op s u s'.
    ~is_label_operand slot /\ store_op <> CODESIZE /\ store_op <> CODECOPY /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_clear_slot_members c slot tys off store_op s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s'))
Proof
  ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac >>
  rpt gen_tac
  >- (disch_then (CONJUNCTS_THEN2 (mk_asm "tuple_ih")
        (CONJUNCTS_THEN2 (mk_asm "struct_ih") (mk_asm "array_ih"))) >>
      rpt strip_tac >>
      qpat_x_assum `compile_store_empty_slots _ _ _ _ _ = _` mp_tac >>
      pure_once_rewrite_tac[compile_store_empty_slots_def] >> simp[NoAsms, LET_THM] >>
      IF_CASES_TAC >> simp[]
      >- (strip_tac >> drule runtime_sym_emit_void_result >>
          simp[is_label_operand_def]) >>
      IF_CASES_TAC >> simp[]
      >- (IF_CASES_TAC >> simp[]
          >- (strip_tac >> drule_all runtime_sym_clear_slot_words >> simp[]) >>
          simp[comp_bind_def, comp_ignore_bind_def] >>
          rpt (pairarg_tac >> simp[]) >> strip_tac >>
          qmatch_asmsub_rename_tac `begin_slot_loop _ _ _ = (lp,_)` >>
          PairCases_on `lp` >> gvs[] >>
          drule_at (Pat `begin_slot_loop _ _ _ = _`) runtime_sym_begin_slot_loop_clear >>
          simp[is_label_operand_def] >> strip_tac >>
          drule runtime_sym_emit_op_result >> simp[is_label_operand_def] >> strip_tac >>
          drule runtime_sym_emit_void_result >> simp[is_label_operand_def] >> strip_tac >>
          drule_all runtime_sym_end_slot_loop_clear >> simp[]) >>
      IF_CASES_TAC >> simp[]
      >- (strip_tac >> drule runtime_sym_emit_void_result >> simp[]) >>
      Cases_on `ty` >> gvs[] >>
      TRY (strip_tac >> drule runtime_sym_emit_void_result >> simp[] >> NO_TAC)
      >- (strip_tac >> asm "tuple_ih" mp_tac >> simp[] >> metis_tac[])
      >- (CASE_TAC >> gvs[comp_bind_def, comp_ignore_bind_def] >>
          rpt (pairarg_tac >> simp[]) >> strip_tac >>
          qmatch_asmsub_rename_tac `begin_slot_loop _ (Lit (n2w n)) _ = (lp,_)` >>
          PairCases_on `lp` >> gvs[] >>
          drule_at (Pat `begin_slot_loop _ _ _ = _`) runtime_sym_begin_slot_loop_clear >>
          simp[is_label_operand_def] >> strip_tac >>
          qpat_x_assum `emit_op MUL _ _ = _` (mp_then Any mp_tac runtime_sym_emit_op_result) >>
          simp[is_label_operand_def] >> strip_tac >>
          drule runtime_sym_emit_op_result >> simp[] >> strip_tac >>
          qmatch_asmsub_rename_tac `compile_store_empty_slots _ dst elem _ _ = _` >>
          asm "array_ih" (qspecl_then [`elem`,`Fixed n`,`n`,`dst`] mp_tac) >>
          simp[] >> disch_then drule_all >> strip_tac >>
          drule_all runtime_sym_end_slot_loop_clear >> simp[]) >>
      strip_tac >> asm "struct_ih" mp_tac >> simp[] >> metis_tac[])
  >- (simp[Once compile_store_empty_slots_def, comp_return_def] >> strip_tac >> gvs[]) >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "head_ih") (mk_asm "tail_ih")) >>
  rpt strip_tac >>
  qpat_x_assum `compile_clear_slot_members _ _ _ _ _ _ = _` mp_tac >>
  simp[Once compile_store_empty_slots_def, comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >>
  drule runtime_sym_emit_op_result >> simp[is_label_operand_def] >> strip_tac >>
  asm "head_ih" drule_all >> strip_tac >>
  asm "tail_ih" drule_all >> simp[]
QED

(* The target premise is guarded by precisely the assignment domain and
   target traversal. The target family discharges it using its recursive
   expression contracts; no arbitrary PtrVar payload is assumed nonlabel. *)
Theorem runtime_sym_stmt_baseassign:
  runtime_sym_expr_contract tops compile_expr ce (expr_type e) e /\
  (!s op loc pt s'. runtime_sym_env tops ce /\
    supported_assignment tops bindings (BaseTarget bt) e /\
    ~supported_target_exists is_self_code bt /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_get_target_ptr compile_expr ce bt s = ((op,loc,pt),s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand op) /\
  (!v s op s'. runtime_sym_env tops ce /\ runtime_sym_value v /\ EVERY runtime_sym_inst (state_insts s) /\
    unwrap_value ce v s = (op,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand op) /\
  (!v s out s'. runtime_sym_env tops ce /\ runtime_sym_value v /\ EVERY runtime_sym_inst (state_insts s) /\
    compile_snapshot_vv ce T v s = (out,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ runtime_sym_value out) /\
  (!d loc v prim sl dt st n s u s'.
    ~is_label_operand d /\ ~is_label_operand v /\
    (!b. ce.ce_imm_alloca = SOME b ==> ~is_label_operand b) /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_assign_value ce d loc v prim sl dt st n s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) /\
  (!d v loc s u s'. ~is_label_operand d /\ ~is_label_operand v /\
    (!b. ce.ce_imm_alloca = SOME b ==> ~is_label_operand b) /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_store_at_loc ce.ce_imm_alloca d v loc s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) ==>
  runtime_sym_stmt_contract tops bindings compile_stmt ce lc ty
    (Assign (BaseTarget bt) e)
Proof
  disch_then (CONJUNCTS_THEN2 (mk_asm "expr")
    (CONJUNCTS_THEN2 (mk_asm "target")
    (CONJUNCTS_THEN2 (mk_asm "unwrap")
    (CONJUNCTS_THEN2 (mk_asm "snapshot")
    (CONJUNCTS_THEN2 (mk_asm "assign") (mk_asm "store")))))) >>
  simp[runtime_sym_stmt_contract_def] >> rpt strip_tac >>
  fs[supported_stmt_def, supported_stmt_expr_exists_def,
     supported_assignment_exists_def] >>
  qpat_x_assum `compile_stmt _ _ _ _ _ = _` mp_tac >>
  simp[Once compile_stmt_def] >>
  IF_CASES_TAC
  >- (qpat_x_assum `is_empty_value_expr _ /\ _` kall_tac >>
      simp[comp_bind_def] >> pairarg_tac >> simp[] >>
      PairCases_on `tgt_result` >> simp[] >> strip_tac >>
      asm "target" drule_all >> strip_tac >>
      qmatch_asmsub_abbrev_tac `has_length_word dst_ty` >>
      Cases_on `has_length_word dst_ty` >> fs[]
      >- (fs[runtime_sym_env_def] >>
          asm "store" (drule_at (Pat `compile_store_at_loc _ _ _ _ _ = _`)) >>
          simp[is_label_operand_def]) >>
      Cases_on `tgt_result1 = SOME LocTransient` >> fs[] >>
      drule_at (Pat `compile_store_empty_slots _ _ _ _ _ = _`)
        (cj 1 runtime_sym_clear_slots_mutual) >> simp[]) >>
  qpat_x_assum `~(is_empty_value_expr _ /\ _)` kall_tac >>
  simp[comp_bind_def, comp_return_def] >> pairarg_tac >> simp[] >>
  `supported_expr tops e` by fs[supported_assignment_def] >>
  asm "expr" mp_tac >> simp[runtime_sym_expr_contract_def] >>
  disch_then (drule_at (Pat `compile_expr _ _ _ _ = _`)) >> simp[] >> strip_tac >>
  Cases_on `expr_can_mutate ce (target_to_expr bt)` >> simp[]
  >- suspend "snapshot"
  >> suspend "direct"
QED

Resume runtime_sym_stmt_baseassign[snapshot]:
  pairarg_tac >> simp[] >>
  `runtime_sym_value (vv_with_type (lowered_value_type ce e) src_vv0)` by
    (Cases_on `src_vv0` >> fs[vv_with_type_def, runtime_sym_value_def]) >>
  asm "snapshot" drule_all >> strip_tac >>
  suspend "finish_snapshot"
QED

Resume runtime_sym_stmt_baseassign[direct]:
  simp[comp_return_def] >> suspend "finish_direct"
QED

Resume runtime_sym_stmt_baseassign[finish_snapshot]:
  pairarg_tac >> simp[] >> PairCases_on `tgt_result` >> simp[] >>
  pairarg_tac >> simp[] >> strip_tac >>
  asm "target" drule_all >> strip_tac >>
  asm "unwrap" drule_all >> strip_tac >>
  Cases_on `tgt_result1` >> gvs[]
  >- (drule_at (Pat `emit_void _ _ _ = _`) runtime_sym_emit_void >> simp[]) >>
  fs[runtime_sym_env_def] >>
  asm "assign" (drule_at (Pat `compile_assign_value _ _ _ _ _ _ _ _ _ _ = _`)) >> simp[]
QED

Resume runtime_sym_stmt_baseassign[finish_direct]:
  pairarg_tac >> simp[] >> PairCases_on `tgt_result` >> simp[] >>
  pairarg_tac >> simp[] >> strip_tac >>
  asm "target" drule_all >> strip_tac >>
  asm "unwrap" drule_all >> strip_tac >>
  Cases_on `tgt_result1` >> gvs[]
  >- (drule_at (Pat `emit_void _ _ _ = _`) runtime_sym_emit_void >> simp[]) >>
  fs[runtime_sym_env_def] >>
  asm "assign" (drule_at (Pat `compile_assign_value _ _ _ _ _ _ _ _ _ _ = _`)) >> simp[]
QED

Finalise runtime_sym_stmt_baseassign
