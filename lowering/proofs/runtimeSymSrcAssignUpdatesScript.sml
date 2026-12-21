Theory runtimeSymSrcAssignUpdates
Ancestors
  runtimeSymSrcInterfaces runtimeSymSrcEmission runtimeSymSrcContext stmtLowering compileEnv
  context venomInst supportedStmts supportedStmtTraverse supportedExprs
  runtimeSymSrcExpressions runtimeSymSrcPrimitives runtimeSymSrcTargetDomains
  runtimeSymSrcContextComplete[qualified]
  runtimeSymSrcGeneratorContracts supportedExprTraverse exprLowering list

(* Boundary ledger: target-pointer and lower_value belong to C1.1.3's
   guarded expression interfaces; binop to its expression primitives.
   These are literal selected-call contracts, not compile_stmt assumptions. *)
Theorem runtime_sym_stmt_augassign:
  (!s op loc pt s'. runtime_sym_env tops ce /\
    (supported_target tops bindings bt \/ supported_aug_target tops bindings bt) /\
    ~supported_target_exists is_self_code bt /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_get_target_ptr compile_expr ce bt s = ((op,loc,pt),s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand op) /\
  (!s op s'. runtime_sym_env tops ce /\ supported_expr tops e /\
    ~supported_expr_exists is_self_code e /\
    EVERY runtime_sym_inst (state_insts s) /\
    lower_value compile_expr ce target_ty e s = (op,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand op) /\
  (!x y bl el s op s'. ~is_label_operand x /\ ~is_label_operand y /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_binop bop x y target_ty bl el s = (op,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand op) ==>
  runtime_sym_stmt_contract tops bindings compile_stmt ce lc ty
    (AugAssign target_ty bt bop e)
Proof
  disch_then (CONJUNCTS_THEN2 (mk_asm "target")
    (CONJUNCTS_THEN2 (mk_asm "rhs") (mk_asm "binop"))) >>
  pure_rewrite_tac[runtime_sym_stmt_contract_def, supported_stmt_def,
    supported_stmt_expr_exists_def] >> rpt strip_tac >>
  qpat_x_assum `compile_stmt _ _ _ _ _ = _` mp_tac >>
  simp[Once compile_stmt_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  PairCases_on `tgt_result` >>
  asm "target" (drule_at (Pat `compile_get_target_ptr _ _ _ _ = _`)) >>
  simp[] >> strip_tac >>
  `!b. ce.ce_imm_alloca = SOME b ==> ~is_label_operand b` by fs[runtime_sym_env_def] >>
  Cases_on `tgt_result1` >> gvs[]
  >>~- ([`emit_void INVALID [] _ = _`],
    drule_at (Pat `emit_void _ _ _ = _`) runtime_sym_emit_void >> simp[]) >>
  rename1 `SOME loc` >> Cases_on `loc` >>
  gvs[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  FIRST [
    (drule_all runtime_sym_ptr_load >> strip_tac),
    (drule_at (Pat `emit_op _ _ _ = _`) runtime_sym_emit_op >> simp[] >> strip_tac)] >>
  asm "rhs" drule_all >> strip_tac >>
  asm "binop" drule_all >> strip_tac >>
  FIRST [
    (drule_all runtime_sym_ptr_store >> simp[]),
    (drule_at (Pat `emit_void _ _ _ = _`) runtime_sym_emit_void >> simp[])]
QED

Theorem append_expr_contract[local]:
  !ce ty e. runtime_sym_expr_contract tops compile_expr ce ty e
Proof
  mp_tac runtime_sym_expression_contracts >> simp[runtime_sym_generators]
QED

Theorem append_reference_projection[local]:
  compile_target_reference compile_expr ce bt s = (((op,loc,pt),ancs),s') ==>
  compile_get_target_ptr compile_expr ce bt s = ((op,loc,pt),s')
Proof
  simp[compile_get_target_ptr_def, comp_bind_def, comp_return_def]
QED

Theorem append_prefix_runtime[local]:
  runtime_sym_env tops ce /\
  EVERY (\e. supported_pure_expr tops e /\ ~supported_expr_exists is_self_code e)
    (target_indices bt) /\
  EVERY runtime_sym_inst (state_insts s) /\
  compile_target_reference compile_expr ce bt s = (((op,loc,pt),ancs),s') ==>
  EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand op
Proof
  strip_tac >> drule append_reference_projection >>
  disch_then (mp_then Any mp_tac
    (REWRITE_RULE [runtime_sym_target_ptr_clause_def] runtime_sym_closed_target_ptr)) >>
  simp[append_expr_contract, supported_target_exists_indices, EXISTS_MEM] >>
  fs[EVERY_MEM] >> metis_tac[runtime_sym_pure_occurrence_domain]
QED

Theorem append_index_runtime[local]:
  runtime_sym_env tops ce /\ supported_pure_expr tops e /\
  ~supported_expr_exists is_self_code e /\ EVERY runtime_sym_inst (state_insts s) /\
  lower_value compile_expr ce (expr_type e) e s = (op,s') ==>
  EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand op
Proof
  strip_tac >>
  qpat_assum `lower_value _ _ _ _ _ = _` (mp_then Any mp_tac
    (REWRITE_RULE [runtime_sym_lower_value_clause_def] runtime_sym_closed_lower_value)) >>
  simp[append_expr_contract, supported_expr_def] >> metis_tac[]
QED

(* The projected pointer contract does not describe the captured ancestors.
   Prove their operand invariant independently for the overlap recheck. *)
Theorem append_reference_captures[local]:
  !bt s op loc pt ancs s'.
    runtime_sym_env tops ce /\
    EVERY (\e. supported_pure_expr tops e /\ ~supported_expr_exists is_self_code e)
      (target_indices bt) /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_target_reference compile_expr ce bt s = (((op,loc,pt),ancs),s') ==>
    EVERY (\(a,i,l). ~is_label_operand a /\ ~is_label_operand i) ancs
Proof
  measureInduct_on `base_assignment_target_size bt` >>
  Cases_on `bt` >> simp[target_indices_def, EVERY_APPEND] >> rpt strip_tac
  >- (qpat_x_assum `compile_target_reference _ _ _ _ = _` mp_tac >>
      simp[compile_target_reference_def] >>
      rename1 `FLOOKUP ce.ce_vars id` >>
      namedCases_on `FLOOKUP ce.ce_vars id` ["", "binding"]
      >- simp[comp_return_def] >> Cases_on `binding` >> simp[comp_return_def])
  >- (qpat_x_assum `compile_target_reference _ _ _ _ = _` mp_tac >>
      simp[compile_target_reference_def] >>
      rename1 `FLOOKUP ce.ce_module_vars id` >>
      namedCases_on `FLOOKUP ce.ce_module_vars id` ["", "binding"]
      >- simp[comp_return_def] >> Cases_on `binding` >> simp[comp_return_def]) >>
  (rename1 `compile_target_reference compile_expr ce (SubscriptTarget bt _) st = _` ORELSE
   rename1 `compile_target_reference compile_expr ce (AttributeTarget bt _) st = _`) >>
  Cases_on `compile_target_reference compile_expr ce bt st` >>
  rename1 `compile_target_reference compile_expr ce bt st = (ref,sp)` >>
  PairCases_on `ref` >>
  qpat_x_assum `!child. base_assignment_target_size child < _ ==> _`
    (qspec_then `bt` mp_tac) >> simp[] >> disch_then drule_all >> strip_tac
  >- (drule_all append_prefix_runtime >> strip_tac >>
      qpat_x_assum `compile_target_reference _ _ (SubscriptTarget _ _) _ = _` mp_tac >>
      simp[compile_target_reference_def, comp_bind_def, comp_return_def] >>
      namedCases_on `ref2` ["", "pty"]
      >- (simp[comp_bind_def, comp_return_def] >>
          rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[]) >>
      namedCases_on `pty` ["kt vt", "fty"]
      >- (simp[comp_bind_def, comp_return_def] >>
          rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[]) >>
      Cases_on `fty` >> simp[comp_bind_def, comp_return_def] >>
      rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[EVERY_APPEND] >>
      IF_CASES_TAC >> simp[EVERY_APPEND] >>
      drule_all append_index_runtime >> simp[]) >>
  qpat_x_assum `compile_target_reference _ _ (AttributeTarget _ _) _ = _` mp_tac >>
  simp[compile_target_reference_def, comp_bind_def, comp_return_def] >>
  (pairarg_tac >> simp[]) >> strip_tac >> gvs[]
QED

Theorem append_target_domains[local]:
  supported_append_target tops bt /\ ~supported_target_exists is_self_code bt ==>
  EVERY (\e. supported_pure_expr tops e /\ ~supported_expr_exists is_self_code e)
    (target_indices bt)
Proof
  Cases_on `bt` >>
  simp[supported_append_target_def, target_indices_def,
       supported_target_exists_indices, EXISTS_MEM, EVERY_MEM] >> metis_tac[]
QED

Theorem append_recheck_runtime[local]:
  !ancs s u s'.
    (!b. ce.ce_imm_alloca = SOME b ==> ~is_label_operand b) /\
    EVERY (\(a,i,l). ~is_label_operand a /\ ~is_label_operand i) ancs /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_recheck_target ce ancs s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')
Proof
  Induct >- simp[compile_recheck_target_def, comp_return_def] >>
  gen_tac >> PairCases_on `h` >> simp[] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_recheck_target _ (_::_) _ = _` mp_tac >>
  simp[compile_recheck_target_def, comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >>
  drule_all runtime_sym_ptr_load >> strip_tac >>
  qpat_assum `emit_op LT _ _ = _` (mp_then Any mp_tac runtime_sym_emit_op) >>
  simp[] >> strip_tac >>
  qpat_assum `emit_void ASSERT _ _ = _` (mp_then Any mp_tac runtime_sym_emit_void) >>
  simp[] >> strip_tac >> first_x_assum drule_all >> simp[]
QED

Theorem append_recheck_if_runtime[local]:
  (!b. ce.ce_imm_alloca = SOME b ==> ~is_label_operand b) /\
  EVERY (\(a,i,l). ~is_label_operand a /\ ~is_label_operand i) ancs /\
  EVERY runtime_sym_inst (state_insts s) /\
  (if overlap then compile_recheck_target ce ancs else comp_return ()) s = (u,s') ==>
  EVERY runtime_sym_inst (state_insts s')
Proof
  Cases_on `overlap` >> simp[comp_return_def] >> metis_tac[append_recheck_runtime]
QED

Theorem runtime_sym_stmt_append:
  (!s op loc pt s'. runtime_sym_env tops ce /\ supported_append_target tops target /\
    ~supported_target_exists is_self_code target /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_get_target_ptr compile_expr ce target s = ((op,loc,pt),s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand op) /\
  (!t s op s'. runtime_sym_env tops ce /\ supported_expr tops val_e /\
    ~supported_expr_exists is_self_code val_e /\
    EVERY runtime_sym_inst (state_insts s) /\
    lower_value compile_expr ce t val_e s = (op,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand op) /\
  (!n s b s'. EVERY runtime_sym_inst (state_insts s) /\
    compile_alloc_buffer n s = (b,s') ==>
    EVERY runtime_sym_inst (state_insts s') /\ ~is_label_operand b.buf_operand) /\
  (!v d dt st s u s'. ~is_label_operand v /\ ~is_label_operand d /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_store_memory ce v d dt st s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) /\
  (!base v ws es et st cap prim loc s u s'.
    ~is_label_operand base /\ ~is_label_operand v /\
    (!b. ce.ce_imm_alloca = SOME b ==> ~is_label_operand b) /\
    EVERY runtime_sym_inst (state_insts s) /\
    compile_dynarray_append ce base v ws es et st cap prim loc s = (u,s') ==>
    EVERY runtime_sym_inst (state_insts s')) ==>
  runtime_sym_stmt_contract tops bindings compile_stmt ce lc ty (Append target val_e)
Proof
  disch_then (CONJUNCTS_THEN2 (mk_asm "base")
    (CONJUNCTS_THEN2 (mk_asm "value")
      (CONJUNCTS_THEN2 (mk_asm "alloc")
        (CONJUNCTS_THEN2 (mk_asm "store") (mk_asm "append"))))) >>
  pure_rewrite_tac[runtime_sym_stmt_contract_def, supported_stmt_def,
    supported_stmt_expr_exists_def] >> rpt strip_tac >> gvs[] >>
  `supported_expr tops val_e` by
    simp[supported_expr_def] >>
  qpat_x_assum `compile_stmt _ _ _ _ _ = _` mp_tac >>
  simp[Once compile_stmt_def, LET_THM, comp_bind_def, comp_ignore_bind_def,
    comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  PairCases_on `result` >>
  drule append_reference_projection >> strip_tac >>
  asm "base" drule_all >> strip_tac >>
  drule_all append_target_domains >> strip_tac >>
  drule_all append_reference_captures >> strip_tac >>
  `!b. ce.ce_imm_alloca = SOME b ==> ~is_label_operand b` by fs[runtime_sym_env_def] >>
  qmatch_asmsub_abbrev_tac `compile_expr ce arg_ty val_e` >>
  qpat_x_assum `comp_bind (compile_expr _ _ _) _ _ = _` mp_tac >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  rename1 `compile_expr ce arg_ty val_e cs' = (arg_vv,cv)` >>
  rename1 `unwrap_value ce arg_vv cv = (raw,cr)` >>
  `lower_value compile_expr ce arg_ty val_e cs' = (raw,cr)` by
    simp[lower_value_def, comp_bind_def] >>
  asm "value" drule_all >> strip_tac >>
  `runtime_sym_value arg_vv` by
    (qpat_assum `compile_expr ce arg_ty val_e cs' = (arg_vv,cv)`
       (mp_then Any (qspec_then `tops` mp_tac)
          (REWRITE_RULE [runtime_sym_expr_contract_def] append_expr_contract)) >>
     simp[]) >>
  qunabbrev_tac `arg_ty` >>
  drule_all append_recheck_if_runtime >> strip_tac >>
  Cases_on `is_word_type
    (case result2 of SOME (ValPT (ArrayT t _)) => t | _ => BaseT (UintT 256))` >>
  gvs[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[])
  >- (asm "append" drule_all >> simp[]) >>
  asm "alloc" drule_all >> strip_tac >>
  drule_all runtimeSymSrcContextCompleteTheory.runtime_sym_unwrap_value >> strip_tac >>
  asm "store" drule_all >> strip_tac >>
  asm "append" drule_all >> simp[]
QED
