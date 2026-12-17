(* Statement preservation assembled from expression and constructor boundaries. *)
Theory ctorCallFreeStmt
Ancestors
  ctorCallFreeStmtAssign ctorCallFreeStmtEffects ctorCallFreeStmtControl
  stmtLowering exprLowering supportedExprTraverse supportedStmtTraverse
  e2eDeployDefs loweringShapeDefs loweringShapeProps venomInst
  ctorCallFreeRules ctorCallFreeStmtStorage list pair context emitHelper compileEnv


fun use_expr rule =
  qpat_assum `!ce ty e st. _ /\ ~supported_expr_exists R e /\
    ~supported_expr_exists extra_root e ==> _`
    (fn th => irule (MATCH_MP rule th));

Theorem every_state_insts_declare_stmt_local_bind[local]:
  (!ce' st. ce'.ce_func_defaults = ce.ce_func_defaults ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (f ce' st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (comp_bind (declare_stmt_local ce s) f st)))
Proof
  strip_tac >> Cases_on `s` >> Cases_on `ce.ce_alloca_locals` >>
  simp[declare_stmt_local_def, declare_local_def, comp_bind_def,
       comp_return_def, fresh_var_def] >>
  rpt strip_tac >> first_x_assum irule >>
  fs[state_inst_suffix_def, state_insts_def, all_blocks_def]
QED

Theorem outcomes_free_stmt_stmts_size[local]:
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
  !n.
  (!s. 2 * stmt_size s + 2 <= n ==> !ce lc ty st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_stmt_expr_exists R s /\
    ~supported_stmt_expr_exists extra_root s ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty s st)))) /\
  (!ss. 2 * list_size stmt_size ss + 1 <= n ==> !ce lc ty st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_stmts_expr_exists R ss /\
    ~supported_stmts_expr_exists extra_root ss ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_stmts ce lc ty ss st))))
  )
Proof
  strip_tac >>
  strip_tac >> completeInduct_on `n` >> conj_tac
  >- suspend "stmt"
  >> suspend "stmts"
QED

Resume outcomes_free_stmt_stmts_size[stmt]:
  gen_tac >> strip_tac >> Cases_on `s`
  >~ [`compile_stmt _ _ _ Pass`] >- simp[Once compile_stmt_def, every_state_insts_return_suffix]
  >~ [`compile_stmt _ _ _ Continue`] >- (rpt gen_tac >> Cases_on `lc` >>
    simp[Once compile_stmt_def, opcode_every_emit_inst_suffix, every_state_insts_ignore_bind_suffix, every_state_insts_return_suffix])
  >~ [`compile_stmt _ _ _ Break`] >- (rpt gen_tac >> Cases_on `lc` >>
    simp[Once compile_stmt_def, opcode_every_emit_inst_suffix, every_state_insts_ignore_bind_suffix, every_state_insts_return_suffix])
  >~ [`compile_stmt _ _ _ (AnnAssign _ _ _)`] >- (rpt strip_tac >> use_expr (UNDISCH outcomes_free_stmt_annassign) >> metis_tac[])
  >~ [`compile_stmt _ _ _ (Assign _ _)`] >- suspend "assign"
  >~ [`compile_stmt _ _ _ (AugAssign _ _ _ _)`] >- (rpt strip_tac >> use_expr (UNDISCH outcomes_free_stmt_augassign) >> simp[] >> metis_tac[])
  >~ [`compile_stmt _ _ _ (Append _ _)`] >- (rpt strip_tac >> use_expr (UNDISCH outcomes_free_stmt_append) >> simp[] >> metis_tac[])
  >~ [`compile_stmt _ _ _ (Extend _ _)`] >- (rpt strip_tac >> use_expr (UNDISCH outcomes_free_stmt_extend) >> simp[] >> metis_tac[])
  >~ [`compile_stmt _ _ _ (Assert _ _)`] >- (rpt strip_tac >> use_expr (UNDISCH outcomes_free_stmt_assert) >> simp[] >> metis_tac[])
  >~ [`compile_stmt _ _ _ (Raise _)`] >- (rpt strip_tac >> use_expr (UNDISCH outcomes_free_stmt_raise) >> simp[] >> metis_tac[])
  >~ [`compile_stmt _ _ _ (Return _)`] >- suspend "return"
  >~ [`compile_stmt _ _ _ (Log _ _)`] >- (rpt strip_tac >> use_expr (UNDISCH outcomes_free_stmt_log) >> simp[] >> metis_tac[])
  >~ [`compile_stmt _ _ _ (If _ _ _)`] >- suspend "if"
  >~ [`compile_stmt _ _ _ (For _ _ _ _ _)`] >- suspend "for"
  >> suspend "expr"
QED

Resume outcomes_free_stmt_stmts_size[stmts]:
  Cases_on `ss` >- simp[Once compile_stmt_def, every_state_insts_return_suffix] >>
  rename1 `h::tl` >> simp[list_size_def] >> strip_tac >>
  qpat_x_assum `!m. _` (qspec_then `n-1` mp_tac) >>
  (impl_tac >- decide_tac) >> strip_tac >>
  `2 * stmt_size h + 2 <= n-1` by decide_tac >>
  `2 * list_size stmt_size tl + 1 <= n-1` by decide_tac >>
  first_x_assum (drule_then assume_tac) >>
  first_x_assum (drule_then assume_tac) >>
  rpt gen_tac >> simp[supported_stmt_expr_exists_def] >> strip_tac >>
  qid_spec_tac `st` >> simp[Once compile_stmt_def] >>
  ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac
  >- simp[every_state_insts_get_suffix] >> gen_tac >> IF_CASES_TAC
  >- simp[every_state_insts_return_suffix] >>
  ho_match_mp_tac every_state_insts_declare_stmt_local_bind >>
  rpt gen_tac >> strip_tac >> qid_spec_tac `st` >>
  ho_match_mp_tac every_state_insts_ignore_bind_suffix >> simp[] >>
  metis_tac[]
QED

Resume outcomes_free_stmt_stmts_size[expr]:
  rpt gen_tac >> simp[supported_stmt_expr_exists_def] >> strip_tac >>
  qid_spec_tac `st` >> simp[Once compile_stmt_def] >>
  ho_match_mp_tac every_state_insts_ignore_bind_suffix >> simp[every_state_insts_return_suffix] >>
  metis_tac[]
QED

Resume outcomes_free_stmt_stmts_size[assign]:
  rename1 `Assign target e` >> Cases_on `target`
  >- (rpt strip_tac >> use_expr (UNDISCH outcomes_free_stmt_assign_base) >> simp[] >> metis_tac[]) >>
  rpt strip_tac >> use_expr (UNDISCH outcomes_free_stmt_assign_tuple) >> simp[] >> metis_tac[]
QED

Resume outcomes_free_stmt_stmts_size[return]:
  rename1 `Return eo` >> Cases_on `eo`
  >- simp[(UNDISCH outcomes_free_stmt_return_none)] >>
  rpt strip_tac >> use_expr (UNDISCH outcomes_free_stmt_return_some) >> simp[] >> metis_tac[]
QED

Resume outcomes_free_stmt_stmts_size[if]:
  rename1 `If cond b1 b2` >>
  `0 < n` by gvs[vyperASTTheory.stmt_size_def] >>
  qpat_x_assum `!m. _` (qspec_then `n-1` mp_tac) >>
  (impl_tac >- decide_tac) >> strip_tac >>
  `2 * list_size stmt_size b1 + 1 <= n-1` by gvs[vyperASTTheory.stmt_size_def] >>
  `2 * list_size stmt_size b2 + 1 <= n-1` by gvs[vyperASTTheory.stmt_size_def] >>
  rpt strip_tac >>
  use_expr (UNDISCH outcomes_free_stmt_if) >> simp[]
  >>~- ([`!ann id args d. ~R (Call ann (IntCall abstract id) args d) ==> _ (* g *)`],
         metis_tac[]) >>
  gvs[supported_stmt_expr_exists_def] >> conj_tac >>
  rpt strip_tac >> first_x_assum irule >> simp[] >> metis_tac[]
QED

Resume outcomes_free_stmt_stmts_size[for]:
  qmatch_asmsub_rename_tac `stmt_size (For loop_ident loop_type loop_iterator loop_bound loop_body)` >>
  `0 < n` by gvs[vyperASTTheory.stmt_size_def] >>
  qpat_x_assum `!m. _` (qspec_then `n-1` mp_tac) >>
  (impl_tac >- decide_tac) >> strip_tac >>
  `2 * list_size stmt_size loop_body + 1 <= n-1` by gvs[vyperASTTheory.stmt_size_def] >>
  Cases_on `loop_iterator`
  >- (rpt strip_tac >> use_expr (UNDISCH outcomes_free_stmt_for_array) >> simp[]
    >>~- ([`!ann id args d. ~R (Call ann (IntCall abstract id) args d) ==> _ (* g *)`],
           metis_tac[]) >>
    gvs[supported_stmt_expr_exists_def] >>
    rpt strip_tac >> first_x_assum irule >> simp[] >> metis_tac[]) >>
  rpt strip_tac >> use_expr (UNDISCH outcomes_free_stmt_for_range) >> simp[]
  >>~- ([`!ann id args d. ~R (Call ann (IntCall abstract id) args d) ==> _ (* g *)`],
         metis_tac[]) >>
  gvs[supported_stmt_expr_exists_def] >>
  rpt strip_tac >> first_x_assum irule >> simp[] >> metis_tac[]
QED

Finalise outcomes_free_stmt_stmts_size[local]

Theorem outcomes_free_compile_stmt_stmts_from_expr:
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
  (!ce lc ty s st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_stmt_expr_exists R s /\
    ~supported_stmt_expr_exists extra_root s ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty s st)))) /\
  (!ce lc ty ss st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_stmts_expr_exists R ss /\
    ~supported_stmts_expr_exists extra_root ss ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_stmts ce lc ty ss st))))
  )
Proof
  strip_tac >>
  strip_tac >> drule (UNDISCH outcomes_free_stmt_stmts_size) >> strip_tac >> conj_tac
  >- (rpt gen_tac >> first_x_assum (qspec_then `2 * stmt_size s + 2` mp_tac) >>
    simp[] >> strip_tac >> rpt strip_tac >> first_x_assum irule >> simp[] >> metis_tac[]) >>
  rpt gen_tac >> first_x_assum (qspec_then `2 * list_size stmt_size ss + 1` mp_tac) >>
  simp[] >> strip_tac >> rpt strip_tac >> first_x_assum irule >> simp[] >> metis_tac[]
QED

Theorem compile_stmt_stmts_opcode_every_from_expr:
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
  (!ce lc ty s st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_stmt_expr_exists R s /\
    ~supported_stmt_expr_exists extra_root s ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty s st)))) /\
  (!ce lc ty ss st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_stmts_expr_exists R ss /\
    ~supported_stmts_expr_exists extra_root ss ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_stmts ce lc ty ss st))))
  )
Proof
  strip_tac >> match_mp_tac outcomes_free_compile_stmt_stmts_from_expr >> simp[] >>
  rpt strip_tac >> first_x_assum irule >> simp[]
QED

Theorem compile_stmt_stmts_call_free_from_expr:
  (!ce ty e st.
    ~supported_expr_exists expr_call_root e /\
    ~supported_expr_exists expr_shape_root e ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) ==>
  (!ce lc ty s st.
    ~supported_stmt_expr_exists expr_call_root s /\
    ~supported_stmt_expr_exists expr_shape_root s ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
      (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty s st)))) /\
  (!ce lc ty ss st.
    ~supported_stmts_expr_exists expr_call_root ss /\
    ~supported_stmts_expr_exists expr_shape_root ss ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
      (state_inst_suffix prefix_len (SND (compile_stmts ce lc ty ss st))))
Proof
  mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2`, `R` |-> `expr_call_root`, `extra_root` |-> `expr_shape_root`] compile_stmt_stmts_opcode_every_from_expr) >> simp[expr_call_root_def]
QED

Theorem compile_stmt_opcode_every_from_expr:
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
  !ce lc ty s st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_stmt_expr_exists R s /\
    ~supported_stmt_expr_exists extra_root s /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty s st)))
  )
Proof
  strip_tac >>
  strip_tac >> drule (UNDISCH compile_stmt_stmts_opcode_every_from_expr) >> strip_tac >>
  rpt strip_tac >> first_x_assum irule >> simp[] >> metis_tac[]
QED

Theorem compile_stmt_call_free_from_expr:
  (!ce ty e st.
    ~supported_expr_exists expr_call_root e /\
    ~supported_expr_exists expr_shape_root e ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) ==>
  !ce lc ty s st.
    ~supported_stmt_expr_exists expr_call_root s /\
    ~supported_stmt_expr_exists expr_shape_root s /\
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
      (state_inst_suffix prefix_len (SND (compile_stmt ce lc ty s st)))
Proof
  mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2`, `R` |-> `expr_call_root`, `extra_root` |-> `expr_shape_root`] compile_stmt_opcode_every_from_expr) >> simp[expr_call_root_def]
QED

Theorem compile_stmts_opcode_every_from_expr_suffix:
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
  !ce lc ty ss st.
    (!ann id args d abstract. ~R (Call ann (IntCall abstract id) args d) ==>
      EVERY (\nd. ~supported_exprs_exists R (SND nd) /\
                   ~supported_exprs_exists extra_root (SND nd)) ce.ce_func_defaults) /\
    ~supported_stmts_expr_exists R ss /\
    ~supported_stmts_expr_exists extra_root ss /\
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_stmts ce lc ty ss st)))
  )
Proof
  strip_tac >>
  strip_tac >> drule (UNDISCH compile_stmt_stmts_opcode_every_from_expr) >> strip_tac >>
  rpt strip_tac >> first_x_assum irule >> simp[] >> metis_tac[]
QED

Theorem compile_stmts_opcode_every_from_expr =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] compile_stmts_opcode_every_from_expr_suffix)


Theorem compile_stmts_call_free_from_expr:
  (!ce ty e st.
    ~supported_expr_exists expr_call_root e /\
    ~supported_expr_exists expr_shape_root e ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
      (state_inst_suffix prefix_len (SND (compile_expr ce ty e st)))) ==>
  !ce lc ty ss st.
    ~supported_stmts_expr_exists expr_call_root ss /\
    ~supported_stmts_expr_exists expr_shape_root ss /\
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2)
      (state_inst_suffix prefix_len (SND (compile_stmts ce lc ty ss st)))
Proof
  mp_tac (Q.INST [`P` |-> `\opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\ opc <> CREATE /\ opc <> CREATE2`, `R` |-> `expr_call_root`, `extra_root` |-> `expr_shape_root`] compile_stmts_opcode_every_from_expr_suffix) >> simp[expr_call_root_def]
QED
