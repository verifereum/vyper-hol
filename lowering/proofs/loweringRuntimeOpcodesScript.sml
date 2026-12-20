(* Opcode preservation for the ordinary runtime generator. *)
Theory loweringRuntimeOpcodes
Ancestors
  moduleLowering compileEnv context emitHelper loweringShapeDefs loweringShapeProps
  venomInst list pair supportedStmtTraverse
  ctorCallFreeRules ctorCallFreeValues ctorCallFreeStmtReturns loweringFunctionOpcodes
  intCallCallee[qualified] intCallPrologueShape[qualified]


Definition package_body_avoids_def:
  package_body_avoids root ce body <=>
    EVERY (\nd. ~supported_exprs_exists root (SND nd)) ce.ce_func_defaults /\
    ~supported_stmts_expr_exists root body
End

Definition external_package_avoids_def:
  external_package_avoids root
    (label, ce, args, min_cds, payable, nr, nkey, trans, view, body, ty) <=>
    package_body_avoids root ce body
End

Definition internal_package_avoids_def:
  internal_package_avoids root
    (label, ce, params, ret_buf, nr, nkey, trans, view, ctor, imm, body, ty) <=>
    package_body_avoids root ce body
End

Definition fallback_package_avoids_def:
  fallback_package_avoids root NONE = T /\
  fallback_package_avoids root (SOME (ce, payable, nr, nkey, trans, view, body, ty)) =
    package_body_avoids root ce body
End

Theorem every_state_insts_defaults_bind:
  (!st. EVERY (\nd. ~supported_exprs_exists root (SND nd))
      (FST (m st)).ce_func_defaults) /\
  (!st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (m st)))) /\
  (!ce st. EVERY (\nd. ~supported_exprs_exists root (SND nd)) ce.ce_func_defaults ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (f ce st)))) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (comp_bind m f st)))
Proof
  rpt strip_tac >> simp[comp_bind_def] >> pairarg_tac >> gvs[] >>
  metis_tac[FST, SND]
QED

local
  fun preserve ths = rpt (FIRST [
    CHANGED_TAC (simp[stmt_return_bind]),
    IF_CASES_TAC >> gvs[] >> qid_spec_tac `st`,
    ho_match_mp_tac every_state_insts_defaults_bind >>
      (conj_tac >- (simp ths >> NO_TAC)) >> conj_tac,
    ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
    ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
    gen_tac, CHANGED_TAC (simp (ths @ [opcode_every_emit_op_suffix,
      opcode_every_emit_void_suffix, opcode_every_emit_inst_suffix,
      every_state_insts_return_suffix, every_state_insts_get_suffix,
      every_state_insts_fresh_label_suffix, every_state_insts_new_block_suffix])),
    CASE_TAC >> gvs[] >> qid_spec_tac `st`]);
in

Theorem opcode_every_register_positional_args:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !args ce off. !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_register_positional_args ce args off st)))
Proof
  strip_tac >>
  Induct >> simp[compile_register_positional_args_def, every_state_insts_return_suffix] >>
  qx_gen_tac `arg` >> PairCases_on `arg` >> rpt gen_tac >> qid_spec_tac `st` >>
  simp[compile_register_positional_args_def] >>
  preserve [] >>
  rpt strip_tac >> irule outcomes_free_register_abi_arg_suffix >> simp[DISJ_IMP_THM]
QED

Theorem opcode_every_internal_param_decls:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\ allow_params ==>
  !params idx. !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_internal_param_decls params idx st)))
Proof
  strip_tac >>
  Induct >> simp[compile_internal_param_decls_def, every_state_insts_return_suffix] >>
  qx_gen_tac `param` >> PairCases_on `param` >> rpt gen_tac >> qid_spec_tac `st` >>
  simp[compile_internal_param_decls_def] >> preserve []
QED

Theorem opcode_every_materialize_internal_params:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !params ce. !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (materialize_internal_params ce params st)))
Proof
  strip_tac >>
  Induct >> simp[materialize_internal_params_def, every_state_insts_return_suffix] >>
  qx_gen_tac `param` >> PairCases_on `param` >> rpt gen_tac >> qid_spec_tac `st` >>
  simp[materialize_internal_params_def] >> preserve []
QED

Theorem register_positional_args_defaults:
  !args ce off st.
    (FST (compile_register_positional_args ce args off st)).ce_func_defaults =
      ce.ce_func_defaults
Proof
  Induct >> simp[compile_register_positional_args_def, comp_return_def] >>
  qx_gen_tac `arg` >> PairCases_on `arg` >> rpt gen_tac >>
  simp[compile_register_positional_args_def] >>
  rpt (CASE_TAC >> gvs[]) >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  qpat_x_assum `compile_register_abi_arg _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[compile_register_abi_arg_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[]
QED

Theorem register_kwarg_vars_defaults:
  !kwvars ce.
    (compile_register_kwarg_vars ce kwvars).ce_func_defaults = ce.ce_func_defaults
Proof
  Induct >> simp[compile_register_kwarg_vars_def] >>
  rpt gen_tac >> PairCases_on `h` >> simp[compile_register_kwarg_vars_def]
QED

Theorem materialize_internal_params_defaults:
  !params ce st.
    (FST (materialize_internal_params ce params st)).ce_func_defaults =
      ce.ce_func_defaults
Proof
  Induct >> simp[materialize_internal_params_def, comp_return_def] >>
  qx_gen_tac `param` >> PairCases_on `param` >> rpt gen_tac >>
  simp[materialize_internal_params_def] >>
  rpt (CASE_TAC >> gvs[]) >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> simp[]
QED

Theorem opcode_every_guarded_body:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (!ce ty st.
    EVERY (\nd. ~supported_exprs_exists root (SND nd)) ce.ce_func_defaults ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_stmts ce NoLoop ty fbody st)))) ==>
  EVERY (\nd. ~supported_exprs_exists root (SND nd)) ce.ce_func_defaults ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_guarded_body ce nr key trans view fbody ret st)))
Proof
  strip_tac >>
  strip_tac >> strip_tac >> simp[compile_guarded_body_def] >>
  preserve [UNDISCH opcode_every_nonreentrant_lock,
    UNDISCH opcode_every_nonreentrant_unlock]
QED

Theorem opcode_every_external_function_body:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (!ce ty st.
    EVERY (\nd. ~supported_exprs_exists root (SND nd)) ce.ce_func_defaults ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_stmts ce NoLoop ty fbody st)))) ==>
  EVERY (\nd. ~supported_exprs_exists root (SND nd)) ce.ce_func_defaults ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_external_function_body ce args nr key trans view fbody ret st)))
Proof
  strip_tac >>
  strip_tac >> strip_tac >> simp[compile_external_function_body_def] >>
  preserve [register_positional_args_defaults,
    UNDISCH opcode_every_register_positional_args,
    UNDISCH opcode_every_guarded_body] >>
  rpt strip_tac >> irule (UNDISCH opcode_every_guarded_body) >>
  TRY (qexists_tac `root`) >> simp[] >> metis_tac[]
QED

Theorem opcode_every_fallback_body:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (!ce ty st.
    EVERY (\nd. ~supported_exprs_exists root (SND nd)) ce.ce_func_defaults ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_stmts ce NoLoop ty fbody st)))) ==>
  EVERY (\nd. ~supported_exprs_exists root (SND nd)) ce.ce_func_defaults ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_fallback_body ce pay nr key trans view fbody ret st)))
Proof
  strip_tac >>
  strip_tac >> strip_tac >> simp[compile_fallback_body_def] >>
  preserve [UNDISCH opcode_every_guarded_body] >>
  rpt strip_tac >> irule (UNDISCH opcode_every_guarded_body) >>
  TRY (qexists_tac `root`) >> simp[] >> metis_tac[]
QED

Triviality opcode_every_internal_prologue_args:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\ allow_params ==>
  !ce params idx st.
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (compile_internal_prologue_args ce params idx st)))
Proof
  rpt strip_tac >> Cases_on `compile_internal_prologue_args ce params idx st` >>
  drule intCallPrologueShapeTheory.compile_internal_prologue_args_shape >> strip_tac >>
  `EVERY (\i. P i.inst_opcode) new` by
    (fs[EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `!i. MEM i new ==> _` (drule_then strip_assume_tac) >>
     qpat_assum `!opc. _ ==> P opc` irule >> simp[]) >>
  `state_insts r = state_insts st ++ new` by
    simp[state_insts_def, all_blocks_def, APPEND_ASSOC] >>
  fs[state_inst_suffix_def, DROP_APPEND, EVERY_APPEND, rich_listTheory.EVERY_DROP]
QED

Triviality internal_entry_defaults:
  !ce params rb ctor imm ret st.
    (FST (FST (intCallCallee$compile_internal_function_entry
      ce params rb ctor imm ret st))).ce_func_defaults = ce.ce_func_defaults
Proof
  simp[intCallCalleeTheory.compile_internal_function_entry_def,
       intCallCalleeTheory.compile_internal_prologue_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def] >>
  rpt gen_tac >> rpt (pairarg_tac >> gvs[]) >>
  drule intCallPrologueShapeTheory.compile_internal_prologue_args_shape >>
  strip_tac >> gvs[]
QED

Triviality opcode_every_internal_function_entry:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\ allow_params ==>
  !ce params rb ctor imm ret st.
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode)
      (state_inst_suffix prefix_len (SND (intCallCallee$compile_internal_function_entry
        ce params rb ctor imm ret st)))
Proof
  strip_tac >> rpt gen_tac >> qid_spec_tac `st` >>
  simp[intCallCalleeTheory.compile_internal_function_entry_def,
       intCallCalleeTheory.compile_internal_prologue_def] >>
  preserve [UNDISCH opcode_every_internal_prologue_args,
            UNDISCH opcode_every_alloc_buffer, UNDISCH opcode_every_fixed_region]
QED

Theorem opcode_every_internal_function:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\ allow_params ==>
  (!ce ty st.
    EVERY (\nd. ~supported_exprs_exists root (SND nd)) ce.ce_func_defaults ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_stmts ce NoLoop ty fbody st)))) ==>
  EVERY (\nd. ~supported_exprs_exists root (SND nd)) ce.ce_func_defaults ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_internal_function ce params rb nr key trans view ctor imm fbody ret st)))
Proof
  strip_tac >> strip_tac >> strip_tac >>
  once_rewrite_tac[intCallCalleeTheory.compile_internal_function_entry_factorization] >>
  rpt strip_tac >> simp[Once comp_bind_def] >> pairarg_tac >> gvs[] >>
  rename1 `intCallCallee$compile_internal_function_entry ce params rb ctor imm ret st =
            (entry,start)` >>
  `(FST entry).ce_func_defaults = ce.ce_func_defaults` by
    metis_tac[internal_entry_defaults, FST] >>
  `EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len start)` by
    metis_tac[opcode_every_internal_function_entry, SND] >>
  qpat_x_assum `intCallCallee$compile_internal_function_entry _ _ _ _ _ _ _ = _`
    kall_tac >>
  qpat_x_assum `EVERY _ (state_inst_suffix prefix_len st)` kall_tac >>
  qpat_x_assum `EVERY _ (state_inst_suffix prefix_len start)` mp_tac >>
  qid_spec_tac `start` >> qx_gen_tac `st` >>
  preserve [UNDISCH opcode_every_nonreentrant_lock,
            UNDISCH opcode_every_nonreentrant_unlock] >>
  qpat_assum `!ce ty st. _ ==> _ ==> _` irule >> simp[]
QED

Theorem opcode_every_entry_checks:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_entry_checks mincds pay st)))
Proof
  strip_tac >>
  simp[compile_entry_checks_def] >> preserve []
QED

Theorem opcode_every_external_fn_body:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (!ce ty ss st.
    EVERY (\nd. ~supported_exprs_exists root (SND nd)) ce.ce_func_defaults ==>
    ~supported_stmts_expr_exists root ss ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_stmts ce NoLoop ty ss st)))) ==>
  !pkg. external_package_avoids root (lbl:string,pkg) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_external_fn_body pkg st)))
Proof
  strip_tac >> strip_tac >> gen_tac >> strip_tac >> PairCases_on `pkg` >>
  fs[external_package_avoids_def, package_body_avoids_def] >>
  simp[compile_external_fn_body_def] >>
  preserve [UNDISCH opcode_every_entry_checks] >>
  rpt strip_tac >> irule (UNDISCH opcode_every_external_function_body) >> simp[] >>
  qexists_tac `root` >> simp[]
QED

Theorem opcode_every_external_fn_bodies:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (!ce ty ss st.
    EVERY (\nd. ~supported_exprs_exists root (SND nd)) ce.ce_func_defaults ==>
    ~supported_stmts_expr_exists root ss ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_stmts ce NoLoop ty ss st)))) ==>
  !fns. EVERY (external_package_avoids root) fns ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_external_fn_bodies fns st)))
Proof
  strip_tac >> strip_tac >> Induct
  >- simp[compile_external_fn_bodies_def, every_state_insts_return_suffix] >>
  qx_gen_tac `pkg` >> Cases_on `pkg` >> simp[compile_external_fn_bodies_def] >>
  strip_tac >> preserve [] >>
  rpt strip_tac >> rename1 `external_package_avoids root (lbl,params)` >>
  irule (UNDISCH opcode_every_external_fn_body) >> simp[] >>
  qexistsl_tac [`lbl`, `root`] >> simp[]
QED

Theorem opcode_every_internal_fn_bodies_suffix:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\ allow_params ==>
  (!ce ty ss st.
    EVERY (\nd. ~supported_exprs_exists root (SND nd)) ce.ce_func_defaults ==>
    ~supported_stmts_expr_exists root ss ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_stmts ce NoLoop ty ss st)))) ==>
  !fns. EVERY (internal_package_avoids root) fns ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_internal_fn_bodies fns st)))
Proof
  strip_tac >>
  strip_tac >> Induct >> simp[compile_internal_fn_bodies_def, every_state_insts_return_suffix] >>
  qx_gen_tac `fn` >> PairCases_on `fn` >>
  simp[internal_package_avoids_def, package_body_avoids_def] >> strip_tac >>
  simp[compile_internal_fn_bodies_def] >>
  preserve [UNDISCH opcode_every_internal_function] >>
  rpt strip_tac >> irule (UNDISCH opcode_every_internal_function) >>
  TRY (qexists_tac `root`) >> simp[] >> metis_tac[]
QED

Theorem opcode_every_internal_fn_bodies =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] opcode_every_internal_fn_bodies_suffix)


Theorem opcode_every_selector_checks:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !sels mid. !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_selector_checks mid sels st)))
Proof
  strip_tac >>
  Induct >> simp[compile_selector_checks_def, every_state_insts_return_suffix] >>
  qx_gen_tac `sel` >> PairCases_on `sel` >> rpt gen_tac >> qid_spec_tac `st` >>
  simp[compile_selector_checks_def, compile_selector_case_def] >> preserve []
QED

Theorem opcode_every_selector_dispatch_linear:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_selector_dispatch_linear sels fb st)))
Proof
  strip_tac >>
  simp[compile_selector_dispatch_linear_def, compile_linear_dispatch_prefix_def] >>
  preserve [UNDISCH opcode_every_selector_checks]
QED

Theorem opcode_every_linear_fn_checks[local]:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  (!ce ty ss st.
    EVERY (\nd. ~supported_exprs_exists root (SND nd)) ce.ce_func_defaults ==>
    ~supported_stmts_expr_exists root ss ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_stmts ce NoLoop ty ss st)))) /\
  EVERY (external_package_avoids root) exts ==>
  !sels mid st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_linear_fn_checks mid sels exts st)))
Proof
  strip_tac >> strip_tac >> Induct
  >- simp[compile_linear_fn_checks_def, every_state_insts_return_suffix] >>
  qx_gen_tac `entry` >> Cases_on `entry` >> rpt gen_tac >>
  once_rewrite_tac[compile_linear_fn_checks_def] >>
  preserve [compile_selector_case_def] >>
  rpt strip_tac >> rename1 `ALOOKUP exts lbl = SOME pkg` >>
  irule (UNDISCH opcode_every_external_fn_body) >> simp[] >>
  qexistsl_tac [`lbl`, `root`] >>
  fs[EVERY_MEM] >> metis_tac[alistTheory.ALOOKUP_MEM]
QED

Theorem opcode_every_linear_dispatch_prefix:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_linear_dispatch_prefix fb st)))
Proof
  strip_tac >> simp[compile_linear_dispatch_prefix_def] >> preserve []
QED

Theorem opcode_every_empty_revert:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_empty_revert st)))
Proof
  strip_tac >> simp[stmtLoweringTheory.compile_empty_revert_def] >>
  preserve [UNDISCH opcode_every_alloc_buffer]
QED

Theorem opcode_every_generate_runtime_linear_suffix:
  (!opc. opc <> RETURNDATACOPY /\ opc <> INVOKE /\
         opc <> CREATE /\ opc <> CREATE2 /\
         (allow_params \/ opc <> PARAM /\ opc <> RETPC_PARAM /\ opc <> FMP_PARAM) ==> P opc) /\ (ints <> [] ==> allow_params) ==>
  (!ce ty ss st.
    EVERY (\nd. ~supported_exprs_exists root (SND nd)) ce.ce_func_defaults ==>
    ~supported_stmts_expr_exists root ss ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==> EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_stmts ce NoLoop ty ss st)))) /\
  EVERY (external_package_avoids root) exts /\ EVERY (internal_package_avoids root) ints /\
  (fallback_package_avoids root) fb ==>
  !st. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len st) ==>
    EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len (SND (compile_generate_runtime sels exts ints fb Linear buckets metadata dense info st)))
Proof
  strip_tac >>
  strip_tac >>
  `!s. EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len s) ==>
        EVERY (\i. P i.inst_opcode) (state_inst_suffix prefix_len
          (SND (compile_internal_fn_bodies ints s)))` by
    (Cases_on `ints = []` >> simp[compile_internal_fn_bodies_def, every_state_insts_return_suffix] >>
     `allow_params` by simp[] >>
     rpt strip_tac >>
     qpat_assum `!opc. _ ==> P opc` (fn base =>
       irule (MP opcode_every_internal_fn_bodies_suffix
         (CONJ base (ASSUME ``allow_params:bool``)))) >> simp[] >>
     qexists_tac `root` >> simp[]) >>
  simp[compile_generate_runtime_def] >>
  preserve [UNDISCH opcode_every_linear_dispatch_prefix, UNDISCH opcode_every_empty_revert,
    UNDISCH opcode_every_fallback_body,
    fallback_package_avoids_def, package_body_avoids_def] >>
  rpt strip_tac >>
  FIRST [irule (UNDISCH opcode_every_linear_fn_checks),
         first_assum irule,
         irule (UNDISCH opcode_every_fallback_body)] >>
  TRY (qexists_tac `root`) >>
  gvs[fallback_package_avoids_def, package_body_avoids_def] >> metis_tac[]
QED

Theorem opcode_every_generate_runtime_linear =
  SIMP_RULE bool_ss [state_inst_suffix_zero]
    (Q.INST [`prefix_len` |-> `0`, `allow_params` |-> `T`] opcode_every_generate_runtime_linear_suffix)

end
