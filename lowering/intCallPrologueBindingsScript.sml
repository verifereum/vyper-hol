Theory intCallPrologueBindings
Ancestors
  intCallCallee intCallPrologueShape moduleLowering compileEnv emitHelper
  loweringStateRelDefs finite_map list ASCIInumbers

Theorem internal_prologue_args_old_ptr:
  !params ce idx st pr st'.
    compile_internal_prologue_args ce params idx st = (pr,st') ==>
    !n x sz. not_fresh_at st x /\
      FLOOKUP (FST pr).ce_vars n = SOME (PtrVar (Var x) sz) ==>
      FLOOKUP ce.ce_vars n = SOME (PtrVar (Var x) sz)
Proof
  Induct >- simp[compile_internal_prologue_args_def, comp_return_def] >>
  PairCases >> rpt gen_tac >>
  simp[compile_internal_prologue_args_def, emit_op_def, emit_void_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def, emit_def] >>
  Cases_on `h1` >> Cases_on `FLOOKUP ce.ce_vars h0` >>
  simp[materialize_internal_params_def, comp_return_def] >>
  TRY (Cases_on `x:var_location`) >>
  simp[materialize_internal_params_def, emit_op_def, emit_void_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def, emit_def] >>
  rpt strip_tac >>
  first_x_assum drule >> disch_tac >>
  fs[not_fresh_at_def, FLOOKUP_UPDATE] >>
  rename1 `FLOOKUP ce.ce_vars nm = SOME (PtrVar (Var x) sz)` >>
  first_x_assum (qspecl_then [`nm`,`x`,`sz`] mp_tac) >>
  impl_tac
  >- (asm_simp_tac bool_ss [] >> gen_tac >> strip_tac >>
      qpat_assum `!n. st.cs_next_var <= n ==> _` irule >> decide_tac) >>
  Cases_on `h0 = nm` >> simp[] >> strip_tac >>
  qpat_assum `!n. st.cs_next_var <= n ==> _`
    (qspecl_then [`st.cs_next_var + 1`] mp_tac) >>
  qpat_assum `!n. st.cs_next_var <= n ==> _`
    (qspecl_then [`st.cs_next_var`] mp_tac) >>
  simp[]
QED

Theorem internal_prologue_args_bound:
  !params ce idx st pr st'.
    compile_internal_prologue_args ce params idx st = (pr,st') ==>
    !n loc. FLOOKUP ce.ce_vars n = SOME loc ==>
      FLOOKUP (FST pr).ce_vars n = SOME loc \/
      ?p sz. FLOOKUP (FST pr).ce_vars n = SOME (PtrVar (Var p) sz)
Proof
  Induct >- simp[compile_internal_prologue_args_def, comp_return_def] >>
  PairCases >> rpt gen_tac >>
  simp[compile_internal_prologue_args_def, emit_op_def, emit_void_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def, emit_def] >>
  Cases_on `h1` >> Cases_on `FLOOKUP ce.ce_vars h0` >>
  simp[materialize_internal_params_def, comp_return_def] >>
  TRY (Cases_on `x:var_location`) >>
  simp[materialize_internal_params_def, emit_op_def, emit_void_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def, emit_def] >>
  rpt strip_tac >>
  first_x_assum drule >> disch_tac >>
  fs[not_fresh_at_def, FLOOKUP_UPDATE] >>
  rename1 `FLOOKUP (FST pr).ce_vars nm = SOME loc \/ _` >>
  first_x_assum (qspec_then `nm` mp_tac) >>
  Cases_on `h0 = nm` >> simp[] >> rpt strip_tac >> metis_tac[]
QED
