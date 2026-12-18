(*
 * Fuel bound for an internal function's code (compile_internal_function),
 * given one for its body.
 *
 * The body runs under cenv_ptrs_below for the environment with the
 * materialized parameters, whose pointer variables are the PARAM and
 * ALLOCA outputs emitted before it; the code around the body is
 * straight-line.
 *
 * TOP-LEVEL:
 *   fuel_okS_compile_internal_function
 *)

Theory fragFuelFunction
Ancestors
  fragFuel fragFuelStmtBase fragFuelContextBase fragFuelContext
  fragFuelExprHelpers moduleLowering stmtLowering compileEnv emitHelper
  context venomInst finite_map
Libs
  fragFuelLib

Theorem caps_below_le[local]:
  !n n' caps.
    EVERY (\p. !x. SND (SND p) = Var x ==> var_below n x) caps /\ n <= n' ==>
    EVERY (\p. !x. SND (SND p) = Var x ==> var_below n' x) caps
Proof
  rw[listTheory.EVERY_MEM] >> metis_tac[var_below_le]
QED

Theorem emit_void_next[local]:
  !opc ops st x st'.
    emit_void opc ops st = (x, st') ==> st'.cs_next_var = st.cs_next_var
Proof
  simp[emit_void_def, comp_bind_def, fresh_id_def, emit_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem fuel_ok_materialize_internal_params[local]:
  !caps cenv Wv E. fuel_ok Wv {} E (materialize_internal_params cenv caps)
Proof
  Induct >- simp[materialize_internal_params_def, fuel_ok_return] >>
  PairCases >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [materialize_internal_params_def] >>
  IF_CASES_TAC
  >- (rpt BasicProvers.TOP_CASE_TAC >>
      fuel_auto [fuel_ok_emit_op, fuel_ok_emit_void_any] >>
      simp[is_terminator_def]) >>
  fuel_auto []
QED

(* Materializing the parameters keeps the pointer variables allocated. *)
Theorem materialize_internal_params_ptrs[local]:
  !caps cenv st c st'.
    materialize_internal_params cenv caps st = (c, st') /\
    cenv_ptrs_below st.cs_next_var cenv /\
    EVERY (\p. !x. SND (SND p) = Var x ==> var_below st.cs_next_var x) caps ==>
    cenv_ptrs_below st'.cs_next_var c /\
    c.ce_ctor_exit_label = cenv.ce_ctor_exit_label
Proof
  Induct
  >- (rw[materialize_internal_params_def, comp_return_def] >> fs[]) >>
  PairCases >> rpt gen_tac >> Cases_on `h1` >>
  simp[materialize_internal_params_def, LET_THM] >> strip_tac
  >- (Cases_on `FLOOKUP cenv.ce_vars h0` >> fs[]
      >- (last_x_assum drule_all >> simp[]) >>
      rename1 `FLOOKUP _ _ = SOME vl` >> Cases_on `vl` >> fs[]
      >- (fs[comp_bind_def, comp_ignore_bind_def] >>
          rpt (pairarg_tac >> fs[]) >>
          rename1 `emit_op ALLOCA _ st = (pv, s1)` >>
          rename1 `emit_void MSTORE _ s1 = (u, s2)` >>
          imp_res_tac emit_op_next >> imp_res_tac emit_void_next >>
          imp_res_tac emit_op_var >>
          last_x_assum drule >> impl_tac
          >- (conj_tac
              >- (match_mp_tac (Q.SPEC `st.cs_next_var` cenv_ptrs_below_update) >>
                  rpt conj_tac >- first_assum ACCEPT_TAC >- fs[] >>
                  rpt strip_tac >>
                  irule var_below_le >> qexists_tac `s1.cs_next_var` >> fs[]) >>
              irule caps_below_le >> qexists_tac `st.cs_next_var` >> fs[]) >>
          simp[]) >>
      last_x_assum drule_all >> simp[]) >>
  last_x_assum drule >> impl_tac
  >- (conj_tac
      >- (match_mp_tac (Q.SPEC `st.cs_next_var` cenv_ptrs_below_update) >>
          fs[]) >>
      first_assum ACCEPT_TAC) >>
  simp[]
QED

Triviality fuel_ok_internal_prologue_args:
  !params cenv idx Wv E. fuel_ok Wv {} E (compile_internal_prologue_args cenv params idx)
Proof
  Induct >- simp[compile_internal_prologue_args_def, fuel_ok_return] >>
  Cases >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [compile_internal_prologue_args_def] >>
  fuel_auto [fuel_ok_emit_op, fuel_ok_materialize_internal_params] >>
  simp[is_terminator_def]
QED

Triviality fuel_prologue_args_ptr_bounds:
  !params cenv idx st pr st'.
    compile_internal_prologue_args cenv params idx st = (pr, st') /\
    cenv_ptrs_below st.cs_next_var cenv ==>
    cenv_ptrs_below st'.cs_next_var (FST pr) /\
    (FST pr).ce_ctor_exit_label = cenv.ce_ctor_exit_label
Proof
  Induct >- (rw[compile_internal_prologue_args_def, comp_return_def] >> fs[]) >>
  Cases >> rpt gen_tac >> simp[compile_internal_prologue_args_def, comp_bind_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >>
  rename1 `emit_op PARAM _ st = (arg, s1)` >>
  imp_res_tac emit_op_next >> imp_res_tac emit_op_var >>
  drule materialize_internal_params_ptrs >>
  impl_tac >- (simp[] >> irule cenv_ptrs_below_le >> qexists_tac `st.cs_next_var` >> simp[]) >>
  strip_tac >> first_x_assum drule >> simp[]
QED

val ok_tac = match_mp_tac fuel_okS_of_ok

val keep_tac =
  match_mp_tac fuel_okS_ignore_bind_keep >> rpt conj_tac
  >- MATCH_ACCEPT_TAC next_stable_cenv_ptrs_below

Theorem fuel_okS_compile_internal_function:
  !cenv params has_ret_buf is_nr nkey use_trans is_view is_ctor imm_len body ret_type.
    cenv.ce_ctor_exit_label = NONE /\
    (!cenv' Wv E.
       cenv_ptrs_in Wv cenv' /\ stmt_exits_in E cenv' NoLoop ==>
       fuel_okS (\st. cenv_ptrs_below st.cs_next_var cenv') Wv {} E
         (compile_stmts cenv' NoLoop
            (case ret_type of SOME t => t | NONE => BaseT BoolT) body)) ==>
    fuel_okS (\st. cenv_ptrs_below st.cs_next_var cenv) UNIV {} {}
      (compile_internal_function cenv params has_ret_buf is_nr nkey use_trans
         is_view is_ctor imm_len body ret_type)
Proof
  rpt gen_tac >> Cases_on `ret_type` >> (
  PURE_ONCE_REWRITE_TAC [compile_internal_function_def] >>
  PURE_REWRITE_TAC [optionTheory.option_case_def, comp_bind_return] >>
  BETA_TAC >> strip_tac >>
  match_mp_tac fuel_okS_bind_keep >> rpt conj_tac
  >- MATCH_ACCEPT_TAC next_stable_cenv_ptrs_below
  >- (ok_tac >> fuel_auto [fuel_ok_compile_fixed_region_with_id]) >>
  qx_gen_tac `imm_opt` >> BETA_TAC >>
  match_mp_tac fuel_okS_bind_keep >> rpt conj_tac
  >- MATCH_ACCEPT_TAC next_stable_cenv_ptrs_below
  >- (ok_tac >> fuel_auto [fuel_ok_emit_op] >> simp[is_terminator_def]) >>
  qx_gen_tac `rbv` >> BETA_TAC >>
  match_mp_tac fuel_okS_bind_dep >>
  qexists_tac `\pr st. cenv_ptrs_below st.cs_next_var (FST pr) /\
                        (FST pr).ce_ctor_exit_label = NONE` >>
  rpt conj_tac
  >- (ok_tac >> MATCH_ACCEPT_TAC fuel_ok_internal_prologue_args)
  >- (rpt gen_tac >> BETA_TAC >> strip_tac >>
      drule fuel_prologue_args_ptr_bounds >> simp[]) >>
  simp[pairTheory.FORALL_PROD] >> qx_genl_tac [`c`, `idx`] >>
  ho_match_mp_tac fuel_okS_pre_conj >> strip_tac >>
  match_mp_tac fuel_okS_bind_keep >> rpt conj_tac
  >- MATCH_ACCEPT_TAC next_stable_cenv_ptrs_below
  >- (ok_tac >> irule fuel_ok_emit_op >> simp[is_terminator_def]) >>
  qx_gen_tac `rpc` >> BETA_TAC >>
  (* the return-value region, the lock, the body *)
  keep_tac >- (ok_tac >> fuel_auto [fuel_ok_compile_alloc_buffer]) >>
  keep_tac >- (ok_tac >> fuel_auto [fuel_ok_context_storage]) >>
  keep_tac
  >- (qmatch_goalsub_abbrev_tac `compile_stmts body_env NoLoop _ _` >>
      match_mp_tac fuel_okS_mono >>
      qexistsl_tac [`\st. cenv_ptrs_below st.cs_next_var body_env`, `UNIV`, `{}`, `{}`] >>
      rpt conj_tac
      >- (first_x_assum irule >> fs[Abbr `body_env`, cenv_ptrs_in_def, stmt_exits_in_def]) >>
      simp[Abbr `body_env`, cenv_ptrs_below_def]) >>
  (* the epilogue *)
  ok_tac >> fuel_auto [fuel_ok_context_storage, fuel_ok_emit_inst_any] >>
  simp[])
QED
