(*
 * Fuel bounds for the runtime's selector dispatch.
 *
 * Each dispatcher jumps only to the fallback label, to the entry labels of
 * its selectors, and to blocks it starts itself. The dense dispatcher's
 * jump table targets the entry labels. Data sections emit no code.
 *
 * TOP-LEVEL:
 *   fuel_ok_emit_inst_djmp, fuel_ok_data, fuel_ok_foldl,
 *   fuel_ok_compile_selector_checks,
 *   fuel_ok_compile_selector_dispatch_linear,
 *   fuel_ok_compile_selector_dispatch_dense
 *)

Theory fragFuelRuntimeDispatch
Ancestors
  fragFuel fragExec moduleLowering compileEnv emitHelper venomInst
  venomExecSemantics venomExecProofs venomLabelOperands venomState
  list alist pred_set pair
Libs
  fragFuelLib

(* ===== Jump tables ===== *)

Theorem extract_labels_MEM[local]:
  !ops ls l. extract_labels ops = SOME ls /\ MEM l ls ==> MEM (Label l) ops
Proof
  ho_match_mp_tac extract_labels_ind >> rw[extract_labels_def] >>
  gvs[AllCaseEqs()] >> metis_tac[]
QED

val djmp_err_tac =
  simp[fuel_outcome_def] >> disj2_tac >> rpt strip_tac >>
  simp[run_from_def, Once exec_block_def, step_inst_non_invoke,
       step_inst_base_opcode_eqs] >>
  simp[Once exec_block_def, step_inst_non_invoke, step_inst_base_opcode_eqs]

Theorem fuel_ok_emit_djmp[local]:
  !inst sel ops Wv E.
    inst.inst_opcode = DJMP /\ inst.inst_operands = sel :: ops /\
    (!l. MEM (Label l) ops ==> l IN E) ==>
    fuel_ok Wv {} E (emit inst)
Proof
  rpt strip_tac >> simp[fuel_ok_def, emit_def] >> rpt gen_tac >> strip_tac >>
  gvs[] >> rpt conj_tac
  >- (simp[cs_extends_def] >> qexists_tac `[]` >> simp[])
  >- fs[cs_no_phi_def] >>
  qexists_tac `1` >> rw[frag_fuel_def] >>
  drule_all emit_frag_inst >> strip_tac >>
  qexists_tac `1` >> simp[] >>
  Cases_on `eval_operand sel s` >- djmp_err_tac >>
  rename1 `eval_operand sel s = SOME addr` >>
  Cases_on `extract_labels ops` >- djmp_err_tac >>
  rename1 `extract_labels ops = SOME ls` >>
  Cases_on `resolve_label_addr s.vs_labels addr` >- djmp_err_tac >>
  rename1 `resolve_label_addr s.vs_labels addr = SOME lbl` >>
  reverse (Cases_on `MEM lbl ls`) >- djmp_err_tac >>
  `lbl IN E` by metis_tac[extract_labels_MEM] >>
  irule fuel_outcome_jump >>
  simp[is_terminator_def, step_inst_base_opcode_eqs] >>
  qexists_tac `lbl` >>
  simp[jump_to_def, vars_kept_def, lookup_var_def]
QED

Theorem fuel_ok_emit_inst_djmp:
  !sel ops Wv E.
    (!l. MEM (Label l) ops ==> l IN E) ==>
    fuel_ok Wv {} E (emit_inst DJMP (sel :: ops) [])
Proof
  rw[emit_inst_def] >> match_mp_tac fuel_ok_bind0 >>
  conj_tac >- simp[fuel_ok_prims] >>
  gen_tac >> BETA_TAC >> match_mp_tac fuel_ok_emit_djmp >>
  simp[mk_inst_def]
QED

(* ===== Data sections ===== *)

Theorem fuel_ok_data:
  (!l Wv E. fuel_ok Wv {} E (emit_data_section l)) /\
  (!d Wv E. fuel_ok Wv {} E (emit_data_item d))
Proof
  rpt conj_tac >> rpt gen_tac >> irule fuel_ok_no_code >>
  rw[emit_data_section_def, emit_data_item_def] >> gvs[AllCaseEqs()]
QED

Theorem fuel_ok_foldl:
  !xs f m Wv E.
    fuel_ok Wv {} E m /\
    (!m x. fuel_ok Wv {} E m ==> fuel_ok Wv {} E (f m x)) ==>
    fuel_ok Wv {} E (FOLDL f m xs)
Proof
  Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >> simp[]
QED

(* fuel_auto, with tactics tried before its own steps. *)
fun fuel_auto_pre pre ths =
  rpt (FIRST (pre @ [fuel_step] @ map leaf_tac (leaf_thms ths) @
              [first_assum MATCH_ACCEPT_TAC]))

val foldl_tac =
  match_mp_tac fuel_ok_foldl >> conj_tac
  >- MATCH_ACCEPT_TAC fuel_ok_return >>
  rpt gen_tac >> disch_tac >> BETA_TAC

val uncurry_tac =
  CHANGED_TAC (PURE_REWRITE_TAC [pairTheory.UNCURRY]) >> BETA_TAC

Theorem fuel_ok_emit_dense_data_sections[local]:
  !dbs fmb ei Wv E. fuel_ok Wv {} E (emit_dense_data_sections dbs fmb ei)
Proof
  Induct >- simp[emit_dense_data_sections_def, fuel_ok_return] >>
  rpt gen_tac >> PURE_ONCE_REWRITE_TAC [emit_dense_data_sections_def] >>
  fuel_auto_pre [foldl_tac, uncurry_tac] [fuel_ok_data]
QED

(* ===== Linear dispatch ===== *)

Theorem fuel_ok_compile_selector_case:
  !mid sel lbl code Wv E.
    fuel_ok Wv {} E code ==>
    fuel_ok Wv {lbl} E (compile_selector_case mid sel lbl code)
Proof
  rpt strip_tac >>
  simp_tac std_ss [compile_selector_case_def, comp_bind_assoc, comp_ignore_bind_def] >>
  fuel_auto [fuel_ok_emit_op, fuel_ok_emit_inst_jnz] >>
  simp[is_terminator_def] >>
  irule fuel_ok_mono >> qexistsl_tac [`E`, `{}`, `Wv`] >> simp[SUBSET_DEF]
QED

Theorem fuel_ok_compile_linear_dispatch_prefix:
  !fb Wv E. fb IN E ==> fuel_ok Wv {} E (compile_linear_dispatch_prefix fb)
Proof
  rpt strip_tac >> simp_tac std_ss [compile_linear_dispatch_prefix_def] >>
  fuel_auto [fuel_ok_emit_op, fuel_ok_emit_inst_jnz] >>
  simp[is_terminator_def]
QED

Theorem fuel_ok_compile_selector_checks:
  !sels mid Wv E.
    EVERY (\p. SND p IN E) sels ==>
    fuel_ok Wv {} E (compile_selector_checks mid sels)
Proof
  Induct >- simp[compile_selector_checks_def, fuel_ok_return] >>
  Cases >> rpt strip_tac >> fs[] >>
  last_x_assum (qspecl_then [`mid`, `Wv`, `E`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  PURE_ONCE_REWRITE_TAC [compile_selector_checks_def] >>
  simp_tac std_ss [compile_selector_case_def, comp_bind_assoc, comp_ignore_bind_def] >>
  fuel_auto [fuel_ok_emit_op, fuel_ok_emit_inst_jnz, fuel_ok_emit_inst_jmp] >>
  simp[is_terminator_def]
QED

Theorem fuel_ok_compile_selector_dispatch_linear:
  !sels fb Wv E.
    fb IN E /\ EVERY (\p. SND p IN E) sels ==>
    fuel_ok Wv {} E (compile_selector_dispatch_linear sels fb)
Proof
  rpt strip_tac >> simp_tac std_ss [compile_selector_dispatch_linear_def, compile_linear_dispatch_prefix_def,
    comp_bind_assoc, comp_ignore_bind_def] >>
  fuel_auto [fuel_ok_emit_op, fuel_ok_emit_inst_jnz, fuel_ok_emit_inst_jmp,
             fuel_ok_compile_selector_checks] >>
  simp[is_terminator_def]
QED

(* ===== Dense dispatch ===== *)

Theorem fuel_ok_compile_selector_dispatch_dense:
  !sels n fmb dbs ei lbls fb Wv E.
    fb IN E /\ EVERY (\l. l IN E) lbls ==>
    fuel_ok Wv {} E (compile_selector_dispatch_dense sels n fmb dbs ei lbls fb)
Proof
  rpt strip_tac >> simp_tac std_ss [compile_selector_dispatch_dense_def] >>
  fuel_auto_pre [foldl_tac]
    [fuel_ok_emit_op, fuel_ok_emit_void, fuel_ok_emit_inst_jnz,
     fuel_ok_emit_inst_djmp, fuel_ok_data, fuel_ok_emit_dense_data_sections] >>
  simp[is_terminator_def] >> fs[EVERY_MEM, MEM_MAP, PULL_EXISTS]
QED
