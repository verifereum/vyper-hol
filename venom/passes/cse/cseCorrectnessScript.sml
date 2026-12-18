(*
 * CSE — Function-Level Correctness and Well-Formedness Preservation
 *
 * Lifts single-pass CSE correctness (cse_single_pass_correct) across the
 * OWHILE fixpoint iteration (cse_iterate) and trailing NOP cleanup
 * (clear_nops_function), proving structural invariant preservation
 * (wf_function, ssa_form, cse_reachable_wf_ssa, fn_inst_wf, ~is_alloca_op)
 * and cse_function_correct.
 *)

Theory cseCorrectness
Ancestors
  cseProofs cseExecutionProps cseSsaProps cseTransformProps cseDefs
  availExprDefs availExprProofs
  cfgDefs cfgAnalysisProps dfAnalyzeDefs dfAnalyzeProps
  venomInst venomWf venomWfProps venomExecProofs
  stateEquiv stateEquivProps
  passSharedDefs passSharedProps
  passTransform passSimulationDefs passSimulationProps analysisSimProps
  removeUnusedProofs
  indexedLists list rich_list relation While
  cfgCorrectnessProof
Libs
  BasicProvers

Theorem cse_iterate_inv[local]:
  !P cutoff fn fn'.
    P fn /\ (!x. P x ==> P (cse_single_pass cutoff x)) /\
    cse_iterate cutoff fn = SOME fn' ==> P fn'
Proof
  rpt strip_tac >> fs[cse_iterate_def] >>
  qpat_x_assum `OWHILE _ _ _ = _` mp_tac >>
  Q.SPEC_TAC (`fn'`, `fn'`) >>
  ho_match_mp_tac (GEN_ALL WhileTheory.OWHILE_INV_IND) >>
  simp[]
QED

(* ===== Top-Level Obligations ===== *)

Theorem cse_function_correct:
  !cutoff fuel ctx fn s.
    wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
    EVERY (\i. ~is_alloca_op i.inst_opcode) (fn_insts fn) /\
    (!inst. MEM inst (fn_insts fn) ==> inst.inst_opcode <> DALLOCA /\ inst.inst_opcode <> BUMP) /\
    s.vs_inst_idx = 0 /\ fn_entry_label fn = SOME s.vs_current_bb ==>
    (?e. run_blocks fuel ctx fn s = Error e) \/
    lift_result (state_equiv {}) (execution_equiv {}) (execution_equiv {})
      (run_blocks fuel ctx fn s)
      (run_blocks fuel ctx (cse_function cutoff fn) s)
Proof
  rpt strip_tac >>
  simp[cse_function_def, GSYM stateEquivPropsTheory.result_equiv_is_lift_result] >>
  Cases_on `cse_iterate cutoff fn` >> simp[]
  >- (disj2_tac >> irule clear_nops_function_correct >> simp[]) >>
  qabbrev_tac `P = \f.
    wf_function f /\ cse_reachable_wf_ssa f /\ fn_inst_wf f /\
    EVERY (\i. ~is_alloca_op i.inst_opcode) (fn_insts f) /\
    (!inst. MEM inst (fn_insts f) ==> inst.inst_opcode <> DALLOCA /\ inst.inst_opcode <> BUMP) /\
    fn_entry_label f = SOME s.vs_current_bb` >>
  `P fn` by simp[Abbr `P`, wf_ssa_imp_cse_reachable_wf_ssa] >>
  `!g. P g ==> P (cse_single_pass cutoff g)` by (
    gen_tac >> simp[Abbr `P`] >> strip_tac >>
    simp[cse_single_pass_preserves_wf_function,
         cse_single_pass_preserves_cse_reachable_wf_ssa,
         cse_single_pass_preserves_fn_inst_wf,
         cse_single_pass_preserves_no_alloca,
         cse_single_pass_preserves_no_dynamic_alloca,
         cse_single_pass_cfg] >>
     mp_tac (Q.INST [`fn` |-> `g`, `cutoff` |-> `cutoff`]
       cse_single_pass_preserves_no_dynamic_alloca) >> simp[]) >>
  `P x` by metis_tac[cse_iterate_inv] >>
  `wf_function x` by fs[Abbr `P`] >>
  qspecl_then [
    `\f. (cse_single_pass cutoff f).fn_blocks <> f.fn_blocks`,
    `cse_single_pass cutoff`,
    `state_equiv {}`,
    `execution_equiv {}`,
    `\f. run_blocks fuel ctx f s`,
    `P`
  ] mp_tac owhile_lift_result_compose >>
  impl_tac
  >- (
    simp[state_equiv_refl, execution_equiv_refl] >>
    conj_tac >- metis_tac[state_equiv_trans] >>
    conj_tac >- metis_tac[execution_equiv_trans] >>
    rpt strip_tac >> fs[Abbr `P`] >>
    qspecl_then [`cutoff`, `fuel`, `ctx`, `x'`, `s`] mp_tac cse_single_pass_correct >>
    simp[]) >>
  disch_then (qspecl_then [`fn`, `x`] mp_tac) >>
  fs[cse_iterate_def, GSYM stateEquivPropsTheory.result_equiv_is_lift_result] >>
  strip_tac >- simp[] >>
  disj2_tac >>
  irule stateEquivPropsTheory.result_equiv_trans >>
  qexists_tac `run_blocks fuel ctx x s` >> simp[] >>
  irule clear_nops_function_correct >> simp[]
QED

Theorem cse_preserves_ssa_form:
  ∀cutoff fn. ssa_form fn ⇒ ssa_form (cse_function cutoff fn)
Proof
  rpt strip_tac >> simp[cse_function_def] >>
  Cases_on `cse_iterate cutoff fn` >> simp[] >>
  irule clear_nops_function_preserves_ssa >> fs[] >>
  irule (Q.SPEC `ssa_form` cse_iterate_inv) >>
  simp[cse_single_pass_preserves_ssa_form] >>
  qexistsl_tac [`cutoff`, `fn`] >> simp[]
QED

Theorem cse_preserves_wf_function:
  ∀cutoff fn. wf_function fn ⇒ wf_function (cse_function cutoff fn)
Proof
  rpt strip_tac >> simp[cse_function_def] >>
  Cases_on `cse_iterate cutoff fn` >> simp[] >>
  irule clear_nops_function_preserves_wf >> fs[] >>
  irule (Q.SPEC `wf_function` cse_iterate_inv) >>
  simp[cse_single_pass_preserves_wf_function] >>
  qexistsl_tac [`cutoff`, `fn`] >> simp[]
QED
