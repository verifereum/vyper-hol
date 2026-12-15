(* Conditional arms whose linked call returns a different physical type. *)

Theory bodySimIfExpWidened
Ancestors
  exprSimSource exprSimIfExp exprSimIfExpWidenedRoot exprSimIfExpWidenedSelectedCounted
  exprSimUnwrap loweringPosts exprLoweringProps loweringStateRelDefs gasOutcome
  entryDecodeStaticProps abiBuiltinEncodeWord
  exprSimHypsDefs
  list bodySim exprSimHyps exprSimOperators exprSimAttribute
  exprSimPlaces targetPlaceSim exprSimAggregates exprSimSend exprSimBuiltins exprSimECArith vyperAST
  vyperInterpreter vyperState vyperContext vyperTypeCallGraph
  popTargetPre[qualified] exprSimPopNestedLocalPost[qualified] exprSimPopNestedLocalRun[qualified]
  exprSimPopNestedLocalSuffix[qualified] finite_map[qualified]

Theorem body_ifexp_widened_call_arm:
  !cx v5 e1 e2 e3.
    (!s'' tv t. eval_expr cx e1 s'' = (INL tv,t) ==> body_expr_ok cx e2) /\
    (!s'' tv t. eval_expr cx e1 s'' = (INL tv,t) ==> body_expr_ok cx e3) /\
    body_expr_ok cx e1 ==>
    !tops ctx func cenv env ty es.
      body_inv tops ctx cenv cx /\
      expr_body_pre cenv cx env (IfExp v5 e1 e2 e3) es /\
      (?e. (e = e2 \/ e = e3) /\
           ~((int_calls_expr e = [] \/
              same_memory_layout cenv (lowered_value_type cenv e) (expr_type e)) /\
             post_value_type cenv e = expr_type e)) ==>
      expr_sim ctx func cenv cx ty (IfExp v5 e1 e2 e3) es /\
      expr_vv_sim ctx func cenv cx ty (IfExp v5 e1 e2 e3) es
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule expr_body_pre_ifexp >> strip_tac >>
  `acyclic_struct_metadata cenv.ce_struct_fields` by fs[body_inv_def] >>
  `expr_sim ctx func cenv cx (BaseT BoolT) e1 es` by metis_tac[body_expr_ok_def] >>
  `!tvt. evaluate_type (get_tenv cx) v5 = SOME tvt /\ ~is_word_type v5 ==>
    type_memory_bytes cenv v5 = type_memory_size tvt /\ type_memory_size tvt < 2 ** 64` by
    (rpt gen_tac >> disch_tac >>
     qspecl_then [`cenv`, `cx`, `env`, `IfExp v5 e1 e2 e3`, `es`, `tvt`] mp_tac
       expr_body_pre_copy_ok >> simp[expr_type_def]) >>
  `expr_vv_sim ctx func cenv cx ty (IfExp v5 e1 e2 e3) es` suffices_by
    (strip_tac >> simp[] >> irule expr_sim_of_vv_sim >>
     simp[post_value_type_def, expr_type_def]) >>
  irule compile_ifexp_from_arm >> simp[] >>
  conj_tac >- metis_tac[cj 2 compile_expr_grows] >>
  conj_tac >- metis_tac[cj 2 compile_expr_grows] >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qabbrev_tac `arm = if sel then e2 else e3` >>
  `expr_body_pre cenv cx env e1 (es with gas_obs := gs)` by simp[] >>
  drule_all expr_body_pre_eval >> strip_tac >>
  drule eval_expr_read_INL >> strip_tac >>
  Q.SUBGOAL_THEN `arm = e2 \/ arm = e3` assume_tac
  >- (Cases_on `sel` >> simp[Abbr `arm`]) >>
  `expr_body_pre cenv cx env arm es1 /\
   body_expr_ok cx arm /\ type_widens_to env.type_defs (expr_type arm) v5` by
    metis_tac[] >>
  `expr_sim ctx func cenv cx ty arm es1 /\ expr_vv_sim ctx func cenv cx ty arm es1` by
    metis_tac[body_expr_ok_def] >>
  (DISJ_CASES_THEN assume_tac (Q.SPEC `expr_type arm = v5` EXCLUDED_MIDDLE)
  >- suspend "equal_arm") >>
  `~is_word_type v5` by metis_tac[compileEnvTheory.type_widens_to_word] >>
  qpat_assum `expr_type arm <> v5` (fn th => simp[NoAsms, th, SF ETA_ss]) >>
  `gas_admissible (bind (eval_expr cx arm)
    (\r. bind (read_result cx r) (\w. return (Value w)))) expr_vv_res_ok es1` by
    fs[SF ETA_ss] >>
  mp_tac (Q.INST [`ce` |-> `cenv`, `e` |-> `arm`, `t` |-> `v5`,
    `c` |-> `e1`, `a` |-> `e2`, `b` |-> `e3`, `entry_es` |-> `es`,
    `es` |-> `es1`, `sa` |-> `se`, `sm` |-> `sea`, `sb` |-> `sx`,
    `vv` |-> `av`, `s0` |-> `u`] ifexp_narrow_arm_outcome) >>
  impl_tac >- simp[SF ETA_ss] >>
  simp[]
QED

Resume body_ifexp_widened_call_arm[equal_arm]:
  markerLib.RESUME_TAC >>
  qpat_assum `expr_type arm = v5` (fn th => simp[NoAsms, th, SF ETA_ss]) >>
  `gas_admissible (bind (eval_expr cx arm) (conditional_result cx)) expr_vv_res_ok es1` by
    fs[SF ETA_ss] >>
  `local_ptrs_rel func cenv es1.scopes u` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ _ /\ _`
       (fn th => qpat_assum `valid_horizon _ _ _ _`
         (strip_assume_tac o MATCH_MP th)) >>
     fs[stmt_state_rel_def, state_rel_def]) >>
  `!tvt. evaluate_type (get_tenv cx) v5 = SOME tvt ==>
     type_memory_bytes cenv v5 = type_memory_size tvt /\ type_memory_size tvt < dimword (:256)` by
    (gen_tac >> disch_tac >> Cases_on `is_word_type v5`
     >- (`type_memory_size tvt = 32` by metis_tac[word_type_memory_size] >>
         `type_memory_bytes cenv v5 = 32` by metis_tac[abi_builtin_encode_word_info] >>
         simp[wordsTheory.dimword_def]) >>
     `type_memory_bytes cenv v5 = type_memory_size tvt /\
      type_memory_size tvt < 2 ** 64` by metis_tac[] >>
     simp[] >> irule arithmeticTheory.LESS_TRANS >> qexists `2 ** 64` >>
     simp[wordsTheory.dimword_def]) >>
  mp_tac (Q.INST [`ce` |-> `cenv`, `e` |-> `arm`, `es` |-> `es1`,
    `c` |-> `e1`, `a` |-> `e2`, `b` |-> `e3`, `sc` |-> `se`, `sa` |-> `sea`,
    `sb` |-> `sx`, `vv` |-> `av`, `s0` |-> `u`] selected_ifexp_arm_outcome_refs) >>
  impl_tac
  >- (simp[expr_has_effect_thm] >>
      fs[expr_sim_inv_def] >>
      rpt conj_tac >> metis_tac[MEM]) >>
  simp[AC CONJ_ASSOC CONJ_COMM]
QED

Finalise body_ifexp_widened_call_arm
