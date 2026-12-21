Theory vyperPinFoldProps
Ancestors
  vyperOriginFold vyperPinFold vyperConstEval vyperEvalPureExpr vyperContext vyperState vyperValue vyperAST
  vyperValueOperation vyperTypeExprSoundness vyperConstEvalProps

Theorem pin_constant_literal_evaluate:
  pin_constant_literal v = SOME l ==> evaluate_literal l = v
Proof
  Cases_on `v` >> rw[pin_constant_literal_def, constant_literal_def] >>
  simp[evaluate_literal_def]
QED

Theorem pin_literal_values_pure:
  pin_literal_values es = SOME vs ==>
  eval_pure_exprs cx st es = SOME vs
Proof
  qid_spec_tac `vs` >> Induct_on `es` >>
  simp[pin_literal_values_def, eval_pure_expr_def] >>
  Cases_on `h` >> simp[pin_literal_values_def] >>
  rw[AllCaseEqs()] >>
  gvs[eval_pure_expr_def, read_result_def, return_def]
QED

Theorem evaluate_type_empty_context:
  evaluate_type FEMPTY ty = SOME tv ==>
  evaluate_type tenv ty = SOME tv
Proof
  qid_spec_tac `tenv` >> ho_match_mp_tac finite_mapTheory.fmap_INDUCT >>
  simp[] >> rpt strip_tac >>
  irule (cj 1 evaluate_type_mono) >>
  qexists_tac `x` >> simp[finite_mapTheory.DOMSUB_FUPDATE_THM,
    finite_mapTheory.DOMSUB_NOT_IN_DOM]
QED

Theorem pin_literal_tree_mono[local]:
  (!tenv allow_empty e. pin_literal_tree tenv allow_empty e /\
    (!ty tv. evaluate_type tenv ty = SOME tv ==> evaluate_type tenv' ty = SOME tv) ==>
    pin_literal_tree tenv' allow_empty e) /\
  (!tenv allow_empty es. pin_literal_trees tenv allow_empty es /\
    (!ty tv. evaluate_type tenv ty = SOME tv ==> evaluate_type tenv' ty = SOME tv) ==>
    pin_literal_trees tenv' allow_empty es)
Proof
  ho_match_mp_tac pin_literal_tree_ind >>
  simp[pin_literal_tree_def, optionTheory.IS_SOME_EXISTS] >> metis_tac[]
QED

Theorem pin_literal_tree_empty_context:
  (pin_literal_tree FEMPTY allow_empty e ==> pin_literal_tree tenv allow_empty e) /\
  (pin_literal_trees FEMPTY allow_empty es ==> pin_literal_trees tenv allow_empty es)
Proof
  metis_tac[pin_literal_tree_mono, evaluate_type_empty_context]
QED

Theorem pin_literal_tree_type_builtin[simp]:
  ~pin_literal_tree tenv F (TypeBuiltin ty b typ es)
Proof
  Cases_on `b` >> Cases_on `es` >> simp[pin_literal_tree_def]
QED

Theorem pin_literal_tree_pure_mutual[local]:
  (!tenv allow_empty t. pin_literal_tree tenv allow_empty t /\ ~allow_empty /\
       (!ty tv. evaluate_type tenv ty = SOME tv ==>
                evaluate_type (get_tenv cx) ty = SOME tv) ==>
       ?v. eval_pure_expr cx st t = SOME (Value v)) /\
  (!tenv allow_empty ts. pin_literal_trees tenv allow_empty ts /\ ~allow_empty /\
        (!ty tv. evaluate_type tenv ty = SOME tv ==>
                 evaluate_type (get_tenv cx) ty = SOME tv) ==>
        ?vs. eval_pure_exprs cx st ts = SOME vs)
Proof
  ho_match_mp_tac pin_literal_tree_ind >>
  simp[pin_literal_tree_def, eval_pure_expr_def] >>
  conj_tac
  >- (rpt strip_tac >>
      gvs[optionTheory.IS_SOME_EXISTS] >>
      first_x_assum drule >> strip_tac >>
      gvs[evaluate_type_def, AllCaseEqs()] >>
      simp[builtin_args_length_ok_def, evaluate_builtin_def,
           is_self_codesize_def]) >>
  simp[builtin_args_length_ok_def, evaluate_builtin_def,
       is_self_codesize_def, compatible_bound_def] >>
  rpt strip_tac >>
  gvs[eval_pure_expr_def, read_result_def, return_def]
QED

Theorem pin_literal_tree_pure:
  pin_literal_tree FEMPTY F t ==> ?v. eval_pure_expr cx st t = SOME (Value v)
Proof
  metis_tac[pin_literal_tree_pure_mutual, evaluate_type_empty_context]
QED

Theorem pin_literal_trees_pure:
  pin_literal_trees FEMPTY F ts ==> ?vs. eval_pure_exprs cx st ts = SOME vs
Proof
  metis_tac[pin_literal_tree_pure_mutual, evaluate_type_empty_context]
QED

Theorem pin_literal_tree_context_pure:
  pin_literal_tree (get_tenv cx) F t ==>
  ?v. eval_pure_expr cx st t = SOME (Value v)
Proof
  metis_tac[pin_literal_tree_pure_mutual]
QED

Theorem pin_literal_trees_context_pure:
  pin_literal_trees (get_tenv cx) F ts ==>
  ?vs. eval_pure_exprs cx st ts = SOME vs
Proof
  metis_tac[pin_literal_tree_pure_mutual]
QED

Theorem pin_literal_trees_pure_EL[local]:
  !es vs n. pin_literal_trees (get_tenv cx) F es /\
    eval_pure_exprs cx st es = SOME vs /\ n < LENGTH es ==>
    LENGTH vs = LENGTH es /\
    eval_pure_expr cx st (EL n es) = SOME (Value (EL n vs))
Proof
  Induct >> simp[pin_literal_tree_def, eval_pure_expr_def] >>
  rpt gen_tac >> strip_tac >>
  drule pin_literal_tree_context_pure >>
  disch_then (qspec_then `st` strip_assume_tac) >>
  gvs[read_result_def, return_def, AllCaseEqs()] >>
  `LENGTH vs' = LENGTH es` by
    metis_tac[cj 2 eval_pure_to_eval_mutual,
      vyperInterpreterTheory.eval_exprs_length] >>
  Cases_on `n` >> gvs[]
QED

Theorem pin_literal_tree_context_subscript_pure:
  pin_literal_tree (get_tenv cx) F (Builtin (ArrayT elem bd) (MakeArray (SOME elem) bd) es) /\
  0 <= i /\ Num i < LENGTH es /\
  expr_type src = ArrayT elem bd /\
  eval_pure_expr cx st
    (Builtin (ArrayT elem bd) (MakeArray (SOME elem) bd) es) =
      SOME (Value av) /\
  eval_pure_expr cx st src = SOME (Value av) /\
  eval_pure_expr cx st index = SOME (Value (IntV i)) /\
  eval_pure_expr cx st (EL (Num i) es) = SOME (Value v) ==>
  eval_pure_expr cx st (Subscript ty src index) = SOME (Value v)
Proof
  strip_tac >>
  gvs[pin_literal_tree_def, optionTheory.IS_SOME_EXISTS] >>
  drule pin_literal_trees_context_pure >>
  disch_then (qspec_then `st` strip_assume_tac) >>
  drule_all pin_literal_trees_pure_EL >> strip_tac >>
  gvs[evaluate_type_def, AllCaseEqs()] >>
  gvs[eval_pure_expr_def, builtin_args_length_ok_def,
      evaluate_builtin_def, is_self_codesize_def] >>
  Cases_on `subscript_reads_base cx src index` >>
  simp[read_result_def, return_def, select_result_def,
       evaluate_type_def, bind_def, lift_option_type_def, lift_sum_def,
       evaluate_subscripts_def] >>
  Cases_on `bd` >>
  gvs[make_array_value_def, array_index_def, compatible_bound_def,
      enumerate_static_array_ALOOKUP, return_def, listTheory.oEL_THM] >>
  qspecl_then [`default_value tv`, `0`, `vs`, `Num i`]
    mp_tac enumerate_static_array_ALOOKUP >>
  simp[] >> disch_then SUBST1_TAC >>
  Cases_on `EL (Num i) vs = default_value tv` >> gvs[return_def]
QED

Theorem pin_literal_tree_subscript_pure:
  pin_literal_tree FEMPTY F (Builtin (ArrayT elem bd) (MakeArray (SOME elem) bd) es) /\
  0 <= i /\ Num i < LENGTH es /\
  expr_type src = ArrayT elem bd /\
  eval_pure_expr cx st
    (Builtin (ArrayT elem bd) (MakeArray (SOME elem) bd) es) =
      SOME (Value av) /\
  eval_pure_expr cx st src = SOME (Value av) /\
  eval_pure_expr cx st index = SOME (Value (IntV i)) /\
  eval_pure_expr cx st (EL (Num i) es) = SOME (Value v) ==>
  eval_pure_expr cx st (Subscript ty src index) = SOME (Value v)
Proof
  metis_tac[pin_literal_tree_context_subscript_pure,
            pin_literal_tree_empty_context]
QED

Theorem pin_fold_builtin_literal_pure:
  pin_fold_builtin ty b fs = Literal rt l /\
  MAP expr_type es = MAP expr_type fs /\
  (!vs. pin_literal_values fs = SOME vs ==>
        eval_pure_exprs cx st es = SOME vs) ==>
  eval_pure_expr cx st (Builtin ty b es) =
    SOME (Value (evaluate_literal l))
Proof
  Cases_on `ty` >> simp[pin_fold_builtin_def] >>
  Cases_on `b = Len`
  >- (gvs[] >> Cases_on `fs` >> simp[pin_foldable_builtin_def] >>
      Cases_on `t` >> simp[pin_foldable_builtin_def] >>
      Cases_on `h` >> simp[pin_foldable_builtin_def] >>
      rename1 `Literal _ lit` >> Cases_on `lit` >>
      simp[pin_foldable_builtin_def] >> rpt strip_tac >>
      gvs[pin_literal_values_def, evaluate_literal_def,
          eval_pure_expr_def, AllCaseEqs()] >>
      Cases_on `tv` >>
      gvs[read_result_def, return_def, raise_def] >>
      simp[result_array_length_def, read_result_def, return_def, bind_def] >>
      Cases_on `p` >>
      simp[result_array_length_def, read_result_def, bind_def,
           return_def] >>
      Cases_on `t'` >>
      gvs[result_array_length_def, read_result_def, bind_def, return_def] >>
      Cases_on `b'` >>
      gvs[read_place_def, read_storage_slot_def, bind_def, lift_option_def,
          vyperStorageTheory.decode_value_def,
          return_def, raise_def, AllCaseEqs()] >>
      rpt (BasicProvers.FULL_CASE_TAC >> gvs[return_def, raise_def])) >>
  Cases_on `b` >> gvs[pin_foldable_builtin_def] >>
  rpt strip_tac >>
  `LENGTH es = LENGTH fs` by metis_tac[listTheory.LENGTH_MAP] >>
  gvs[AllCaseEqs(), pin_fold_result_def] >>
  drule pin_constant_literal_evaluate >> strip_tac >>
  gvs[builtin_args_length_ok_def, pin_literal_values_def] >>
  qmatch_goalsub_abbrev_tac `Builtin out op args` >>
  `EVERY (\t. ?bt. t = BaseT bt) (MAP expr_type args)` by
    (simp[Abbr `args`] >> gvs[listTheory.EVERY_MAP, combinTheory.o_DEF] >>
     metis_tac[]) >>
  imp_res_tac evaluate_builtin_closed >>
  unabbrev_all_tac >>
  gvs[eval_pure_expr_def, pin_foldable_builtin_def,
      builtin_args_length_ok_def, is_self_codesize_def] >>
  gvs[pin_foldable_builtin_def]
QED

Theorem pin_fold_type_builtin_literal_pure:
  pin_fold_expr (TypeBuiltin ty tb typ []) = Literal rt l ==>
  eval_pure_expr cx st (TypeBuiltin ty tb typ []) =
    SOME (Value (evaluate_literal l))
Proof
  Cases_on `ty` >> Cases_on `tb` >>
  simp[pin_fold_expr_def, pin_fold_result_def, AllCaseEqs()] >>
  rpt strip_tac >> drule pin_constant_literal_evaluate >> strip_tac >>
  gvs[eval_pure_expr_def, type_builtin_args_length_ok_def,
      evaluate_type_builtin_def]
QED

Theorem pin_fold_builtin_cases[local]:
  !ty b fs. pin_fold_builtin ty b fs = Builtin ty b fs \/
  ?rt l. pin_fold_builtin ty b fs = Literal rt l
Proof
  rpt gen_tac >> Cases_on `ty` >> simp[pin_fold_builtin_def] >>
  rpt (BasicProvers.FULL_CASE_TAC >>
       gvs[pin_fold_result_def])
QED

Theorem pin_fold_exprs_types[local]:
  MAP expr_type (pin_fold_exprs es) = MAP expr_type es
Proof
  Induct_on `es` >> simp[pin_fold_expr_def]
QED

Theorem pin_fold_exprs_length[local]:
  LENGTH (pin_fold_exprs es) = LENGTH es
Proof
  Induct_on `es` >> simp[pin_fold_expr_def]
QED

Theorem pin_literal_values_trees[local]:
  !es vs. pin_literal_values es = SOME vs ==> pin_literal_trees tenv F es
Proof
  Induct >> simp[pin_literal_values_def, pin_literal_tree_def] >>
  Cases_on `h` >> simp[pin_literal_values_def] >>
  rpt strip_tac >> gvs[AllCaseEqs(), pin_literal_tree_def] >>
  metis_tac[]
QED

Theorem pin_fold_type_builtin_tree_pure[local]:
  pin_literal_tree tenv F (pin_fold_expr (TypeBuiltin ty tb typ [])) ==>
  ?v. eval_pure_expr cx st (TypeBuiltin ty tb typ []) = SOME (Value v) /\
      eval_pure_expr cx st (pin_fold_expr (TypeBuiltin ty tb typ [])) =
        SOME (Value v)
Proof
  strip_tac >>
  `?rt l. pin_fold_expr (TypeBuiltin ty tb typ []) = Literal rt l`
    suffices_by
      (rpt strip_tac >> drule pin_fold_type_builtin_literal_pure >>
       disch_then (qspecl_then [`st`, `cx`] assume_tac) >>
       gvs[eval_pure_expr_def]) >>
  Cases_on `ty` >> Cases_on `tb` >>
  gvs[pin_fold_expr_def, pin_fold_result_def, pin_literal_tree_def] >>
  rpt (BasicProvers.FULL_CASE_TAC >> gvs[pin_literal_tree_def])
QED

Theorem pin_fold_conditional_tree[local]:
  pin_literal_tree tenv F (pin_fold_conditional FEMPTY ty c x y) ==>
  ?b. c = Literal (BaseT BoolT) (BoolL b) /\
      pin_literal_tree tenv F x /\ pin_literal_tree tenv F y /\
      pin_fold_conditional FEMPTY ty c x y = (if b then x else y)
Proof
  Cases_on `c` >> simp[pin_fold_conditional_def, pin_literal_tree_def] >>
  rename1 `Literal ct lit` >> Cases_on `ct` >>
  simp[pin_fold_conditional_def, pin_literal_tree_def] >>
  Cases_on `b` >> Cases_on `lit` >>
  simp[pin_fold_conditional_def, pin_literal_tree_def] >>
  rpt (IF_CASES_TAC >> gvs[pin_literal_tree_def]) >>
  metis_tac[pin_literal_tree_empty_context]
QED

fun fold_conditional_pure_tac tenv fold_def fold =
  qmatch_goalsub_rename_tac `pin_literal_tree ^tenv F (^fold (IfExp ty condition yes no))` >>
  simp[fold_def] >> rpt strip_tac >>
  drule pin_fold_conditional_tree >> strip_tac >>
  `pin_literal_tree ^tenv F (^fold condition)` by simp[pin_literal_tree_def] >>
  Cases_on `b` >> gvs[] >>
  gvs[eval_pure_expr_def, evaluate_literal_def, read_result_def,
      conditional_result_def, bind_def, return_def, COND_RATOR] >> metis_tac[];

Theorem pin_fold_expr_tree_pure_mutual[local]:
  (!e. pin_literal_tree FEMPTY F (pin_fold_expr e) ==>
    ?v. eval_pure_expr cx st e = SOME (Value v) /\
        eval_pure_expr cx st (pin_fold_expr e) = SOME (Value v)) /\
  (!es. pin_literal_trees FEMPTY F (pin_fold_exprs es) ==>
    eval_pure_exprs cx st es = eval_pure_exprs cx st (pin_fold_exprs es))
Proof
  ho_match_mp_tac pin_fold_expr_ind >>
  rpt conj_tac >> rpt gen_tac
  >- (simp[pin_fold_expr_def] >> rpt strip_tac >>
      qspecl_then [`ty`, `b`, `pin_fold_exprs es`]
        strip_assume_tac pin_fold_builtin_cases
      >- (gvs[] >> drule pin_literal_tree_pure >>
          disch_then (qspecl_then [`st`, `cx`] strip_assume_tac) >>
          Cases_on `b` >> gvs[pin_literal_tree_def, vyperContextTheory.is_self_codesize_def] >>
          Cases_on `o'` >> gvs[pin_literal_tree_def, vyperContextTheory.is_self_codesize_def] >>
          Cases_on `b'` >> gvs[pin_literal_tree_def] >>
          gvs[eval_pure_expr_def, builtin_args_length_ok_def,
              pin_fold_exprs_types, pin_fold_exprs_length,
              vyperContextTheory.is_self_codesize_def]) >>
      gvs[pin_literal_tree_def] >>
      qexists_tac `evaluate_literal l` >>
      reverse conj_tac >- simp[eval_pure_expr_def] >>
      irule pin_fold_builtin_literal_pure >>
      qexists_tac `pin_fold_exprs es` >>
      simp[pin_fold_exprs_types] >>
      metis_tac[pin_literal_values_trees, pin_literal_values_pure])
  >- metis_tac[pin_fold_type_builtin_tree_pure]
  >- metis_tac[pin_fold_type_builtin_tree_pure]
  >- metis_tac[pin_fold_type_builtin_tree_pure]
  >- (simp[pin_fold_expr_def] >> rpt strip_tac >>
      Cases_on `pin_fold_expr e` >>
      gvs[pin_fold_subscript_def, pin_literal_tree_def] >>
      rename1 `Builtin aty b fs` >> Cases_on `b` >>
      gvs[pin_fold_subscript_def, pin_literal_tree_def] >>
      Cases_on `o'` >> gvs[pin_fold_subscript_def, pin_literal_tree_def] >>
      Cases_on `pin_fold_expr e'` >>
      gvs[pin_fold_subscript_def, pin_literal_tree_def] >>
      rename1 `Literal ity lit` >> Cases_on `lit` >>
      gvs[pin_fold_subscript_def, pin_literal_tree_def] >>
      IF_CASES_TAC >> gvs[pin_literal_tree_def] >>
      drule pin_literal_tree_pure >>
      disch_then (qspecl_then [`st`, `cx`] strip_assume_tac) >>
      rename1 `eval_pure_expr cx st (EL (Num i) fs) = SOME (Value selected)` >>
      qexists_tac `selected` >> reverse conj_tac >- simp[] >>
      irule pin_literal_tree_subscript_pure >>
      `expr_type e = ArrayT ty b'` by
        metis_tac[pin_fold_expr_type, expr_type_def] >>
      gvs[eval_pure_expr_def, evaluate_literal_def, pin_literal_tree_def] >>
      metis_tac[])
  >~ [`pin_literal_tree FEMPTY F (pin_fold_expr (IfExp _ _ _ _)) ==> _`]
  >- fold_conditional_pure_tac ``FEMPTY : nsid |-> type_args`` pin_fold_expr_def ``pin_fold_expr`` >>
  simp[pin_fold_expr_def, pin_literal_tree_def, eval_pure_expr_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem pin_fold_expr_tree_pure:
  pin_literal_tree FEMPTY F (pin_fold_expr e) ==>
  ?v. eval_pure_expr cx st e = SOME (Value v) /\
      eval_pure_expr cx st (pin_fold_expr e) = SOME (Value v)
Proof
  metis_tac[pin_fold_expr_tree_pure_mutual]
QED

(* Only a literal result replaces the original expression in consumers.
   A nonliteral normal form is used solely to classify provenance. *)
Theorem pin_nullary_type_builtin_exact[local]:
  eval_pure_expr cx st (TypeBuiltin ty tb typ []) = SOME (Value v) ==>
  eval_expr cx (TypeBuiltin ty tb typ []) st = (INL (Value v), st)
Proof
  simp[eval_pure_expr_def, vyperInterpreterTheory.evaluate_def,
       bind_def, return_def, type_check_def, assert_def, lift_sum_def] >>
  rpt strip_tac >>
  gvs[AllCaseEqs(), ignore_bind_def, assert_def, bind_def, return_def]
QED

Theorem pin_subscript_exact[local]:
  eval_pure_expr cx st e = SOME (Value w) /\
  eval_expr cx e st = (INL (Value w), st) /\
  eval_pure_expr cx st idx = SOME (Value i) /\
  eval_expr cx idx st = (INL (Value i), st) /\
  eval_pure_expr cx st (Subscript ty e idx) = SOME (Value v) ==>
  eval_expr cx (Subscript ty e idx) st = (INL (Value v), st)
Proof
  Cases_on `subscript_reads_base cx e idx` >>
  simp[eval_pure_expr_def, vyperInterpreterTheory.evaluate_def,
       read_result_def, return_def, bind_def, select_result_def,
       lift_option_type_def, lift_sum_def] >>
  rpt strip_tac >>
  gvs[read_result_def, select_result_def, lift_option_type_def,
      lift_sum_def, AllCaseEqs(), return_def, bind_def, raise_def] >>
  Cases_on `evaluate_type (get_tenv cx) (expr_type e)` >>
  gvs[return_def, raise_def] >>
  rename1 `evaluate_type _ _ = SOME base_tv` >>
  Cases_on `evaluate_subscripts base_tv w [ValueSubscript i]` >>
  gvs[return_def, raise_def]
QED

Theorem pin_len_exact[local]:
  eval_pure_expr cx st e = SOME (Value w) /\
  eval_expr cx e st = (INL (Value w), st) /\
  eval_pure_expr cx st (Builtin ty Len [e]) = SOME (Value v) ==>
  eval_expr cx (Builtin ty Len [e]) st = (INL (Value v), st)
Proof
  strip_tac >>
  gvs[eval_pure_expr_def, vyperInterpreterTheory.evaluate_def,
      builtin_args_length_ok_def, bind_def, type_check_def,
      assert_def, return_def] >>
  Cases_on `w` >>
  gvs[result_array_length_def, read_result_def, bind_def, return_def,
      raise_def, AllCaseEqs()] >>
  gvs[ignore_bind_def, assert_def, bind_def, return_def,
      result_array_length_def, read_result_def] >>
  rename1 `ArrayV av` >> Cases_on `av` >>
  gvs[result_array_length_def, read_result_def, bind_def, return_def,
      raise_def, AllCaseEqs()]
QED

Theorem pin_fold_builtin_tree_provenance[local]:
  pin_literal_tree tenv F (pin_fold_builtin ty b fs) ==>
  pin_literal_trees tenv F fs /\
  (b = Len \/ pin_foldable_builtin b \/ ?elem bd. b = MakeArray elem bd)
Proof
  strip_tac >>
  qspecl_then [`ty`, `b`, `fs`] strip_assume_tac pin_fold_builtin_cases
  >- (gvs[] >> Cases_on `b` >> gvs[pin_literal_tree_def] >>
      Cases_on `o'` >> gvs[pin_literal_tree_def] >>
      Cases_on `b'` >> gvs[pin_literal_tree_def]) >>
  Cases_on `ty` >> gvs[pin_fold_builtin_def] >>
  Cases_on `b = Len`
  >- (gvs[] >> Cases_on `fs` >> gvs[pin_literal_values_def, pin_foldable_builtin_def, pin_literal_tree_def] >>
      Cases_on `t` >> gvs[pin_literal_values_def, pin_foldable_builtin_def, pin_literal_tree_def] >>
      Cases_on `h` >> gvs[pin_literal_values_def, pin_foldable_builtin_def, pin_literal_tree_def] >>
      rename1 `Literal _ lit` >> Cases_on `lit` >>
      gvs[pin_foldable_builtin_def, pin_literal_tree_def]) >>
  gvs[AllCaseEqs(), pin_fold_result_def] >>
  metis_tac[pin_literal_values_trees]
QED

Theorem pin_closed_builtin_exact[local]:
  (pin_foldable_builtin b \/ (?elem bd. b = MakeArray elem bd)) /\
  eval_pure_exprs cx st es = SOME vs /\
  eval_exprs cx es st = (INL vs, st) /\
  eval_pure_expr cx st (Builtin ty b es) = SOME (Value v) ==>
  eval_expr cx (Builtin ty b es) st = (INL (Value v), st)
Proof
  Cases_on `b` >>
  simp[pin_foldable_builtin_def, eval_pure_expr_def,
       vyperInterpreterTheory.evaluate_def,
       vyperInterpreterTheory.precompile_call_success_def,
       bind_def, ignore_bind_def, type_check_def, assert_def,
       return_def, get_accounts_def, lift_sum_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  simp[return_def] >>
  Cases_on `b'` >> gvs[return_def]
QED

fun fold_conditional_exact_tac tenv fold_def fold fold_tree_pure =
  qmatch_goalsub_rename_tac `pin_literal_tree ^tenv F (^fold (IfExp ty condition yes no))` >>
  simp[fold_def] >> rpt strip_tac >>
  drule pin_fold_conditional_tree >> strip_tac >>
  `pin_literal_tree ^tenv F (^fold condition)` by simp[pin_literal_tree_def] >>
  `eval_pure_expr cx st condition = SOME (Value (BoolV b))` by
    (qpat_x_assum `pin_literal_tree ^tenv F (^fold condition)`
       (mp_tac o MATCH_MP fold_tree_pure) >>
     strip_tac >> gvs[eval_pure_expr_def, evaluate_literal_def]) >>
  `eval_expr cx condition st = (INL (Value (BoolV b)),st)` by metis_tac[] >>
  `?w. eval_pure_expr cx st (if b then yes else no) = SOME (Value w)` by
    (Cases_on `b` >> metis_tac[fold_tree_pure]) >>
  `eval_expr cx (if b then yes else no) st = (INL (Value w),st)` by
    (Cases_on `b` >> metis_tac[]) >>
  Cases_on `b` >>
  gvs[eval_pure_expr_def, Once vyperInterpreterTheory.evaluate_def,
      vyperInterpreterTheory.switch_BoolV_def, bind_def, read_result_def,
      conditional_result_def, return_def, COND_RATOR];

Theorem pin_fold_tree_exact_mutual[local]:
  (!e. pin_literal_tree FEMPTY F (pin_fold_expr e) ==> !v.
    eval_pure_expr cx st e = SOME (Value v) ==>
    eval_expr cx e st = (INL (Value v), st)) /\
  (!es. pin_literal_trees FEMPTY F (pin_fold_exprs es) ==> !vs.
    eval_pure_exprs cx st es = SOME vs ==>
    EVERY2 (\e v. eval_expr cx e st = (INL (Value v), st)) es vs /\
    eval_exprs cx es st = (INL vs, st))
Proof
  ho_match_mp_tac pin_fold_expr_ind >>
  rpt conj_tac >> rpt gen_tac
  >- (simp[pin_fold_expr_def] >> rpt strip_tac >>
      drule pin_fold_builtin_tree_provenance >> strip_tac >>
      `?vs. eval_pure_exprs cx st es = SOME vs` by
        metis_tac[cj 2 pin_fold_expr_tree_pure_mutual,
                  pin_literal_trees_pure] >>
      first_x_assum drule >> disch_then drule >> strip_tac >>
      Cases_on `b = Len`
      >- (gvs[] >> Cases_on `es` >>
          gvs[eval_pure_expr_def] >> Cases_on `t` >>
          gvs[eval_pure_expr_def] >>
          gvs[pin_fold_expr_def, pin_literal_tree_def] >>
          drule pin_fold_expr_tree_pure >>
          disch_then (qspecl_then [`st`, `cx`] strip_assume_tac) >>
          gvs[read_result_def, return_def] >>
          irule pin_len_exact >>
          simp[eval_pure_expr_def]) >>
      irule pin_closed_builtin_exact >>
      metis_tac[])
  >- metis_tac[pin_nullary_type_builtin_exact]
  >- metis_tac[pin_nullary_type_builtin_exact]
  >- metis_tac[pin_nullary_type_builtin_exact]
  >- (simp[pin_fold_expr_def] >> rpt strip_tac >>
      Cases_on `pin_fold_expr e` >>
      gvs[pin_fold_subscript_def, pin_literal_tree_def] >>
      rename1 `Builtin aty b fs` >> Cases_on `b` >>
      gvs[pin_fold_subscript_def, pin_literal_tree_def] >>
      Cases_on `o'` >> gvs[pin_fold_subscript_def, pin_literal_tree_def] >>
      Cases_on `pin_fold_expr e'` >>
      gvs[pin_fold_subscript_def, pin_literal_tree_def] >>
      rename1 `Literal ity lit` >> Cases_on `lit` >>
      gvs[pin_fold_subscript_def, pin_literal_tree_def] >>
      qpat_x_assum `pin_literal_tree FEMPTY F _` mp_tac >>
      IF_CASES_TAC >> gvs[pin_literal_tree_def] >> strip_tac >>
      `pin_literal_tree FEMPTY F (pin_fold_expr e)` by simp[pin_literal_tree_def] >>
      `pin_literal_tree FEMPTY F (pin_fold_expr e')` by simp[pin_literal_tree_def] >>
      `?w. eval_pure_expr cx st e = SOME (Value w)` by
        metis_tac[pin_fold_expr_tree_pure] >>
      `?i. eval_pure_expr cx st e' = SOME (Value i)` by
        metis_tac[pin_fold_expr_tree_pure] >>
      irule pin_subscript_exact >> metis_tac[pin_literal_tree_def])
  >~ [`pin_literal_tree FEMPTY F (pin_fold_expr (IfExp _ _ _ _)) ==> _`]
  >- fold_conditional_exact_tac ``FEMPTY : nsid |-> type_args`` pin_fold_expr_def ``pin_fold_expr``
       pin_fold_expr_tree_pure >>
  simp[pin_fold_expr_def, pin_literal_tree_def, eval_pure_expr_def,
       vyperInterpreterTheory.evaluate_def, return_def] >>
  rpt strip_tac >>
  drule pin_fold_expr_tree_pure >>
  disch_then (qspecl_then [`st`, `cx`] strip_assume_tac) >>
  gvs[read_result_def, return_def, AllCaseEqs()] >>
  gvs[bind_def, read_result_def, return_def]
QED

Theorem pin_fold_expr_literal_sound:
  pin_fold_expr e = Literal ty l ==>
  eval_expr cx e st = (INL (Value (evaluate_literal l)), st)
Proof
  strip_tac >>
  `pin_literal_tree FEMPTY F (pin_fold_expr e)` by simp[pin_literal_tree_def] >>
  drule pin_fold_expr_tree_pure >>
  disch_then (qspecl_then [`st`, `cx`] strip_assume_tac) >>
  gvs[eval_pure_expr_def] >>
  irule (cj 1 pin_fold_tree_exact_mutual) >>
  simp[pin_literal_tree_def]
QED

Theorem origin_fold_values_types[local]:
  MAP expr_type (origin_fold_values es) = MAP expr_type es
Proof
  Induct_on `es` >> simp[origin_fold_value_def]
QED

Theorem origin_fold_values_length[local]:
  LENGTH (origin_fold_values es) = LENGTH es
Proof
  Induct_on `es` >> simp[origin_fold_value_def]
QED

Theorem origin_fold_builtin_tree[local]:
  pin_literal_tree tenv F (origin_fold_builtin ty b es) ==>
  origin_fold_builtin ty b es = pin_fold_builtin ty b es
Proof
  Cases_on `b` >>
  rw[origin_fold_builtin_def] >>
  Cases_on `es` >> gvs[pin_literal_tree_def] >>
  qmatch_goalsub_rename_tac `pin_fold_builtin ty _ (first::remaining)` >>
  Cases_on `first` >> gvs[pin_literal_tree_def] >>
  qmatch_goalsub_rename_tac
    `pin_fold_builtin ty _ (Literal _ first_literal::remaining)` >>
  Cases_on `first_literal` >> gvs[pin_literal_tree_def] >>
  Cases_on `remaining` >> gvs[pin_literal_tree_def] >>
  qmatch_goalsub_rename_tac
    `pin_fold_builtin ty _ (Literal _ (IntL _)::second::rest)` >>
  Cases_on `second` >> gvs[pin_literal_tree_def] >>
  qmatch_goalsub_rename_tac
    `pin_fold_builtin ty _ (Literal _ (IntL _)::Literal _ second_literal::rest)` >>
  Cases_on `second_literal` >> gvs[pin_literal_tree_def] >>
  Cases_on `rest` >> gvs[pin_literal_tree_def]
QED

Theorem origin_fold_value_tree_pure_mutual[local]:
  (!e. pin_literal_tree (get_tenv cx) F (origin_fold_value e) ==>
    ?v. eval_pure_expr cx st e = SOME (Value v) /\
        eval_pure_expr cx st (origin_fold_value e) = SOME (Value v)) /\
  (!es. pin_literal_trees (get_tenv cx) F (origin_fold_values es) ==>
    eval_pure_exprs cx st es = eval_pure_exprs cx st (origin_fold_values es))
Proof
  ho_match_mp_tac origin_fold_value_ind >>
  rpt conj_tac >> rpt gen_tac
  >- (simp[origin_fold_value_def] >> rpt strip_tac >>
      drule origin_fold_builtin_tree >> strip_tac >> gvs[] >>
      qspecl_then [`ty`, `b`, `origin_fold_values es`]
        strip_assume_tac pin_fold_builtin_cases
      >- (gvs[] >> drule pin_literal_tree_context_pure >>
          disch_then (qspec_then `st` strip_assume_tac) >>
          Cases_on `b` >> gvs[pin_literal_tree_def, vyperContextTheory.is_self_codesize_def] >>
          Cases_on `o'` >> gvs[pin_literal_tree_def, vyperContextTheory.is_self_codesize_def] >>
          Cases_on `b'` >> gvs[pin_literal_tree_def] >>
          gvs[eval_pure_expr_def, builtin_args_length_ok_def,
              origin_fold_values_types, origin_fold_values_length,
              vyperContextTheory.is_self_codesize_def]) >>
      gvs[pin_literal_tree_def] >>
      qexists_tac `evaluate_literal l` >>
      reverse conj_tac >- simp[eval_pure_expr_def] >>
      irule pin_fold_builtin_literal_pure >>
      qexists_tac `origin_fold_values es` >>
      simp[origin_fold_values_types] >>
      metis_tac[pin_literal_values_trees, pin_literal_values_pure])
  >- (simp[origin_fold_value_def] >> metis_tac[pin_fold_type_builtin_tree_pure])
  >- (simp[origin_fold_value_def] >> metis_tac[pin_fold_type_builtin_tree_pure])
  >- (simp[origin_fold_value_def] >> metis_tac[pin_fold_type_builtin_tree_pure])
  >~ [`pin_literal_tree (get_tenv cx) F (origin_fold_value (IfExp _ _ _ _)) ==> _`]
  >- fold_conditional_pure_tac ``get_tenv cx`` origin_fold_value_def ``origin_fold_value`` >>
  simp[origin_fold_value_def, pin_literal_tree_def, eval_pure_expr_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem origin_fold_tree_exact_mutual[local]:
  (!e. pin_literal_tree (get_tenv cx) F (origin_fold_value e) ==> !v.
    eval_pure_expr cx st e = SOME (Value v) ==>
    eval_expr cx e st = (INL (Value v), st)) /\
  (!es. pin_literal_trees (get_tenv cx) F (origin_fold_values es) ==> !vs.
    eval_pure_exprs cx st es = SOME vs ==>
    EVERY2 (\e v. eval_expr cx e st = (INL (Value v), st)) es vs /\
    eval_exprs cx es st = (INL vs, st))
Proof
  ho_match_mp_tac origin_fold_value_ind >>
  rpt conj_tac >> rpt gen_tac
  >- (simp[origin_fold_value_def] >> rpt strip_tac >>
      drule origin_fold_builtin_tree >> strip_tac >> gvs[] >>
      drule pin_fold_builtin_tree_provenance >> strip_tac >>
      `?vs. eval_pure_exprs cx st es = SOME vs` by
        metis_tac[cj 2 origin_fold_value_tree_pure_mutual,
                  pin_literal_trees_context_pure] >>
      first_x_assum drule >> disch_then drule >> strip_tac >>
      Cases_on `b = Len`
      >- (gvs[] >> Cases_on `es` >>
          gvs[eval_pure_expr_def] >> Cases_on `t` >>
          gvs[eval_pure_expr_def] >>
          gvs[origin_fold_value_def, pin_literal_tree_def] >>
          drule (cj 1 origin_fold_value_tree_pure_mutual) >>
          disch_then (qspec_then `st` strip_assume_tac) >>
          gvs[read_result_def, return_def] >>
          irule pin_len_exact >>
          simp[eval_pure_expr_def]) >>
      irule pin_closed_builtin_exact >> metis_tac[])
  >- metis_tac[pin_nullary_type_builtin_exact]
  >- metis_tac[pin_nullary_type_builtin_exact]
  >- metis_tac[pin_nullary_type_builtin_exact]
  >~ [`pin_literal_tree (get_tenv cx) F (origin_fold_value (IfExp _ _ _ _)) ==> _`]
  >- fold_conditional_exact_tac ``get_tenv cx`` origin_fold_value_def ``origin_fold_value``
       (cj 1 origin_fold_value_tree_pure_mutual) >>
  simp[origin_fold_value_def, pin_literal_tree_def, eval_pure_expr_def,
       vyperInterpreterTheory.evaluate_def, return_def] >>
  rpt strip_tac >>
  drule (cj 1 origin_fold_value_tree_pure_mutual) >>
  disch_then (qspec_then `st` strip_assume_tac) >>
  gvs[read_result_def, return_def, AllCaseEqs()] >>
  gvs[bind_def, read_result_def, return_def]
QED

Theorem origin_fold_value_literal_sound:
  origin_fold_value e = Literal ty l ==>
  eval_expr cx e st = (INL (Value (evaluate_literal l)), st)
Proof
  strip_tac >>
  `pin_literal_tree (get_tenv cx) F (origin_fold_value e)` by simp[pin_literal_tree_def] >>
  drule (CONJUNCT1 origin_fold_value_tree_pure_mutual) >>
  disch_then (qspec_then `st` strip_assume_tac) >>
  gvs[eval_pure_expr_def] >>
  irule (cj 1 origin_fold_tree_exact_mutual) >>
  simp[pin_literal_tree_def]
QED

Theorem pin_literal_tree_exact_mutual[local]:
  (!tenv allow_empty e. pin_literal_tree tenv allow_empty e /\ ~allow_empty /\
    (!ty tv. evaluate_type tenv ty = SOME tv ==>
             evaluate_type (get_tenv cx) ty = SOME tv) ==>
    !v. eval_pure_expr cx st e = SOME (Value v) ==>
    eval_expr cx e st = (INL (Value v), st)) /\
  (!tenv allow_empty es. pin_literal_trees tenv allow_empty es /\ ~allow_empty /\
    (!ty tv. evaluate_type tenv ty = SOME tv ==>
             evaluate_type (get_tenv cx) ty = SOME tv) ==>
    !vs. eval_pure_exprs cx st es = SOME vs ==>
    eval_exprs cx es st = (INL vs, st))
Proof
  ho_match_mp_tac pin_literal_tree_ind >>
  simp[pin_literal_tree_def] >> rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
  gvs[]
  >~ [`eval_expr cx (Builtin _ (MakeArray _ _) _) st = _`]
  >- (irule pin_closed_builtin_exact >>
      gvs[eval_pure_expr_def, is_self_codesize_def, AllCaseEqs()] >>
      metis_tac[])
  >~ [`eval_expr cx (Builtin _ (MakeArray _ _) _) st = _`]
  >- (irule pin_closed_builtin_exact >>
      gvs[eval_pure_expr_def, is_self_codesize_def, AllCaseEqs()] >>
      metis_tac[]) >>
  gvs[eval_pure_expr_def, Once vyperInterpreterTheory.evaluate_def,
      return_def, bind_def, read_result_def] >>
  `?w. eval_pure_expr cx st e = SOME (Value w)` by
    metis_tac[cj 1 pin_literal_tree_pure_mutual] >>
  gvs[read_result_def, return_def, bind_def, AllCaseEqs()]
QED

Theorem pin_literal_tree_exact:
  pin_literal_tree FEMPTY F e /\ eval_pure_expr cx st e = SOME (Value v) ==>
  eval_expr cx e st = (INL (Value v),st)
Proof
  metis_tac[pin_literal_tree_exact_mutual, evaluate_type_empty_context]
QED

Theorem pin_literal_tree_context_exact:
  pin_literal_tree (get_tenv cx) F e /\ eval_pure_expr cx st e = SOME (Value v) ==>
  eval_expr cx e st = (INL (Value v),st)
Proof
  metis_tac[pin_literal_tree_exact_mutual]
QED

Theorem pin_literal_trees_EL[local]:
  !es n. pin_literal_trees tenv F es /\ n < LENGTH es ==>
    pin_literal_tree tenv F (EL n es)
Proof
  Induct >> simp[pin_literal_tree_def] >> Cases_on `n` >> simp[]
QED

Theorem pin_fold_context_subscript_eval_eq:
  eval_expr cx (pin_fold_subscript (get_tenv cx) ty arr index) st =
  eval_expr cx (Subscript ty arr index) st
Proof
  Cases_on `arr` >> simp[pin_fold_subscript_def] >>
  rename1 `Builtin aty b es` >> Cases_on `b` >>
  simp[pin_fold_subscript_def] >>
  Cases_on `o'` >> simp[pin_fold_subscript_def] >>
  Cases_on `index` >> simp[pin_fold_subscript_def] >>
  rename1 `Literal ity lit` >> Cases_on `lit` >>
  simp[pin_fold_subscript_def] >>
  IF_CASES_TAC >> simp[] >>
  qpat_x_assum `pin_literal_tree _ F _ /\ _` strip_assume_tac >>
  qmatch_goalsub_rename_tac `Subscript elem (Builtin aty (MakeArray (SOME elem) bd) es) (Literal ity (IntL i))` >>
  `?av. eval_pure_expr cx st (Builtin aty (MakeArray (SOME elem) bd) es) =
          SOME (Value av)` by metis_tac[pin_literal_tree_context_pure] >>
  `pin_literal_tree (get_tenv cx) F (EL (Num i) es)` by
    metis_tac[pin_literal_trees_EL, pin_literal_tree_def] >>
  `?v. eval_pure_expr cx st (EL (Num i) es) = SOME (Value v)` by
    metis_tac[pin_literal_tree_context_pure] >>
  `eval_pure_expr cx st (Literal ity (IntL i)) = SOME (Value (IntV i))` by
    simp[eval_pure_expr_def, evaluate_literal_def] >>
  `eval_expr cx (Literal ity (IntL i)) st = (INL (Value (IntV i)),st)` by
    simp[vyperInterpreterTheory.evaluate_def, evaluate_literal_def, return_def] >>
  `aty = ArrayT elem bd` by fs[pin_literal_tree_def] >>
  `eval_pure_expr cx st (Subscript elem (Builtin aty (MakeArray (SOME elem) bd) es)
      (Literal ity (IntL i))) = SOME (Value v)` by
    (irule pin_literal_tree_context_subscript_pure >>
     gvs[expr_type_def] >> metis_tac[]) >>
  imp_res_tac pin_literal_tree_context_exact >>
  metis_tac[pin_subscript_exact]
QED

Theorem pin_fold_conditional_eval_eq_aux[local]:
  (!e. pin_literal_tree tenv F e ==> pin_literal_tree (get_tenv cx) F e) ==>
  eval_expr cx (pin_fold_conditional tenv ty c x y) st =
  eval_expr cx (IfExp ty c x y) st
Proof
  strip_tac >> Cases_on `c` >> simp[pin_fold_conditional_def] >>
  BasicProvers.every_case_tac >> gvs[] >>
  `?v. eval_expr cx x st = (INL (Value v),st)` by
    metis_tac[pin_literal_tree_context_pure, pin_literal_tree_context_exact] >>
  `?v. eval_expr cx y st = (INL (Value v),st)` by
    metis_tac[pin_literal_tree_context_pure, pin_literal_tree_context_exact] >>
  `!b. eval_expr cx (Literal (BaseT BoolT) (BoolL b)) st =
       (INL (Value (BoolV b)),st)` by
    simp[Once vyperInterpreterTheory.evaluate_def, evaluate_literal_def, return_def] >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [vyperInterpreterTheory.evaluate_def])) >>
  gvs[vyperInterpreterTheory.switch_BoolV_def, evaluate_literal_def,
      conditional_result_def, bind_def, read_result_def, return_def, COND_RATOR]
QED

Theorem pin_fold_conditional_eval_eq:
  eval_expr cx (pin_fold_conditional FEMPTY ty c x y) st =
  eval_expr cx (IfExp ty c x y) st
Proof
  metis_tac[pin_fold_conditional_eval_eq_aux, pin_literal_tree_empty_context]
QED

Theorem pin_fold_context_conditional_eval_eq:
  eval_expr cx (pin_fold_conditional (get_tenv cx) ty c x y) st =
  eval_expr cx (IfExp ty c x y) st
Proof
  irule pin_fold_conditional_eval_eq_aux >> simp[]
QED

Theorem pin_fold_expr_tree_sound:
  pin_literal_tree FEMPTY F (pin_fold_expr e) ==>
  eval_expr cx (pin_fold_expr e) st = eval_expr cx e st
Proof
  strip_tac >>
  drule pin_fold_expr_tree_pure >>
  disch_then (qspecl_then [`st`, `cx`] strip_assume_tac) >>
  imp_res_tac (cj 1 pin_fold_tree_exact_mutual) >>
  imp_res_tac pin_literal_tree_exact >> simp[]
QED

Theorem origin_fold_value_context_tree_sound:
  pin_literal_tree (get_tenv cx) F (origin_fold_value e) ==>
  eval_expr cx (origin_fold_value e) st = eval_expr cx e st
Proof
  strip_tac >>
  drule (cj 1 origin_fold_value_tree_pure_mutual) >>
  disch_then (qspec_then `st` strip_assume_tac) >>
  imp_res_tac (cj 1 origin_fold_tree_exact_mutual) >>
  imp_res_tac pin_literal_tree_context_exact >> simp[]
QED

Theorem origin_fold_value_tree_sound:
  pin_literal_tree FEMPTY F (origin_fold_value e) ==>
  eval_expr cx (origin_fold_value e) st = eval_expr cx e st
Proof
  metis_tac[origin_fold_value_context_tree_sound, pin_literal_tree_empty_context]
QED
