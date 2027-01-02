(* Caller-side source layout facts for aggregate declaration relayout. *)
Theory annassignRelayoutSource
Ancestors
  vyperTypeArgFits vyperTypeValues[qualified] valueEncodingTyping[qualified]
  annassignRelayoutPost memoryLocalRhsProps exprSimIfExpCompat
  exprSimHyps exprSimHypsDefs exprSimSource typedMemoryCopy supportedTypes supportedStmts
  valueTypingMemoryProps loweringPosts vyperTypeSystem vyperTypeInvariants
  exprLowering compileEnv vyperValue vyperAST vyperInterpreter
Libs monadsyntax

Theorem arg_type_fits_source_assignable:
  (!t u. arg_type_fits t u ==>
    !tenv. assignable_type tenv u /\ well_formed_type tenv t ==>
      assignable_type tenv t) /\
  (!ts us. arg_types_fit ts us ==>
    !tenv. EVERY (assignable_type tenv) us /\ EVERY (well_formed_type tenv) ts ==>
      EVERY (assignable_type tenv) ts)
Proof
  ho_match_mp_tac arg_type_fits_ind >> rw[arg_type_fits_def] >>
  gvs[assignable_type_def] >>
  all_tac
  >>~- ([`assignable_type tenv t`],
     first_x_assum irule >> simp[] >>
     gvs[well_formed_type_def, optionTheory.IS_SOME_EXISTS] >>
     drule vyperTypeValuesTheory.evaluate_type_ArrayT_cases >>
     metis_tac[]) >>
  `EVERY (well_formed_type tenv) ts` by
    (gvs[well_formed_type_def, optionTheory.IS_SOME_EXISTS] >>
     drule vyperTypeValuesTheory.evaluate_type_TupleT_cases >> strip_tac >>
     gvs[listTheory.EVERY_MEM, listTheory.LIST_REL_EL_EQN,
         listTheory.MEM_EL] >>
     metis_tac[well_formed_type_def, optionTheory.IS_SOME_EXISTS]) >>
  metis_tac[arg_types_fit_LENGTH, listTheory.LENGTH_NIL]
QED

Theorem assignable_arg_val_wf:
  arg_type_fits sty dty /\ assignable_type tenv dty /\
  evaluate_type tenv sty = SOME stv /\ value_has_type stv v ==>
  val_wf stv v
Proof
  strip_tac >>
  `assignable_type tenv sty` by
    (irule (cj 1 arg_type_fits_source_assignable) >>
     conj_tac >- (qexists_tac `dty` >> simp[]) >> simp[well_formed_type_def]) >>
  irule (cj 1 valueEncodingTypingTheory.value_has_type_val_wf) >> simp[] >>
  drule_all vyperTypeValuesTheory.assignable_type_evaluate_no_inf >> simp[]
QED

Theorem annassign_relayout_source_classify:
  !cenv cx env e es.
    expr_body_pre cenv cx env e es /\ ~is_word_type (expr_type e) /\
    ~(lowered_value_type cenv e = expr_type e \/
      is_bytestring_type (expr_type e) /\
      is_bytestring_type (lowered_value_type cenv e) /\
      arg_type_fits (lowered_value_type cenv e) (expr_type e)) ==>
    ~is_bytestring_type (expr_type e) /\
    ~is_word_type (lowered_value_type cenv e) /\
    ~is_bytestring_type (lowered_value_type cenv e) /\
    post_value_type cenv e = lowered_value_type cenv e /\
    lowered_value_type cenv e <> expr_type e /\
    type_widens_to (get_tenv cx) (lowered_value_type cenv e) (expr_type e) /\
    ?stv. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME stv
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule expr_body_pre_var_types_well_formed >> strip_tac >>
  `well_typed_expr env e /\
   sfields_tenv_consistent cenv.ce_struct_fields env.type_defs /\
   (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
      cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty)` by
    gvs[expr_body_pre_def, expr_sim_inv_def, env_consistent_def,
        env_context_consistent_def] >>
  drule ifexp_lowered_type_classify >>
  disch_then (qspec_then `cenv` mp_tac) >>
  (impl_tac >- metis_tac[]) >> strip_tac >> gvs[] >>
  rename1 `expr_body_pre cenv cx env (Call ty (IntCall abstract fid) args drv) es` >>
  drule ifexp_body_pre_intcall_physical >> strip_tac >>
  `~is_bytestring_type ty` by
    (gvs[expr_type_def] >> metis_tac[compileEnvTheory.arg_type_fits_bytestring_source]) >>
  gvs[expr_type_def] >>
  drule ifexp_intcall_copy_source >> simp[] >> strip_tac >>
  `~is_word_type (lowered_value_type cenv (Call ty (IntCall abstract fid) args drv))` by
    metis_tac[return_source_word_widens_eq] >>
  `~is_bytestring_type (lowered_value_type cenv (Call ty (IntCall abstract fid) args drv))` by
    metis_tac[type_widens_from_bytestring] >>
  simp[]
QED

Theorem annassign_relayout_read_layout:
  !cenv cx env e es tops typ stv tyv gs v es'.
    expr_body_pre cenv cx env e es /\ supported_expr tops e /\
    cenv.ce_func_return_type = build_func_return_type tops /\
    supported_program tops /\ get_module_code cx NONE = SOME tops /\
    assignable_type (get_tenv cx) typ /\
  type_widens_to env.type_defs (expr_type e) typ /\
    evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME stv /\
    evaluate_type (get_tenv cx) typ = SOME tyv /\
    ~is_bytestring_type (lowered_value_type cenv e) /\
    (do r <- eval_expr cx e; read_result cx r od) (es with gas_obs := gs) = (INL v,es') ==>
    value_has_type stv v /\ value_has_type tyv v /\
    val_wf stv v /\ val_wf tyv v /\ val_footprint stv v = type_memory_size stv
Proof
  rpt gen_tac >> strip_tac >>
  `expr_body_pre cenv cx env e (es with gas_obs := gs)` by simp[] >>
  `expr_sim_inv cenv cx env (es with gas_obs := gs)` by fs[expr_body_pre_def] >>
  `value_runtime_typed env (lowered_value_type cenv e) v` by
    (drule_all memory_rhs_read_lowered_typed >> simp[]) >>
  `value_runtime_typed env typ v` by
    (drule_all memory_rhs_read_destination_typed >> simp[]) >>
  `value_has_type stv v /\ value_has_type tyv v` by
    metis_tac[memory_rhs_runtime_layout, optionTheory.SOME_11] >>
  `env.type_defs = get_tenv cx` by
    fs[expr_sim_inv_def,env_consistent_def,env_context_consistent_def] >>
  `assignable_type (get_tenv cx) (expr_type e)` by
    (Cases_on `expr_type e = typ` >- simp[] >>
     irule (cj 1 arg_type_fits_source_assignable) >>
     reverse conj_tac
     >- (drule expr_body_pre_type_evaluates >> simp[well_formed_type_def]) >>
     qexists_tac `typ` >> fs[type_widens_to_def]) >>
  drule_then assume_tac expr_body_pre_lowered_fits >>
  `val_wf stv v` by drule_all_then ACCEPT_TAC assignable_arg_val_wf >>
  `val_wf tyv v` by
    (irule (cj 1 valueEncodingTypingTheory.value_has_type_val_wf) >> simp[] >>
     drule_all vyperTypeValuesTheory.assignable_type_evaluate_no_inf >> simp[]) >>
  simp[] >>
  irule exprSimIfExpCompatTheory.nonbytes_evaluated_val_footprint >> goal_assum (drule_at Any) >> simp[] >>
  qexists_tac `get_tenv cx` >> simp[]
QED

Theorem arg_type_fits_memory_bytes_mono:
  (!sty dty. arg_type_fits sty dty ==>
    !cenv. type_memory_bytes cenv sty <= type_memory_bytes cenv dty) /\
  (!sts dts. arg_types_fit sts dts ==>
    !cenv. SUM (MAP (type_memory_bytes cenv) sts) <=
           SUM (MAP (type_memory_bytes cenv) dts))
Proof
  ho_match_mp_tac arg_type_fits_ind >>
  rpt conj_tac >> rpt gen_tac >>
  simp[arg_type_fits_def, type_memory_bytes_def] >>
  rpt strip_tac >> gvs[ETA_THM] >>
  all_tac
  >>~- ([`(_ + 31) DIV 32 <= _`],
    irule arithmeticTheory.DIV_LE_MONOTONE >> simp[]) >>
  metis_tac[arithmeticTheory.LESS_MONO_MULT2, arithmeticTheory.LESS_EQ_LESS_EQ_MONO]
QED

Theorem widening_memory_layout_bound:
  !cenv cx env es sty typ stv tyv.
    expr_sim_inv cenv cx env es /\
    type_widens_to (get_tenv cx) sty typ /\
    evaluate_type (get_tenv cx) sty = SOME stv /\
    evaluate_type (get_tenv cx) typ = SOME tyv /\
    type_memory_bytes cenv typ < 2 ** 64 ==>
    type_memory_bytes cenv sty = type_memory_size stv /\
    type_memory_bytes cenv typ = type_memory_size tyv /\
    type_memory_bytes cenv sty <= type_memory_bytes cenv typ /\
    type_memory_bytes cenv sty < dimword (:256)
Proof
  rpt gen_tac >> strip_tac >>
  `type_memory_bytes cenv sty <= type_memory_bytes cenv typ` by
    (fs[type_widens_to_def] >>
     metis_tac[cj 1 arg_type_fits_memory_bytes_mono]) >>
  `type_memory_bytes cenv sty = type_memory_size stv /\
   type_memory_bytes cenv typ = type_memory_size tyv` by
    metis_tac[expr_sim_inv_memory_size] >>
  gvs[wordsTheory.dimword_def] >> decide_tac
QED
