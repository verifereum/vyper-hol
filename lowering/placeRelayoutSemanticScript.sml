(* Semantic layout and invariant boundary, independent of compiler states. *)
Theory placeRelayoutSemantic
Ancestors
  placeRelayoutBounds
  bodySimAugPlaceLoad annassignRelayoutSource assignRelayoutCaller
  exprSimSource exprSimHyps vyperStoragePlaceProvenance typedMemoryCopy
  vyperTypeArgFits vyperTypeInvariants exprSimHypsDefs
  exprSimIfExpCompat vyperTypeSystem vyperAST compileEnv
  placeMemoryTypeInterfaces[qualified]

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

Theorem arg_type_fits_source_evaluates_slots[local]:
  (!t u. arg_type_fits t u ==>
    !tenv uv. evaluate_type tenv u = SOME uv ==>
      ?tv. evaluate_type tenv t = SOME tv /\
           type_slot_size tv <= type_slot_size uv) /\
  (!ts us. arg_types_fit ts us ==>
    !tenv uvs. OPT_MMAP (evaluate_type tenv) us = SOME uvs ==>
      ?tvs. OPT_MMAP (evaluate_type tenv) ts = SOME tvs /\
            type_slot_size_list tvs <= type_slot_size_list uvs)
Proof
  ho_match_mp_tac arg_type_fits_ind >> rw[arg_type_fits_def] >> gvs[]
  >>~- ([`evaluate_type tenv (BaseT _) = SOME _`],
    fs[vyperValueTheory.evaluate_type_def, AllCaseEqs(),
       vyperValueTheory.type_slot_size_def] >>
    qpat_assum `n <= m` (assume_tac o MATCH_MP exprSimPropsTheory.word_size_monotone) >>
    gvs[vyperValueTheory.type_slot_size_def] >> decide_tac)
  >>~- ([`evaluate_type tenv (ArrayT _ _) = SOME _`],
    fs[vyperValueTheory.evaluate_type_def, AllCaseEqs()] >>
    res_tac >>
    rename1 `type_slot_size src_elem <= type_slot_size dst_elem` >>
    `type_slot_size src_elem <> 0` by
      (mp_tac (Q.SPECL [`t`, `u`, `src_elem`, `dst_elem`]
         (cj 1 placeMemoryTypeInterfacesTheory.arg_type_fits_zero_slots)) >>
       simp[] >> decide_tac) >>
    gvs[vyperValueTheory.type_slot_size_def, arithmeticTheory.LE_MULT_LCANCEL]
    >>~- ([`m * type_slot_size src_elem < _`],
      irule arithmeticTheory.LESS_EQ_LESS_TRANS >>
      qexists_tac `m * type_slot_size dst_elem` >>
      simp[arithmeticTheory.LE_MULT_LCANCEL]) >>
    `n * type_slot_size src_elem <= m * type_slot_size dst_elem` by
      (irule arithmeticTheory.LESS_MONO_MULT2 >> simp[]) >>
    decide_tac)
  >>~- ([`evaluate_type tenv (TupleT _) = SOME _`],
    fs[vyperValueTheory.evaluate_type_def, vyperValueTheory.evaluate_types_OPT_MMAP,
       AllCaseEqs()] >>
    res_tac >> gvs[vyperValueTheory.type_slot_size_def] >> decide_tac)
  >> gvs[listTheory.OPT_MMAP_def, optionTheory.OPTION_BIND_EQUALS_OPTION] >>
  res_tac >> simp[vyperValueTheory.type_slot_size_def] >> decide_tac
QED

Theorem arg_type_fits_source_well_formed:
  (!t u. arg_type_fits t u ==>
    !tenv. well_formed_type tenv u ==> well_formed_type tenv t) /\
  (!ts us. arg_types_fit ts us ==>
    !tenv. EVERY (well_formed_type tenv) us ==> EVERY (well_formed_type tenv) ts)
Proof
  conj_tac
  >- (simp[well_formed_type_def, optionTheory.IS_SOME_EXISTS] >>
      metis_tac[cj 1 arg_type_fits_source_evaluates_slots]) >>
  `!tenv ls. EVERY (well_formed_type tenv) ls <=>
     IS_SOME (OPT_MMAP (evaluate_type tenv) ls)` by
    simp[listTheory.IS_SOME_OPT_MMAP, listTheory.EVERY_MAP, listTheory.EVERY_MEM,
         combinTheory.o_DEF, well_formed_type_def] >>
  simp[optionTheory.IS_SOME_EXISTS] >>
  metis_tac[cj 2 arg_type_fits_source_evaluates_slots]
QED

Theorem strict_widened_assignment_nonword:
  expr_body_pre cenv cx env e es /\
  type_widens_to env.type_defs (expr_type e) dty /\
  ~(lowered_value_type cenv e = expr_type e \/
    is_bytestring_type (expr_type e) /\
    is_bytestring_type (lowered_value_type cenv e) /\
    arg_type_fits (lowered_value_type cenv e) (expr_type e)) ==>
  ~is_word_type dty
Proof
  strip_tac >>
  drule expr_body_pre_var_types_well_formed >> strip_tac >>
  `well_typed_expr env e /\
   sfields_tenv_consistent cenv.ce_struct_fields env.type_defs /\
   (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
      cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty)` by
    (qpat_assum `expr_body_pre _ _ env _ _` (strip_assume_tac o
       SIMP_RULE std_ss [expr_body_pre_def, expr_sim_inv_def,
         env_consistent_def, env_context_consistent_def]) >>
     asm_simp_tac std_ss []) >>
  drule ifexp_lowered_type_classify >>
  disch_then (qspec_then `cenv` mp_tac) >>
  (impl_tac >- metis_tac[]) >> strip_tac >> gvs[] >>
  rename1 `expr_body_pre cenv cx env (Call ty (IntCall abstract fid) args drv) es` >>
  drule ifexp_body_pre_intcall_physical >> strip_tac >>
  strip_tac >>
  `expr_type (Call ty (IntCall abstract fid) args drv) = dty` by
    metis_tac[compileEnvTheory.type_widens_to_word] >>
  `well_formed_type env.type_defs
     (expr_type (Call ty (IntCall abstract fid) args drv))` by
    metis_tac[exprSafeOperandTheory.well_typed_expr_type_well_formed] >>
  `env.type_defs = get_tenv cx` by
    (qpat_assum `expr_body_pre _ _ env _ _` (strip_assume_tac o
       SIMP_RULE std_ss [expr_body_pre_def, expr_sim_inv_def,
         env_consistent_def, env_context_consistent_def]) >>
     asm_simp_tac std_ss []) >>
  `type_widens_to (get_tenv cx)
    (lowered_value_type cenv (Call ty (IntCall abstract fid) args drv)) ty` by
    fs[type_widens_to_def, expr_type_def] >>
  metis_tac[compileEnvTheory.type_widens_to_word, expr_type_def]
QED

Theorem widened_place_semantic_endpoint:
  expr_body_pre cenv cx env e es /\
  supported_expr tops e /\ supported_program tops /\
  cenv.ce_func_return_type = build_func_return_type tops /\
  get_module_code cx NONE = SOME tops /\
  type_widens_to env.type_defs (expr_type e) dty /\
  assignable_type env.type_defs (expr_type e) /\
  target_indices_pre cenv cx env bt /\
  ~(lowered_value_type cenv e = expr_type e \/
    is_bytestring_type (expr_type e) /\
    is_bytestring_type (lowered_value_type cenv e) /\
    arg_type_fits (lowered_value_type cenv e) (expr_type e)) /\
  eval_expr cx e (es with gas_obs := gs) = (INL (Value v),mid) /\
  eval_target_place cx bt mid = (INL p,ee) ==>
  expr_sim_inv cenv cx env ee /\ storage_place_region cx p /\
  ~is_word_type dty /\ ~is_bytestring_type dty /\
  ~is_word_type (lowered_value_type cenv e) /\
  ~is_bytestring_type (lowered_value_type cenv e) /\
  post_value_type cenv e = lowered_value_type cenv e /\
  lowered_value_type cenv e <> expr_type e /\
  lowered_value_type cenv e <> dty /\
  type_widens_to (get_tenv cx) (lowered_value_type cenv e) dty /\
  assignable_type (get_tenv cx) (lowered_value_type cenv e) /\
  ?stv dtv.
    evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME stv /\
    evaluate_type (get_tenv cx) dty = SOME dtv /\
    value_has_type stv v /\ value_has_type dtv v /\
    val_wf stv v /\ val_wf dtv v /\
    type_memory_bytes cenv (lowered_value_type cenv e) = type_memory_size stv /\
    type_memory_bytes cenv (lowered_value_type cenv e) < dimword (:256)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~is_word_type dty` by metis_tac[strict_widened_assignment_nonword] >>
  drule_all assign_relayout_source_classify >> strip_tac >>
  `expr_body_pre cenv cx env e (es with gas_obs := gs)` by simp[] >>
  `expr_sim_inv cenv cx env mid` by
    metis_tac[exprSimSourceTheory.expr_body_pre_eval_result] >>
  `expr_sim_inv cenv cx env ee` by metis_tac[aug_place_target_inv] >>
  `storage_place_region cx p` by metis_tac[eval_target_place_region] >>
  `(do r <- eval_expr cx e; read_result cx r od)
    (es with gas_obs := gs) = (INL v,mid)` by
    simp[vyperStateTheory.bind_def, vyperStateTheory.read_result_def,
         vyperStateTheory.return_def] >>
  `value_runtime_typed env dty v` by
    metis_tac[memoryLocalRhsPropsTheory.memory_rhs_read_destination_typed] >>
  `env.type_defs = get_tenv cx` by
    (qpat_assum `expr_body_pre _ _ env _ _` (strip_assume_tac o
       SIMP_RULE std_ss [expr_body_pre_def, expr_sim_inv_def,
         env_consistent_def, env_context_consistent_def]) >>
     asm_simp_tac std_ss []) >>
  fs[vyperTypeExprSoundnessTheory.value_runtime_typed_def] >>
  `type_widens_to env.type_defs (expr_type e) dty` by metis_tac[] >>
  drule_all annassign_relayout_read_layout >> strip_tac >>
  `~is_word_type (expr_type e)` by metis_tac[return_source_word_widens_eq] >>
  drule_all expr_body_pre_relayout_source_bound >> strip_tac >>
  `assignable_type (get_tenv cx) (lowered_value_type cenv e)` by
    (irule (cj 1 arg_type_fits_source_assignable) >>
     reverse conj_tac
     >- simp[well_formed_type_def, optionTheory.IS_SOME_EXISTS] >>
     qexists_tac `expr_type e` >> simp[] >>
     fs[type_widens_to_def] >> gvs[]) >>
  simp[] >> metis_tac[]
QED
