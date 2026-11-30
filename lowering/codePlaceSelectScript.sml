(* Selecting through a code pointer retains the qualified immutable root. *)
Theory codePlaceSelect
Ancestors loweringPosts exprSimProps vyperTypeInvariants vyperState

Theorem vv_place_code_ptr_select_step:
  env.type_defs = get_tenv cx /\
  eval_result_typed (env,cx,t) r (Type ty) /\
  evaluate_type (get_tenv cx) ty = SOME ptv /\
  mem_step_offset ptv sb = SOME (j,etv) /\
  ee.immutables = t.immutables /\
  select_result cx ty r sb ee = (INL child,ee') /\
  vv_place_ptr cenv cx ee q r (LocatedValue ann p) /\
  p.ptr_location = LocCode /\
  eval_operand p.ptr_operand q = SOME w /\
  eval_operand dst q = SOME (w + n2w j) ==>
  vv_place_ptr cenv cx ee q child (LocatedValue ann' (mk_ptr dst LocCode))
Proof
  strip_tac >> Cases_on `r` >> gvs[eval_result_typed_def]
  >- gvs[select_result_def, bind_def, return_def, lift_option_type_def,
         lift_sum_def, raise_def, AllCaseEqs()] >>
  rename1 `PlaceR pl` >> Cases_on `pl` >>
  gvs[vv_place_ptr_def, slot_loc_def, AllCaseEqs()] >>
  rename1 `ImmutablePlace src id path` >>
  `child = PlaceR (ImmutablePlace src id (path ++ [sb]))` by
    gvs[select_result_def, extend_place_def, bind_def, return_def,
        lift_sum_def, raise_def, ignore_bind_def, AllCaseEqs(),
        extend_memory_place_def] >>
  qpat_x_assum `runtime_place_typed _ _ _ _` mp_tac >>
  simp[runtime_place_typed_def, place_type_value_def,
       get_immutables_def, get_address_immutables_def, bind_def,
       lift_option_type_def, return_def, raise_def, AllCaseEqs()] >> strip_tac >>
  rpt (BasicProvers.FULL_CASE_TAC >> gvs[return_def, raise_def]) >>
  drule mem_path_offset_sound >> strip_tac >> gvs[] >>
  drule_all mem_path_offset_snoc >> strip_tac >>
  simp[contextTheory.mk_ptr_def, wordsTheory.word_add_n2w,
       GSYM arithmeticTheory.ADD_ASSOC] >> metis_tac[]
QED
