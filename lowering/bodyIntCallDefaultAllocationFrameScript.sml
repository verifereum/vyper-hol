(* Allocation limits of typed defaults are independent of caller locals. *)
Theory bodyIntCallDefaultAllocationFrame
Ancestors allocLimits allocLimitsProps compileEnv exprLowering loweringShapeProps
  constSubstCorrect supportedExprTraverse vyperTypeSystem vyperAST finite_map list

val local_default_pop =
  ``\e. ?ty bt id. e = Pop ty bt /\ base_target_root bt = NameTarget id``;

Theorem intcall_args_typed_no_local_pop[local]:
  (!env e. well_typed_expr env e ==> env.var_types = FEMPTY ==>
     ~supported_expr_exists ^local_default_pop e) /\
  (!env e vt. type_place_expr env e = SOME vt ==> env.var_types = FEMPTY ==>
     ~supported_expr_exists ^local_default_pop e) /\
  (!env bt vt. type_place_target env bt = SOME vt ==> env.var_types = FEMPTY ==>
     ~supported_target_exists ^local_default_pop bt) /\
  (!env es. well_typed_exprs env es ==> env.var_types = FEMPTY ==>
     ~supported_exprs_exists ^local_default_pop es) /\
  (!env opt. well_typed_opt env opt ==> env.var_types = FEMPTY ==>
     ~supported_opt_exists ^local_default_pop opt) /\
  (!env kes. well_typed_named_exprs env kes ==> env.var_types = FEMPTY ==>
     ~supported_fields_exists ^local_default_pop kes)
Proof
  ho_match_mp_tac well_typed_expr_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt strip_tac >>
  gvs[well_typed_expr_def, supportedExprTraverseTheory.supported_expr_exists_def, AllCaseEqs()] >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >>
  res_tac >> gvs[] >>
  `IS_SOME (type_place_target env bt)` by simp[] >>
  drule constSubstCorrectTheory.type_place_target_root >>
  gvs[optionTheory.IS_SOME_EXISTS, Once well_typed_expr_def]
QED

Theorem intcall_args_target_overlap_frame[local]:
  c'.ce_struct_fields = c.ce_struct_fields /\
  c'.ce_modules = c.ce_modules /\
  c'.ce_hashmap_info = c.ce_hashmap_info /\
  c'.ce_module_var_type = c.ce_module_var_type ==>
  !bt idx. (!id. base_target_root bt <> NameTarget id) ==>
      target_subscript_overlap c' bt idx = target_subscript_overlap c bt idx
Proof
  strip_tac >>
  `!bt. (!id. base_target_root bt <> NameTarget id) ==>
      target_place_type c' bt = target_place_type c bt` by
    (recInduct constSubstCorrectTheory.base_target_root_ind >>
     simp[constSubstCorrectTheory.base_target_root_def,
                    allocLimitsTheory.target_place_type_def]) >>
  `!bt. (!id. base_target_root bt <> NameTarget id) ==>
      target_through_dynarray c' bt = target_through_dynarray c bt` by
    (recInduct constSubstCorrectTheory.base_target_root_ind >>
     simp[constSubstCorrectTheory.base_target_root_def,
                    allocLimitsTheory.target_through_dynarray_def]) >>
  simp[allocLimitsTheory.target_subscript_overlap_def]
QED

Theorem intcall_args_extcode_no_local_pop[local]:
  !es. es <> [] /\ is_extcode (HD es) /\
       ~supported_exprs_exists ^local_default_pop es ==>
       ~supported_exprs_exists ^local_default_pop (extcode_addr_expr (HD es) :: TL es)
Proof
  Cases >> simp[] >> rename1 `is_extcode h` >>
  Cases_on `h` >> simp[exprLoweringTheory.is_extcode_def] >>
  rename1 `Builtin _ b l` >> Cases_on `b` >>
  simp[exprLoweringTheory.is_extcode_def] >>
  rename1 `Acc a` >> Cases_on `a` >>
  simp[exprLoweringTheory.is_extcode_def] >>
  Cases_on `l` >> simp[exprLoweringTheory.is_extcode_def] >>
  rename1 `_ :: tl` >> Cases_on `tl` >>
  simp[exprLoweringTheory.is_extcode_def, exprLoweringTheory.extcode_addr_expr_def,
       supportedExprTraverseTheory.supported_expr_exists_def]
QED

val default_alloc_fields =
  ``c'.ce_struct_fields = c.ce_struct_fields /\
    c'.ce_func_return_type = c.ce_func_return_type /\
    c'.ce_modules = c.ce_modules /\
    c'.ce_hashmap_info = c.ce_hashmap_info /\
    c'.ce_module_var_type = c.ce_module_var_type /\
    c'.ce_module_vars = c.ce_module_vars``;

Theorem intcall_args_pure_alloc_mutual[local]:
  (!c e c'. ^default_alloc_fields ==>
         ~supported_expr_exists ^local_default_pop e ==>
         alloc_limits_expr c' e = alloc_limits_expr c e) /\
  (!c bt c'. ^default_alloc_fields ==>
         (!id. base_target_root bt <> NameTarget id) /\
         ~supported_target_exists ^local_default_pop bt ==>
         alloc_limits_target c' bt = alloc_limits_target c bt) /\
  (!c es c'. ^default_alloc_fields ==>
         ~supported_exprs_exists ^local_default_pop es ==>
         alloc_limits_exprs c' es = alloc_limits_exprs c es) /\
  (!c de c'. ^default_alloc_fields ==>
         ~supported_opt_exists ^local_default_pop de ==>
         alloc_limits_opt c' de = alloc_limits_opt c de) /\
  (!c kes c'. ^default_alloc_fields ==>
         ~supported_fields_exists ^local_default_pop kes ==>
         alloc_limits_named_exprs c' kes = alloc_limits_named_exprs c kes)
Proof
  ho_match_mp_tac allocLimitsTheory.alloc_limits_expr_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
  drule compileEnvTheory.type_memory_bytes_frame >> strip_tac >>
  drule allocLimitsPropsTheory.same_memory_layout_frame >> strip_tac >>
  drule allocLimitsPropsTheory.ext_call_alloc_ok_struct_fields >> strip_tac >>
  qmatch_asmsub_rename_tac `updated.ce_struct_fields = original.ce_struct_fields` >>
  mp_tac (Q.INST [`c'` |-> `updated`, `c` |-> `original`]
             intcall_args_target_overlap_frame) >>
  simp[] >> strip_tac >>
  `lowered_value_type updated = lowered_value_type original` by
    (simp[FUN_EQ_THM] >> metis_tac[allocLimitsPropsTheory.lowered_value_type_struct_fields]) >>
  `type_alloc_ok updated = type_alloc_ok original` by
    simp[FUN_EQ_THM, allocLimitsTheory.type_alloc_ok_def] >>
  `array_slot_base updated = array_slot_base original` by
    metis_tac[allocLimitsPropsTheory.array_slot_base_frame] >>
  drule_all_then assume_tac allocLimitsPropsTheory.base_from_widened_ifexp_frame >>
  gvs[allocLimitsTheory.alloc_limits_expr_def, allocLimitsTheory.type_alloc_ok_def,
       allocLimitsTheory.widened_ifexp_subscript_overlap_def,
       exprLoweringTheory.copies_subscript_base_def,
       supportedExprTraverseTheory.supported_expr_exists_def, constSubstCorrectTheory.base_target_root_def] >>
  TRY COND_CASES_TAC >> gvs[] >>
  metis_tac[intcall_args_extcode_no_local_pop]
QED

Theorem intcall_args_pure_allocs_frame:
  ^default_alloc_fields /\ well_typed_exprs (defaults_env env) ds ==>
  alloc_limits_exprs c' ds = alloc_limits_exprs c ds
Proof
  strip_tac >>
  drule (cj 4 intcall_args_typed_no_local_pop) >>
  simp[defaults_env_def] >> strip_tac >>
  irule (cj 3 intcall_args_pure_alloc_mutual) >> simp[]
QED
