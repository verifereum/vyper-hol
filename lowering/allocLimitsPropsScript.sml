(*
 * What the lowering's allocation-limit check (allocLimits, compileVyper's
 * fn_allocs_ok) gives the proofs.
 *
 * TOP-LEVEL:
 *   alloc_limits_struct_fields  -- the check reads only the struct sizes
 *   alloc_limits_stmt_exists    -- alloc_limits_expr of every expression of
 *                                  a statement that holds no block,
 *                                  but a slice's .code
 *                                  source (is_extcode), which the check skips,
 *                                  and an array subscript's storage base
 *                                  (array_slot_base), which it exempts
 *   fn_allocs_ok_body           -- alloc_limits_stmts of a function body the
 *                                  runtime unit lowers, and the parameters'
 *                                  sizes, in any compile env that agrees
 *                                  with its own (alloc_env_agree)
 *)
Theory allocLimitsProps
Ancestors
  allocLimits compileVyper compileEnv supportedExprTraverse
  supportedStmtTraverse vyperAST list vyperTypeSystem[qualified]
  vyperSubscriptOverlap[qualified]

Theorem widened_ifexp_base_accesses_mem:
  MEM a (widened_ifexp_base_accesses vyperSubscriptOverlap$accesses_expr e) ==>
  MEM a (vyperSubscriptOverlap$accesses_expr e)
Proof
  Cases_on `e` >>
  simp[widened_ifexp_base_accesses_def, vyperSubscriptOverlapTheory.accesses_expr_def] >>
  strip_tac >> simp[]
QED

Theorem alloc_limits_expr_not_extcode:
  alloc_limits_expr cenv e ==> ~is_extcode e
Proof
  Cases_on `e` >> simp[exprLoweringTheory.is_extcode_def] >>
  rename1 `Builtin ty bi es` >> Cases_on `bi` >>
  simp[exprLoweringTheory.is_extcode_def, Once alloc_limits_expr_def] >>
  rename1 `Acc item` >> Cases_on `item` >>
  simp[exprLoweringTheory.is_extcode_def, Once alloc_limits_expr_def]
QED

Theorem lowered_value_type_struct_fields:
  !c e c'. c'.ce_struct_fields = c.ce_struct_fields /\
              c'.ce_func_return_type = c.ce_func_return_type ==>
           lowered_value_type c' e = lowered_value_type c e
Proof
  ho_match_mp_tac exprLoweringTheory.lowered_value_type_ind >> rpt strip_tac >>
  gvs[exprLoweringTheory.lowered_value_type_def] >>
  Cases_on `LENGTH args = 1 /\ ~ensure` >> gvs[] >>
  `MAP (lowered_value_type c') args = MAP (lowered_value_type c) args` by
    (irule MAP_CONG >> rw[] >> metis_tac[]) >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> gvs[]
QED

Theorem ext_call_alloc_ok_struct_fields:
  !c ct es c'. c'.ce_struct_fields = c.ce_struct_fields /\
              c'.ce_func_return_type = c.ce_func_return_type ==>
               ext_call_alloc_ok c' ct es = ext_call_alloc_ok c ct es
Proof
  ho_match_mp_tac ext_call_alloc_ok_ind >> rpt strip_tac >>
  drule type_memory_bytes_frame >> strip_tac >>
  `lowered_value_type c' = lowered_value_type c` by
    (simp[FUN_EQ_THM] >> metis_tac[lowered_value_type_struct_fields]) >>
  gvs[ext_call_alloc_ok_def]
QED

Theorem target_subscript_overlap_frame:
  !c c' bt idx.
    c'.ce_struct_fields = c.ce_struct_fields /\ c'.ce_modules = c.ce_modules /\
    c'.ce_var_type = c.ce_var_type /\ c'.ce_hashmap_info = c.ce_hashmap_info /\
    c'.ce_module_var_type = c.ce_module_var_type ==>
    target_subscript_overlap c' bt idx = target_subscript_overlap c bt idx
Proof
  rw[] >>
  `!bt. target_place_type c' bt = target_place_type c bt` by
    (gen_tac >> measureInduct_on `base_assignment_target_size bt` >>
     Cases_on `bt` >> gvs[target_place_type_def]) >>
  `!bt. target_through_dynarray c' bt = target_through_dynarray c bt` by
    (gen_tac >> measureInduct_on `base_assignment_target_size bt` >>
     Cases_on `bt` >> gvs[target_through_dynarray_def]) >>
  simp[target_subscript_overlap_def]
QED

Theorem aug_assign_overlap_frame:
  !c c' tgt e.
    c'.ce_modules = c.ce_modules /\
    (!bt. target_place_type c' bt = target_place_type c bt) ==>
    aug_assign_overlap c' tgt e = aug_assign_overlap c tgt e
Proof
  rw[aug_assign_overlap_def, var_is_prim_word_def]
QED

(* A slot base reads only the module variables. *)
Theorem array_slot_base_frame:
  !c c'. c'.ce_module_vars = c.ce_module_vars ==>
         array_slot_base c' = array_slot_base c
Proof
  rpt strip_tac >> simp[FUN_EQ_THM] >> Cases >> simp[array_slot_base_def]
QED

(* A slot base is an array. *)
Theorem array_slot_base_is_ArrayT:
  !cenv e. array_slot_base cenv e ==> is_ArrayT (expr_type e)
Proof
  gen_tac >> Cases >> simp[array_slot_base_def, expr_type_def]
QED

(* A map is never a slot base: its annotation is NoneT, not an array. *)
Theorem type_place_hashmap_not_array_slot_base:
  type_place_expr env e = SOME (HashMapT kt vt) ==> ~array_slot_base cenv e
Proof
  rpt strip_tac >>
  drule vyperTypeSystemTheory.type_place_expr_vtype_annotation >>
  drule array_slot_base_is_ArrayT >>
  simp[vyperTypeSystemTheory.vtype_annotation_ok_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem punnable_memory_bytes_frame[local]:
  (!c t u c'. type_memory_bytes c' = type_memory_bytes c ==>
     punnable c' t u = punnable c t u) /\
  (!c ts us c'. type_memory_bytes c' = type_memory_bytes c ==>
     punnable_list c' ts us = punnable_list c ts us)
Proof
  ho_match_mp_tac contextTheory.punnable_ind >> rpt strip_tac >>
  once_rewrite_tac[contextTheory.punnable_def] >> fs[]
QED

Theorem same_memory_layout_frame:
  type_memory_bytes c' = type_memory_bytes c ==>
  same_memory_layout c' = same_memory_layout c
Proof
  strip_tac >> simp[FUN_EQ_THM, contextTheory.same_memory_layout_def] >>
  imp_res_tac punnable_memory_bytes_frame >> simp[]
QED

Theorem base_from_widened_ifexp_frame:
  lowered_value_type c' = lowered_value_type c /\
  same_memory_layout c' = same_memory_layout c ==>
  base_from_widened_ifexp c' = base_from_widened_ifexp c
Proof
  `!ce e d. lowered_value_type d = lowered_value_type ce /\
    same_memory_layout d = same_memory_layout ce ==>
    base_from_widened_ifexp d e = base_from_widened_ifexp ce e` by
    (ho_match_mp_tac base_from_widened_ifexp_ind >>
     simp[base_from_widened_ifexp_def]) >>
  strip_tac >> simp[FUN_EQ_THM] >> qx_gen_tac `e` >>
  first_x_assum (qspecl_then [`c`, `e`, `c'`] mp_tac) >> simp[]
QED

Theorem alloc_limits_struct_fields:
  (!c e c'. c'.ce_struct_fields = c.ce_struct_fields /\
              c'.ce_func_return_type = c.ce_func_return_type /\
              c'.ce_modules = c.ce_modules /\ c'.ce_var_type = c.ce_var_type /\
              c'.ce_hashmap_info = c.ce_hashmap_info /\
              c'.ce_module_var_type = c.ce_module_var_type /\
              c'.ce_module_vars = c.ce_module_vars ==>
            alloc_limits_expr c' e = alloc_limits_expr c e) /\
  (!c tgt c'. c'.ce_struct_fields = c.ce_struct_fields /\
              c'.ce_func_return_type = c.ce_func_return_type /\
              c'.ce_modules = c.ce_modules /\ c'.ce_var_type = c.ce_var_type /\
              c'.ce_hashmap_info = c.ce_hashmap_info /\
              c'.ce_module_var_type = c.ce_module_var_type /\
              c'.ce_module_vars = c.ce_module_vars ==>
              alloc_limits_target c' tgt = alloc_limits_target c tgt) /\
  (!c es c'. c'.ce_struct_fields = c.ce_struct_fields /\
              c'.ce_func_return_type = c.ce_func_return_type /\
              c'.ce_modules = c.ce_modules /\ c'.ce_var_type = c.ce_var_type /\
              c'.ce_hashmap_info = c.ce_hashmap_info /\
              c'.ce_module_var_type = c.ce_module_var_type /\
              c'.ce_module_vars = c.ce_module_vars ==>
             alloc_limits_exprs c' es = alloc_limits_exprs c es) /\
  (!c opt c'. c'.ce_struct_fields = c.ce_struct_fields /\
              c'.ce_func_return_type = c.ce_func_return_type /\
              c'.ce_modules = c.ce_modules /\ c'.ce_var_type = c.ce_var_type /\
              c'.ce_hashmap_info = c.ce_hashmap_info /\
              c'.ce_module_var_type = c.ce_module_var_type /\
              c'.ce_module_vars = c.ce_module_vars ==>
              alloc_limits_opt c' opt = alloc_limits_opt c opt) /\
  (!c kes c'. c'.ce_struct_fields = c.ce_struct_fields /\
              c'.ce_func_return_type = c.ce_func_return_type /\
              c'.ce_modules = c.ce_modules /\ c'.ce_var_type = c.ce_var_type /\
              c'.ce_hashmap_info = c.ce_hashmap_info /\
              c'.ce_module_var_type = c.ce_module_var_type /\
              c'.ce_module_vars = c.ce_module_vars ==>
              alloc_limits_named_exprs c' kes = alloc_limits_named_exprs c kes)
Proof
  ho_match_mp_tac alloc_limits_expr_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt strip_tac >> drule type_memory_bytes_frame >> strip_tac >>
  drule ext_call_alloc_ok_struct_fields >> strip_tac >>
  drule_all target_subscript_overlap_frame >> strip_tac >>
  simp[alloc_limits_expr_def, type_alloc_ok_def,
       exprLoweringTheory.copies_subscript_base_def] >>
  `lowered_value_type c' = lowered_value_type c` by
    (simp[FUN_EQ_THM] >> metis_tac[lowered_value_type_struct_fields]) >>
  `type_alloc_ok c' = type_alloc_ok c` by simp[FUN_EQ_THM, type_alloc_ok_def] >>
  drule_then assume_tac array_slot_base_frame >>
  drule_then assume_tac same_memory_layout_frame >>
  drule_all_then assume_tac base_from_widened_ifexp_frame >>
  simp[widened_ifexp_subscript_overlap_def, exprLoweringTheory.copies_subscript_base_def]
QED

(* A slice's .code source, which the check skips for its address, is
   exempt from the per-subexpression fact; its address is not. *)
Theorem supported_exprs_exists_extcode[local]:
  !Q es. es <> [] /\ is_extcode (HD es) ==>
         (supported_exprs_exists (\e. ~is_extcode e /\ ~Q e) es <=>
          supported_exprs_exists (\e. ~is_extcode e /\ ~Q e)
            (extcode_addr_expr (HD es) :: TL es))
Proof
  gen_tac >> Cases >> simp[] >> rename1 `is_extcode h` >>
  Cases_on `h` >> simp[exprLoweringTheory.is_extcode_def] >>
  rename1 `Builtin _ b l` >> Cases_on `b` >>
  simp[exprLoweringTheory.is_extcode_def] >>
  rename1 `Acc a` >> Cases_on `a` >> simp[exprLoweringTheory.is_extcode_def] >>
  Cases_on `l` >> simp[exprLoweringTheory.is_extcode_def] >>
  rename1 `_ :: tl` >> Cases_on `tl` >>
  simp[exprLoweringTheory.is_extcode_def,
       exprLoweringTheory.extcode_addr_expr_def, supported_expr_exists_def]
QED

Theorem alloc_limits_expr_exists:
  (!cenv e. alloc_limits_expr cenv e ==>
            ~supported_expr_exists (\e. ~is_extcode e /\ ~array_slot_base cenv e /\
                 ~alloc_limits_expr cenv e) e) /\
  (!cenv tgt. alloc_limits_target cenv tgt ==>
              ~supported_target_exists (\e. ~is_extcode e /\ ~array_slot_base cenv e /\
                 ~alloc_limits_expr cenv e) tgt) /\
  (!cenv es. alloc_limits_exprs cenv es ==>
             ~supported_exprs_exists (\e. ~is_extcode e /\ ~array_slot_base cenv e /\
                 ~alloc_limits_expr cenv e) es) /\
  (!cenv opt. alloc_limits_opt cenv opt ==>
              ~supported_opt_exists (\e. ~is_extcode e /\ ~array_slot_base cenv e /\
                 ~alloc_limits_expr cenv e) opt) /\
  (!cenv kes. alloc_limits_named_exprs cenv kes ==>
              ~supported_fields_exists (\e. ~is_extcode e /\ ~array_slot_base cenv e /\
                 ~alloc_limits_expr cenv e) kes)
Proof
  ho_match_mp_tac alloc_limits_expr_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt strip_tac >> gvs[alloc_limits_expr_def, supported_expr_exists_def]
  >~ [`alloc_limits_exprs _ (if _ then _ else _)`]
  >- (qpat_x_assum `alloc_limits_exprs _ (if _ then _ else _)` mp_tac >>
      qspecl_then [`\e. array_slot_base cenv e \/ alloc_limits_expr cenv e`, `es`]
        mp_tac supported_exprs_exists_extcode >>
      simp[] >> IF_CASES_TAC >> gvs[]) >>
  (* a slot base, which only its own node exempts *)
  rename1 `array_slot_base cenv x` >> Cases_on `x` >>
  gvs[array_slot_base_def, supported_expr_exists_def]
QED

Theorem alloc_limits_assignment_exists:
  (!cenv g. alloc_limits_assignment cenv g ==>
            ~supported_assignment_exists (\e. ~is_extcode e /\ ~array_slot_base cenv e /\
                 ~alloc_limits_expr cenv e) g) /\
  (!cenv gs. alloc_limits_assignments cenv gs ==>
             ~supported_assignments_exists (\e. ~is_extcode e /\ ~array_slot_base cenv e /\
                 ~alloc_limits_expr cenv e) gs)
Proof
  ho_match_mp_tac alloc_limits_assignment_ind >>
  rw[alloc_limits_assignment_def, supported_assignment_exists_def] >>
  drule (cj 2 alloc_limits_expr_exists) >> simp[]
QED

Theorem alloc_limits_iterator_exists:
  !cenv it. alloc_limits_iterator cenv it ==>
            ~supported_iterator_exists (\e. ~is_extcode e /\ ~array_slot_base cenv e /\
                 ~alloc_limits_expr cenv e) it
Proof
  Cases_on `it` >>
  rw[alloc_limits_iterator_def, supported_iterator_exists_def] >>
  imp_res_tac alloc_limits_expr_exists >> simp[]
QED

Theorem alloc_limits_assert_exists:
  !cenv r. alloc_limits_assert cenv r ==>
           ~supported_assert_exists (\e. ~is_extcode e /\ ~array_slot_base cenv e /\
                 ~alloc_limits_expr cenv e) r
Proof
  Cases_on `r` >>
  rw[alloc_limits_assert_def, supported_assert_exists_def,
     GSYM supported_exprs_exists_every] >>
  imp_res_tac alloc_limits_expr_exists >> simp[]
QED

Theorem alloc_limits_raise_exists:
  !cenv r. alloc_limits_raise cenv r ==>
           ~supported_raise_exists (\e. ~is_extcode e /\ ~array_slot_base cenv e /\
                 ~alloc_limits_expr cenv e) r
Proof
  Cases_on `r` >>
  rw[alloc_limits_raise_def, supported_raise_exists_def,
     GSYM supported_exprs_exists_every] >>
  imp_res_tac alloc_limits_expr_exists >> simp[]
QED

(* A block checks its statements under the local types compile_stmts
   threads to them (decl_var_type), so only a statement that holds no block
   checks every expression under cenv itself. *)
Theorem alloc_limits_stmt_exists:
  !cenv s.
    alloc_limits_stmt cenv s /\ (!c ss1 ss2. s <> If c ss1 ss2) /\
    (!id ty it n body. s <> For id ty it n body) ==>
    ~supported_stmt_expr_exists (\e. ~is_extcode e /\ ~array_slot_base cenv e /\
                 ~alloc_limits_expr cenv e) s
Proof
  gen_tac >> Cases >>
  rw[alloc_limits_stmt_def, supported_stmt_expr_exists_def] >>
  imp_res_tac alloc_limits_expr_exists >>
  imp_res_tac alloc_limits_assignment_exists >>
  imp_res_tac alloc_limits_iterator_exists >>
  imp_res_tac alloc_limits_assert_exists >>
  imp_res_tac alloc_limits_raise_exists >> simp[]
QED

(* The other checks read only the struct sizes and the modules too. *)
Theorem alloc_limits_assignment_struct_fields:
  (!c g c'. c'.ce_struct_fields = c.ce_struct_fields /\
              c'.ce_func_return_type = c.ce_func_return_type /\
              c'.ce_modules = c.ce_modules /\ c'.ce_var_type = c.ce_var_type /\
              c'.ce_hashmap_info = c.ce_hashmap_info /\
              c'.ce_module_var_type = c.ce_module_var_type /\
              c'.ce_module_vars = c.ce_module_vars ==>
            alloc_limits_assignment c' g = alloc_limits_assignment c g) /\
  (!c gs c'. c'.ce_struct_fields = c.ce_struct_fields /\
              c'.ce_func_return_type = c.ce_func_return_type /\
              c'.ce_modules = c.ce_modules /\ c'.ce_var_type = c.ce_var_type /\
              c'.ce_hashmap_info = c.ce_hashmap_info /\
              c'.ce_module_var_type = c.ce_module_var_type /\
              c'.ce_module_vars = c.ce_module_vars ==>
             alloc_limits_assignments c' gs = alloc_limits_assignments c gs)
Proof
  ho_match_mp_tac alloc_limits_assignment_ind >> rpt conj_tac >>
  rpt gen_tac >> rpt strip_tac >> gvs[alloc_limits_assignment_def] >>
  metis_tac[alloc_limits_struct_fields]
QED

Theorem alloc_limits_frame:
  !c c'. c'.ce_struct_fields = c.ce_struct_fields /\
              c'.ce_func_return_type = c.ce_func_return_type /\
              c'.ce_modules = c.ce_modules /\ c'.ce_var_type = c.ce_var_type /\
              c'.ce_hashmap_info = c.ce_hashmap_info /\
              c'.ce_module_var_type = c.ce_module_var_type /\
              c'.ce_module_vars = c.ce_module_vars ==>
    type_memory_bytes c' = type_memory_bytes c /\
    alloc_limits_expr c' = alloc_limits_expr c /\
    alloc_limits_target c' = alloc_limits_target c /\
    alloc_limits_exprs c' = alloc_limits_exprs c /\
    alloc_limits_opt c' = alloc_limits_opt c /\
    alloc_limits_assignment c' = alloc_limits_assignment c /\
    alloc_limits_iterator c' = alloc_limits_iterator c /\
    alloc_limits_assert c' = alloc_limits_assert c /\
    alloc_limits_raise c' = alloc_limits_raise c
Proof
  rpt gen_tac >> strip_tac >>
  `type_memory_bytes c' = type_memory_bytes c` by
    (irule type_memory_bytes_frame >> simp[]) >>
  `alloc_limits_expr c' = alloc_limits_expr c /\
   alloc_limits_target c' = alloc_limits_target c /\
   alloc_limits_exprs c' = alloc_limits_exprs c /\
   alloc_limits_opt c' = alloc_limits_opt c /\
   alloc_limits_assignment c' = alloc_limits_assignment c` by
    (rpt conj_tac >> simp[FUN_EQ_THM] >>
     metis_tac[alloc_limits_struct_fields,
               alloc_limits_assignment_struct_fields]) >>
  asm_rewrite_tac[] >> simp[FUN_EQ_THM] >> rpt conj_tac >> Cases >>
  gvs[alloc_limits_iterator_def, alloc_limits_assert_def,
      alloc_limits_raise_def]
QED

(* The fields of the compile env an assignment's buffer check reads. *)
Definition alloc_env_agree_def:
  alloc_env_agree c c' <=>
    c'.ce_struct_fields = c.ce_struct_fields /\
    c'.ce_event_info = c.ce_event_info /\
    c'.ce_error_info = c.ce_error_info /\
    c'.ce_module_vars = c.ce_module_vars /\
    c'.ce_hashmap_info = c.ce_hashmap_info /\
    c'.ce_module_var_type = c.ce_module_var_type /\
    c'.ce_func_return_type = c.ce_func_return_type /\
    c'.ce_modules = c.ce_modules /\
    c'.ce_var_type = c.ce_var_type /\
    c'.ce_func_mutability = c.ce_func_mutability
End

Theorem alloc_env_agree_var_type:
  !c c' f. alloc_env_agree c c' ==>
    alloc_env_agree (c with ce_var_type updated_by f)
                    (c' with ce_var_type updated_by f)
Proof
  rw[alloc_env_agree_def]
QED

Theorem alloc_env_agree_decl_var_type:
  !c c' s. alloc_env_agree c c' ==>
    alloc_env_agree (decl_var_type c s) (decl_var_type c' s)
Proof
  ntac 2 gen_tac >> Cases >> rpt strip_tac >>
  gvs[decl_var_type_def, alloc_env_agree_var_type]
QED

Theorem call_can_mutate_frame:
  c'.ce_func_mutability = c.ce_func_mutability ==>
  call_can_mutate c' ct = call_can_mutate c ct
Proof
  Cases_on `ct` >> simp[exprLoweringTheory.call_can_mutate_def]
QED

(* Whether an expression can mutate reads only the functions' mutability. *)
Theorem expr_can_mutate_frame:
  (!c e c'. c'.ce_func_mutability = c.ce_func_mutability ==>
            expr_can_mutate c' e = expr_can_mutate c e) /\
  (!c es c'. c'.ce_func_mutability = c.ce_func_mutability ==>
             exprs_can_mutate c' es = exprs_can_mutate c es) /\
  (!c oe c'. c'.ce_func_mutability = c.ce_func_mutability ==>
             opt_expr_can_mutate c' oe = opt_expr_can_mutate c oe) /\
  (!c kes c'. c'.ce_func_mutability = c.ce_func_mutability ==>
              named_exprs_can_mutate c' kes = named_exprs_can_mutate c kes)
Proof
  ho_match_mp_tac exprLoweringTheory.expr_can_mutate_ind >>
  rw[exprLoweringTheory.expr_can_mutate_def] >>
  metis_tac[call_can_mutate_frame]
QED

Theorem target_store_place_frame:
  !c c' bt.
    c'.ce_struct_fields = c.ce_struct_fields /\
    c'.ce_module_vars = c.ce_module_vars /\
    c'.ce_hashmap_info = c.ce_hashmap_info /\
    c'.ce_module_var_type = c.ce_module_var_type ==>
    target_store_place c' bt = target_store_place c bt
Proof
  ntac 2 gen_tac >> strip_tac >>
  measureInduct_on `base_assignment_target_size bt` >>
  Cases_on `bt` >> gvs[target_store_place_def]
QED

Theorem subscript_target_place_type:
  target_place_type cenv bt = SOME (value_type_place bvt) /\
  subscript_vtype bvt key = SOME vt ==>
  target_place_type cenv (SubscriptTarget bt key) = SOME (value_type_place vt)
Proof
  Cases_on `bvt`
  >- (rename1 `Type ty` >> Cases_on `ty` >>
      rw[vyperTypeSystemTheory.subscript_vtype_def, AllCaseEqs(),
         exprLoweringTheory.value_type_place_def, target_place_type_def] >>
      gvs[exprLoweringTheory.value_type_place_def]
      >~ [`0 <= n`]
      >- (`ABS n = n` by simp[] >>
          asm_rewrite_tac[exprLoweringTheory.literal_int_index_def, oEL_THM])) >>
  rw[vyperTypeSystemTheory.subscript_vtype_def, AllCaseEqs(),
     exprLoweringTheory.value_type_place_def, target_place_type_def]
QED

Theorem target_place_type_frame:
  !c c' bt.
    c'.ce_struct_fields = c.ce_struct_fields /\
    c'.ce_var_type = c.ce_var_type /\
    c'.ce_hashmap_info = c.ce_hashmap_info /\
    c'.ce_module_var_type = c.ce_module_var_type ==>
    target_place_type c' bt = target_place_type c bt
Proof
  ntac 2 gen_tac >> strip_tac >>
  measureInduct_on `base_assignment_target_size bt` >>
  Cases_on `bt` >> gvs[target_place_type_def]
QED

Theorem lowered_value_type_frame:
  !c e c'. c'.ce_struct_fields = c.ce_struct_fields /\
           c'.ce_func_return_type = c.ce_func_return_type ==>
           lowered_value_type c' e = lowered_value_type c e
Proof
  metis_tac[lowered_value_type_struct_fields]
QED

Theorem custom_error_alloc_ok_frame:
  !c c' err. alloc_env_agree c c' ==>
    custom_error_alloc_ok c' err = custom_error_alloc_ok c err
Proof
  rw[alloc_env_agree_def] >> drule type_memory_bytes_frame >> strip_tac >>
  `lowered_value_type c' = lowered_value_type c` by
    (simp[FUN_EQ_THM] >> metis_tac[lowered_value_type_frame]) >>
  `type_alloc_ok c' = type_alloc_ok c` by simp[FUN_EQ_THM, type_alloc_ok_def] >>
  Cases_on `err` >> simp[custom_error_alloc_ok_def] >>
  Cases_on `c.ce_error_info (nsid_to_string p)` >> simp[]
QED

Theorem assign_alloc_ok_frame:
  !c c' bt e. alloc_env_agree c c' ==>
    assign_alloc_ok c' bt e = assign_alloc_ok c bt e
Proof
  rw[alloc_env_agree_def, assign_alloc_ok_def] >>
  drule_all target_store_place_frame >> disch_then (qspec_then `bt` SUBST1_TAC) >>
  drule type_memory_bytes_frame >> strip_tac >>
  `lowered_value_type c' e = lowered_value_type c e` by
    (irule lowered_value_type_frame >> simp[]) >>
  `expr_can_mutate c' (target_to_expr bt) = expr_can_mutate c (target_to_expr bt)` by
    (irule (cj 1 expr_can_mutate_frame) >> simp[]) >>
  simp[type_alloc_ok_def]
QED

Theorem tuple_assign_alloc_ok_frame:
  !c tys gs c'. alloc_env_agree c c' ==>
    tuple_assign_alloc_ok c' tys gs = tuple_assign_alloc_ok c tys gs
Proof
  recInduct tuple_assign_alloc_ok_ind >> rpt strip_tac >>
  rename1 `alloc_env_agree c c'` >>
  `!bt. target_store_place c' bt = target_store_place c bt` by
    (gen_tac >> irule target_store_place_frame >> gvs[alloc_env_agree_def]) >>
  `type_memory_bytes c' = type_memory_bytes c` by
    (irule type_memory_bytes_frame >> gvs[alloc_env_agree_def]) >>
  res_tac >> simp[tuple_assign_alloc_ok_def]
QED

(* A statement's check reads the struct sizes, for a log the events, and
   for an assignment's buffer the module's variables and the internal
   functions' return types. *)
Theorem alloc_limits_stmt_struct_fields:
  (!c s c'. alloc_env_agree c c' ==>
            alloc_limits_stmt c' s = alloc_limits_stmt c s) /\
  (!c ss c'. alloc_env_agree c c' ==>
             alloc_limits_stmts c' ss = alloc_limits_stmts c ss)
Proof
  ho_match_mp_tac alloc_limits_stmt_ind >> rpt conj_tac >> rpt gen_tac >>
  rpt strip_tac >> rename1 `alloc_env_agree c0 c1` >>
  drule assign_alloc_ok_frame >> strip_tac >>
  drule custom_error_alloc_ok_frame >> strip_tac >>
  drule tuple_assign_alloc_ok_frame >> strip_tac >>
  `!bt. target_place_type c1 bt = target_place_type c0 bt` by
    (gen_tac >> irule target_place_type_frame >> gvs[alloc_env_agree_def]) >>
  `!e. lowered_value_type c1 e = lowered_value_type c0 e` by
    (gen_tac >> irule lowered_value_type_frame >> gvs[alloc_env_agree_def]) >>
  `!s. alloc_env_agree (decl_var_type c0 s) (decl_var_type c1 s)` by
    metis_tac[alloc_env_agree_decl_var_type] >>
  `!f. alloc_env_agree (c0 with ce_var_type updated_by f)
                       (c1 with ce_var_type updated_by f)` by
    metis_tac[alloc_env_agree_var_type] >>
  `!f. alloc_limits_expr (c1 with ce_var_type updated_by f) =
       alloc_limits_expr (c0 with ce_var_type updated_by f)` by
    (gen_tac >> irule (cj 2 alloc_limits_frame) >> gvs[alloc_env_agree_def]) >>
  `c1.ce_struct_fields = c0.ce_struct_fields /\
   c1.ce_func_return_type = c0.ce_func_return_type /\
   c1.ce_modules = c0.ce_modules /\ c1.ce_var_type = c0.ce_var_type /\
   c1.ce_hashmap_info = c0.ce_hashmap_info /\
   c1.ce_module_var_type = c0.ce_module_var_type /\
   c1.ce_module_vars = c0.ce_module_vars /\
   c1.ce_event_info = c0.ce_event_info` by gvs[alloc_env_agree_def] >>
  drule_all alloc_limits_frame >> strip_tac >>
  `!tgt e. aug_assign_overlap c1 tgt e = aug_assign_overlap c0 tgt e` by
    (rpt gen_tac >> irule aug_assign_overlap_frame >> simp[]) >>
  `type_alloc_ok c1 = type_alloc_ok c0` by
    (drule type_memory_bytes_frame >> simp[FUN_EQ_THM, type_alloc_ok_def]) >>
  `type_memory_bytes c1 = type_memory_bytes c0` by
    (drule type_memory_bytes_frame >> simp[FUN_EQ_THM]) >>
  gvs[alloc_limits_stmt_def, log_alloc_ok_def] >> metis_tac[]
QED

(* A target compile_get_target_ptr places in storage or transient storage
   has the place type target_store_place gives it. *)
Theorem compile_get_target_ptr_store_place:
  !cfn cenv bt sa r sb.
    compile_get_target_ptr cfn cenv bt sa = (r,sb) /\
    (FST (SND r) = SOME LocStorage \/ FST (SND r) = SOME LocTransient) ==>
    target_store_place cenv bt = SOME (SND (SND r))
Proof
  ntac 2 gen_tac >> measureInduct_on `base_assignment_target_size bt` >>
  Cases_on `bt` >> rpt gen_tac >>
  simp_tac bool_ss [exprLoweringTheory.compile_get_target_ptr_def, Once exprLoweringTheory.compile_target_reference_def] >>
  gvs[comp_bind_def, comp_return_def, LET_THM]
  >- (BasicProvers.every_case_tac >> simp[comp_return_def] >> rpt strip_tac >> gvs[])
  >- (BasicProvers.every_case_tac >> simp[comp_return_def] >> rpt strip_tac >>
      gvs[target_store_place_def]) >>
  let
    val finish_tac =
      simp[comp_bind_def, comp_return_def, LET_THM] >>
      rpt (pairarg_tac >> gvs[comp_bind_def, comp_return_def, LET_THM]) >>
      rpt strip_tac >> gvs[target_store_place_def]
  in
    Cases_on `compile_target_reference cfn cenv b sa` >>
    rename1 `compile_target_reference _ _ _ _ = (ref,sm)` >> PairCases_on `ref` >>
    `(ref1 = SOME LocStorage \/ ref1 = SOME LocTransient) ==>
     target_store_place cenv b = SOME ref2` by
      (first_x_assum (qspec_then `b` mp_tac) >>
       simp[exprLoweringTheory.compile_get_target_ptr_def, comp_bind_def, comp_return_def] >>
       disch_then (qspecl_then [`sa`,`(ref0,ref1,ref2)`,`sm`] mp_tac) >> simp[])
    >- (namedCases_on `ref2` ["", "pt"] >> simp[LET_THM] >- finish_tac >>
        namedCases_on `pt` ["kt vt", "ty"] >> simp[LET_THM] >- finish_tac >>
        Cases_on `ty` >> finish_tac) >>
    finish_tac
  end
QED

(* A function the runtime unit lowers (lower_vyper_runtime_unit_allocs_ok)
   has its parameters' sizes, alloc_limits_stmts of its body (its locals'
   sizes and the expressions' buffers) and its return type's size below the
   limit in every compile env
   that agrees with build_compile_env's on the fields the check reads: the
   struct sizes, the events, the module's variables and the internal
   functions' return types. *)
Theorem fn_allocs_ok_body:
  !tops mut nr rr fname fargs dflts ret ss cenv.
    fn_allocs_ok tops (mut, nr, rr, fname, fargs, dflts, ret, ss) /\
    alloc_env_agree
      (build_compile_env tops Internal mut fname fargs ret ss F) cenv ==>
    EVERY (\(_,ty). type_memory_bytes cenv ty < 2 ** 64) fargs /\
    alloc_limits_exprs cenv dflts /\ alloc_limits_stmts cenv ss /\
    type_memory_bytes cenv ret < 2 ** 64
Proof
  rpt gen_tac >> strip_tac >> gvs[fn_allocs_ok_def] >>
  qabbrev_tac `c = build_compile_env tops Internal mut fname fargs ret ss F` >>
  `cenv.ce_struct_fields = c.ce_struct_fields /\
   cenv.ce_func_return_type = c.ce_func_return_type /\
   cenv.ce_modules = c.ce_modules /\ cenv.ce_var_type = c.ce_var_type /\
   cenv.ce_hashmap_info = c.ce_hashmap_info /\
   cenv.ce_module_var_type = c.ce_module_var_type /\
   cenv.ce_module_vars = c.ce_module_vars` by gvs[alloc_env_agree_def] >>
  drule_all alloc_limits_frame >> strip_tac >>
  `alloc_limits_stmts cenv ss` by
    metis_tac[alloc_limits_stmt_struct_fields] >>
  gvs[]
QED
