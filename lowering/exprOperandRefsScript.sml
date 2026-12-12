(* Reference operands handed out by the expression compiler.  This is a
   variable-age property; a reference operand need not be a variable. *)
Theory exprOperandRefs
Ancestors
  list rich_list exprOperandVar exprLoweringProps exprLowering context
  freshWrites loweringStateRelDefs emitHelper emitHelperProps exprCallBounds
  vyperAST compileEnv

Theorem compiler_refs_counter_mono[local]:
  sa.cs_next_var <= sb.cs_next_var /\
  EVERY (\op. !x. op = Var x ==> not_fresh_at sa x) refs ==>
  EVERY (\op. !x. op = Var x ==> not_fresh_at sb x) refs
Proof
  simp[EVERY_MEM] >> metis_tac[not_fresh_at_mono]
QED

Theorem compiler_refs_mono:
  ci_mono sa sb /\ EVERY (\op. !x. op = Var x ==> not_fresh_at sa x) refs ==>
  EVERY (\op. !x. op = Var x ==> not_fresh_at sb x) refs
Proof
  simp[ci_mono_def] >> metis_tac[compiler_refs_counter_mono]
QED

Theorem compiler_step_mono[local]:
  m s = (a,t) ==> ci_mono s (SND (m s)) ==> ci_mono s t
Proof
  simp[]
QED

val pair_mono_tac = fn pat => fn rules =>
  qpat_assum pat (mp_tac o MATCH_MP compiler_step_mono) >>
  (impl_tac >- simp rules) >> disch_tac;

Theorem compiler_plain_result_refs[local,simp]:
  (vv_refs (StackValue ty op) = []) /\
  (vv_refs (LocatedValue ty (mk_ptr op loc)) = []) /\
  (vv_refs (LocatedValue ty (base_ptr buf)) = []) /\
  (vv_refs (FST (as_stack_val ty r)) = []) /\
  (vv_refs (FST (as_ptr_val ty loc r)) = []) /\
  (vv_refs (LocatedValue ty ((mk_ptr op loc) with ptr_refs := refs)) = refs)
Proof
  Cases_on `r` >> simp[vv_refs_def, mk_ptr_def, base_ptr_def,
                       as_stack_val_def, as_ptr_val_def]
QED

Theorem compiler_memory_refs[local]:
  EVERY (\op. !x. op = Var x ==> not_fresh_at s x) (vv_refs vv) ==>
  EVERY (\op. !x. op = Var x ==> not_fresh_at s x) (memory_refs vv)
Proof
  simp[memory_refs_def] >> IF_CASES_TAC >> simp[]
QED

Theorem compiler_pad_refs[local]:
  EVERY (\op. !x. op = Var x ==> not_fresh_at s x) refs ==>
  EVERY (\op. !x. op = Var x ==> not_fresh_at s x) (pad_refs (Lit z) n refs)
Proof
  simp[pad_refs_def, EVERY_APPEND, EVERY_REPLICATE]
QED

(* Even a repeated operand (NONE) is still bounded: the chosen operand
   was already live before the merge. *)
Theorem compiler_merge_else_refs[local]:
  !xs ys sa vs sb.
    merge_else_edge xs ys sa = (vs,sb) /\
    EVERY (\op. !x. op = Var x ==> not_fresh_at sa x) xs ==>
    EVERY (\op. !x. op = Var x ==> not_fresh_at sb x) (merged_refs xs vs)
Proof
  Induct >- simp[merge_else_edge_def, comp_return_def, merged_refs_def] >>
  Cases_on `ys` >- simp[merge_else_edge_def, comp_return_def, merged_refs_def] >>
  rpt gen_tac >> rename1 `merge_else_edge (a::xs) (b::ys) sa = _` >>
  Cases_on `a = b` >>
  simp[merge_else_edge_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> rpt strip_tac >> gvs[merged_refs_def] >>
  TRY (rename1 `fresh_var sa = (v,sv)` >>
       rename1 `emit_inst _ _ _ sv = ((),sm)` >>
       rename1 `merge_else_edge xs ys sm = (vs,sb)` >>
       pair_mono_tac `fresh_var sa = _` [ci_mono_fresh_var] >>
       pair_mono_tac `emit_inst _ _ _ sv = _` [ci_mono_emit_inst] >>
       pair_mono_tac `merge_else_edge xs ys sm = _` [ci_mono_merge_else_edge] >>
       `ci_mono sa sm` by metis_tac[ci_mono_trans] >>
       `not_fresh_at sv v` by
         (drule exprSafeOperandTheory.fresh_var_safe_operand >>
          simp[exprSafeOperandTheory.safe_operand_def]) >>
       `EVERY (\op. !x. op = Var x ==> not_fresh_at sm x) xs` by
         metis_tac[compiler_refs_mono] >>
       conj_tac >- metis_tac[compiler_ci_mono_not_fresh] >>
       metis_tac[] >> NO_TAC) >>
  pair_mono_tac `merge_else_edge xs ys sa = _` [ci_mono_merge_else_edge] >>
  conj_tac >- metis_tac[compiler_ci_mono_not_fresh] >> metis_tac[]
QED

Theorem compiler_attribute_refs[local]:
  (!vv sm. f ce ty e sa = (vv,sm) ==>
    EVERY (\op. !x. op = Var x ==> not_fresh_at sm x) (vv_refs vv)) /\
  compile_attribute f ce rt ty e fld sa = (vv,sb) ==>
  EVERY (\op. !x. op = Var x ==> not_fresh_at sb x) (vv_refs vv)
Proof
  simp[compile_attribute_def, LET_THM, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> rpt strip_tac >> gvs[] >>
  irule compiler_refs_mono >> goal_assum (drule_at Any) >>
  metis_tac[compiler_step_mono, ci_mono_emit_op]
QED

Theorem compiler_snapshot_refs[local]:
  compile_snapshot_vv ce T vv sa = (v,sb) ==> vv_refs v = []
Proof
  rw[compile_snapshot_vv_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> simp[]
QED

Theorem compiler_snapshot_operand[local]:
  compile_snapshot_vv ce T vv sa = (v,sb) /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sa x) ==>
  !x. vv_operand v = Var x ==> not_fresh_at sb x
Proof
  Cases_on `is_word_type (vv_type vv)` >>
  simp[compile_snapshot_vv_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> rpt strip_tac >>
  gvs[vv_operand_def, mk_ptr_def]
  >- (drule compiler_unwrap_value_var >> Cases_on `vv` >> gvs[vv_operand_def]) >>
  metis_tac[compiler_materialize_vv_var]
QED

Theorem compiler_index_refs[local]:
  !sa. ci_mono sa si /\
  EVERY (\op. !x. op = Var x ==> not_fresh_at sa x) (vv_refs vv) /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sa x) /\
  (!x. io = Var x ==> not_fresh_at si x) /\
  compile_array_subscript (vv_operand vv) io dyn cnt ws bytes signed
      (compile_ptr_load ctor imm loc) si = (sel,sb) ==>
  EVERY (\op. !x. op = Var x ==> not_fresh_at sb x)
    (vv_refs vv ++ if dyn then [vv_operand vv; io; Lit 1w] else [])
Proof
  gen_tac >> strip_tac >>
  pair_mono_tac `compile_array_subscript _ _ _ _ _ _ _ _ si = _`
    [ci_mono_compile_array_subscript, ci_mono_compile_ptr_load] >>
  `ci_mono sa sb` by metis_tac[ci_mono_trans] >>
  simp[EVERY_APPEND] >> conj_tac >- metis_tac[compiler_refs_mono] >>
  Cases_on `dyn` >> simp[] >>
  metis_tac[compiler_ci_mono_not_fresh]
QED

Theorem compiler_subscript_refs[local]:
  (!ce ty e s vv t. f ce ty e s = (vv,t) /\ local_ptrs_reserved ce s ==>
    EVERY (\op. !x. op = Var x ==> not_fresh_at t x) (vv_refs vv)) /\
  (!ce ty e s vv t. f ce ty e s = (vv,t) /\ local_ptrs_reserved ce s ==>
    !x. vv_operand vv = Var x ==> not_fresh_at t x) /\
  (!ce ty e s. ci_mono s (SND (f ce ty e s))) /\
  local_ptrs_reserved ce sa /\
  compile_subscript f ce rt ty e idx sa = (vv,sb) ==>
  EVERY (\op. !x. op = Var x ==> not_fresh_at sb x) (vv_refs vv)
Proof
  strip_tac >>
  qpat_x_assum `compile_subscript _ _ _ _ _ _ _ = _` mp_tac >>
  simp[compile_subscript_def, LET_THM, comp_bind_def, comp_return_def] >>
  pairarg_tac >> gvs[] >> rename1 `f ce ty e sa = (v0,s0)` >>
  `EVERY (\op. !x. op = Var x ==> not_fresh_at s0 x) (vv_refs v0)` by metis_tac[] >>
  `!x. vv_operand v0 = Var x ==> not_fresh_at s0 x` by metis_tac[] >>
  pair_mono_tac `f ce ty e sa = _` [] >>
  pairarg_tac >> gvs[] >> rename1 `_ s0 = (b,sm)` >>
  `local_ptrs_reserved ce sm /\
   EVERY (\op. !x. op = Var x ==> not_fresh_at sm x) (vv_refs b) /\
   (!x. vv_operand b = Var x ==> not_fresh_at sm x)` by
    (qpat_assum `(if _ then _ else _) s0 = _` mp_tac >>
     IF_CASES_TAC >> simp[comp_return_def] >> strip_tac >> gvs[] >>
     metis_tac[compiler_ci_mono_reserved, compiler_step_mono,
               compiler_snapshot_refs, compiler_snapshot_operand,
               ci_mono_compile_snapshot_vv, EVERY_DEF]) >>
  `!s op t. lower_value f ce ty idx s = (op,t) /\ local_ptrs_reserved ce s ==>
    !x. op = Var x ==> not_fresh_at t x` by
    (rpt strip_tac >> drule_then irule compiler_lower_value_var >> metis_tac[]) >>
  `!s. ci_mono s (SND (lower_value f ce ty idx s))` by
    simp[ci_mono_lower_value_cfn] >>
  Cases_on `place_type ce e`
  >- (simp[comp_bind_def, comp_return_def] >> rpt (pairarg_tac >> gvs[]) >>
      strip_tac >> gvs[]) >>
  rename1 `place_type ce e = ValPT bt` >> Cases_on `bt` >>
  simp[LET_THM, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[]
  >~ [`compile_tuple_subscript _ _ sm = _`] >-
    (irule compiler_refs_mono >> goal_assum (drule_at Any) >>
     metis_tac[compiler_step_mono, ci_mono_emit_op, compile_tuple_subscript_def])
  >~ [`compile_tuple_subscript _ _ sm = _`] >-
    (irule compiler_refs_mono >> goal_assum (drule_at Any) >>
     metis_tac[compiler_step_mono, ci_mono_emit_op, compile_tuple_subscript_def]) >>
  rename1 `lower_value _ _ _ _ sm = (io,si)` >>
  pair_mono_tac `lower_value _ _ _ _ sm = _` [] >>
  `!x. io = Var x ==> not_fresh_at si x` by metis_tac[] >>
  drule_at (Pos last) compiler_index_refs >>
  disch_then (qspec_then `sm` mp_tac) >> simp[EVERY_APPEND]
QED

Theorem compiler_ifexp_arm_refs[local]:
  EVERY (\op. !x. op = Var x ==> not_fresh_at s x) (vv_refs vv) ==>
  EVERY (\op. !x. op = Var x ==> not_fresh_at s x)
    (ifexp_arm_refs ce rt ty vv)
Proof
  simp[ifexp_arm_refs_def] >> IF_CASES_TAC >> simp[compiler_memory_refs]
QED

Theorem compiler_ifexp_refs[local]:
  (!ce ty e s vv t. f ce ty e s = (vv,t) /\ local_ptrs_reserved ce s ==>
    EVERY (\op. !x. op = Var x ==> not_fresh_at t x) (vv_refs vv)) /\
  (!ce ty e s. ci_mono s (SND (f ce ty e s))) /\
  local_ptrs_reserved ce sa /\
  compile_expr_body f g h ce ty (IfExp ann cond te ee) sa = (vv,sb) ==>
  EVERY (\op. !x. op = Var x ==> not_fresh_at sb x) (vv_refs vv)
Proof
  strip_tac >>
  qpat_x_assum `compile_expr_body _ _ _ _ _ _ _ = _` mp_tac >>
  simp[Once compile_expr_body_def, LET_THM, expr_type_def] >>
  rpt (pairarg_tac >> gvs[]) >> Cases_on `is_word_type ann` >>
  simp[comp_return_def] >> strip_tac >> gvs[] >>
  pair_mono_tac `lower_value _ _ _ _ sa = _` [ci_mono_lower_value_cfn] >>
  pair_mono_tac `fresh_var st1 = _` [ci_mono_fresh_var] >>
  map_every (C pair_mono_tac [ci_mono_fresh_label])
    [`fresh_label _ st2 = _`, `fresh_label _ st3 = _`, `fresh_label _ st4 = _`,
     `fresh_label _ st9 = _`] >>
  map_every (C pair_mono_tac [ci_mono_emit_inst])
    [`emit_inst _ _ _ st5 = _`, `emit_inst _ _ _ st8 = _`, `emit_inst _ _ _ st9a = _`,
     `emit_inst _ _ _ st12 = _`, `emit_inst _ _ _ st13a = _`] >>
  map_every (C pair_mono_tac [ci_mono_new_block])
    [`new_block _ st6 = _`, `new_block _ st10 = _`, `new_block _ st14a = _`] >>
  pair_mono_tac `f _ _ _ st11 = _` [] >>
  map_every (C pair_mono_tac [ci_mono_compile_ifexp_arm])
    [`compile_ifexp_arm _ _ _ _ st7a = _`, `compile_ifexp_arm _ _ _ _ st11a = _`] >>
  pair_mono_tac `_ st14 = ((),st14a)`
    [ci_mono_ignore_bind, ci_mono_new_block, ci_mono_merge_then_edge, ci_mono_emit_void] >>
  fs[ci_mono_def] >>
  `sa.cs_next_var <= st7.cs_next_var` by decide_tac >>
  `local_ptrs_reserved ce st7` by metis_tac[local_ptrs_reserved_next_var] >>
  `EVERY (\op. !x. op = Var x ==> not_fresh_at st7a x) (vv_refs then_vv)` by
    metis_tac[] >>
  `st7a.cs_next_var <= st13.cs_next_var` by decide_tac >>
  `st13a.cs_next_var <= sb.cs_next_var` by decide_tac >>
  irule compiler_refs_counter_mono >> qexists `st13a` >> simp[] >>
  drule_then irule compiler_merge_else_refs >>
  irule compiler_pad_refs >> irule compiler_ifexp_arm_refs >>
  irule compiler_refs_counter_mono >> qexists `st7a` >> simp[]
QED

Theorem compiler_bytestring_cast_mono[local]:
  is_bytestring_type dst ==>
  ci_mono sa (SND (compile_type_convert v (mk_convert_op src dst) sa))
Proof
  Cases_on `dst` >> simp[is_bytestring_type_def] >>
  rename1 `is_bytestring_type (BaseT b)` >> Cases_on `b` >>
  simp[is_bytestring_type_def, mk_convert_op_def] >>
  TRY (rename1 `is_bytestring_type (BaseT (BytesT bnd))` >>
       Cases_on `bnd` >> simp[is_bytestring_type_def, mk_convert_op_def]) >>
  simp[compile_type_convert_def, ci_mono_comp_return] >> IF_CASES_TAC >>
  simp[ci_mono_bind, ci_mono_ignore_bind, ci_mono_emit_op,
       ci_mono_emit_void, ci_mono_comp_return]
QED

Theorem compiler_type_builtin_refs[local]:
  (!vv t. f ce (expr_type (HD args)) (HD args) sa = (vv,t) ==>
    EVERY (\op. !x. op = Var x ==> not_fresh_at t x) (vv_refs vv)) ==>
  EVERY (\op. !x. op = Var x ==> not_fresh_at
    (SND (compile_type_builtin_dispatch_body f ce vt ty tb rt args sa)) x)
    (vv_refs (FST (compile_type_builtin_dispatch_body f ce vt ty tb rt args sa)))
Proof
  Cases_on `tb` >>
  simp[compile_type_builtin_dispatch_body_def, LET_THM] >>
  rpt (pairarg_tac >> gvs[]) >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt (pairarg_tac >> gvs[])
  >~ [`memory_refs _`] >-
    (strip_tac >> rename1 `unwrap_value _ _ st0 = (_,st1)` >>
     pair_mono_tac `unwrap_value _ _ st0 = _` [ci_mono_unwrap_value] >>
     pair_mono_tac `compile_type_convert _ _ st1 = _` [compiler_bytestring_cast_mono] >>
     irule compiler_refs_mono >> qexists `st0` >>
     simp[compiler_memory_refs] >> metis_tac[ci_mono_trans]) >>
  Cases_on `rt` >> simp[]
QED

Theorem compiler_name_refs[local]:
  vv_refs (FST (compile_name_vv ce ty id s)) = []
Proof
  Cases_on `FLOOKUP ce.ce_vars id` >> simp[compile_name_vv_def] >>
  TRY (rename1 `SOME l` >> Cases_on `l` >> simp[]) >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[])
QED

Theorem compiler_literal_refs[local]:
  vv_refs (FST (compile_literal_vv ty lit s)) = []
Proof
  Cases_on `lit` >> simp[compile_literal_vv_def, comp_bind_def, comp_return_def]
  >~ [`BoolL b`] >- (Cases_on `b` >> simp[compile_literal_vv_def, comp_return_def])
  >~ [`BytesV _`] >-
    (Cases_on `ty` >> simp[comp_bind_def, comp_return_def] >>
     TRY (rename1 `BaseT b` >> Cases_on `b` >> simp[]) >>
     TRY (rename1 `BytesT bd` >> Cases_on `bd` >> simp[]) >>
     simp[comp_bind_def, comp_return_def] >> rpt (pairarg_tac >> gvs[])) >>
  rpt (pairarg_tac >> gvs[])
QED

Theorem compiler_builtin_empty_refs[local]:
  vv_refs (FST (compile_builtin_dispatch_body f ce rt ty bi args sa)) = []
Proof
  Cases_on `bi` >> simp[compile_builtin_dispatch_body_def, LET_THM, compiler_literal_refs] >>
  rpt (pairarg_tac >> gvs[]) >> rpt (IF_CASES_TAC >> simp[compiler_literal_refs]) >>
  rpt (pairarg_tac >> gvs[]) >>
  TRY (Cases_on `expr_type (HD args)` >> simp[] >>
       TRY (rename1 `BaseT b` >> Cases_on `b` >> simp[]) >>
       TRY (rename1 `BytesT bd` >> Cases_on `bd` >> simp[]) >> NO_TAC)
  >~ [`compile_make_tuple _ _ _ _ _ _ _`] >- (Cases_on `o'` >> simp[]) >>
  TRY (Cases_on `HD (TL args)` >> simp[] >> BasicProvers.TOP_CASE_TAC >> simp[] >>
       rpt (pairarg_tac >> gvs[]) >> rpt (IF_CASES_TAC >> simp[]) >> NO_TAC) >>
  Cases_on `method_id_literal (HD args)` >> simp[compiler_literal_refs]
QED

Theorem compiler_call_empty_refs[local]:
  vv_refs (FST (compile_call f ce rt ty target args default_ret sa)) = []
Proof
  Cases_on `target`
  >~ [`IntCall _`] >-
    (simp[compile_call_def, LET_THM] >> rpt (pairarg_tac >> gvs[]) >>
     Cases_on `returns_count > 0` >> Cases_on `return_buf` >> gvs[] >>
     rpt (pairarg_tac >> gvs[]))
  >~ [`ExtCall _ _ p _`] >-
    (PairCases_on `p` >> Cases_on `args` >> simp[compile_call_def, LET_THM] >>
     rpt (pairarg_tac >> gvs[]) >> IF_CASES_TAC >> simp[]) >>
  simp[compile_call_def, LET_THM] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  rpt (pairarg_tac >> gvs[]) >> rpt (IF_CASES_TAC >> simp[]) >>
  rpt (pairarg_tac >> gvs[])
QED

Theorem compiler_expr_builtin_refs[local]:
  (!rt ty es vv sb. bf ce rt ty bi es sa = (vv,sb) /\ local_ptrs_reserved ce sa ==>
      EVERY (\op. !x. op = Var x ==> not_fresh_at sb x) (vv_refs vv)) /\
  local_ptrs_reserved ce sa ==>
  EVERY (\op. !x. op = Var x ==> not_fresh_at
    (SND (compile_expr_body f bf tf ce ty (Builtin ann bi args) sa)) x)
    (vv_refs (FST (compile_expr_body f bf tf ce ty (Builtin ann bi args) sa)))
Proof
  strip_tac >>
  qspec_then `\r. EVERY (\op. !x. op = Var x ==> not_fresh_at (SND r) x) (vv_refs (FST r))`
    mp_tac compiler_expr_builtin_pred >>
  simp[] >>
  (impl_tac >-
    (simp[compile_addmod_names_def, compile_mulmod_names_def,
          compile_powmod256_names_def, LET_THM] >>
     conj_tac >-
       (rpt gen_tac >> Cases_on `bf ce rt ty bi es sa` >>
        metis_tac[pairTheory.FST, pairTheory.SND]) >>
     rpt conj_tac >> rpt gen_tac >> rpt (pairarg_tac >> gvs[]))) >> simp[]
QED

Theorem compiler_child_operand[local]:
  !n ce ty e s vv t.
    expr_child_callback n compile_expr ce ty e s = (vv,t) /\ local_ptrs_reserved ce s ==>
    !x. vv_operand vv = Var x ==> not_fresh_at t x
Proof
  rpt gen_tac >>
  simp[expr_child_callback_def] >> IF_CASES_TAC
  >- metis_tac[cj 1 compiler_compile_var] >>
  simp[invalid_expr_call_def, LET_THM] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[vv_operand_def]
QED

Theorem compiler_compile_refs_mutual[local]:
  (!ce ty e sa vv sb. compile_expr ce ty e sa = (vv,sb) /\
    local_ptrs_reserved ce sa ==>
    EVERY (\op. !x. op = Var x ==> not_fresh_at sb x) (vv_refs vv)) /\
  (!ce rt ty bi args sa vv sb.
    compile_builtin_dispatch ce rt ty bi args sa = (vv,sb) /\
    local_ptrs_reserved ce sa ==>
    EVERY (\op. !x. op = Var x ==> not_fresh_at sb x) (vv_refs vv)) /\
  (!ce vt ty tb rt args sa vv sb.
    compile_type_builtin_dispatch ce vt ty tb rt args sa = (vv,sb) /\
    local_ptrs_reserved ce sa ==>
    EVERY (\op. !x. op = Var x ==> not_fresh_at sb x) (vv_refs vv))
Proof
  ho_match_mp_tac compile_expr_ind >> conj_tac >- suspend "expr" >>
  conj_tac >- suspend "builtin" >> suspend "type_builtin"
QED

Resume compiler_compile_refs_mutual[builtin]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_builtin_dispatch _ _ _ _ _ _ = _` mp_tac >>
  simp[Once compile_expr_raw_def] >>
  qmatch_goalsub_abbrev_tac `compile_builtin_dispatch_body f` >>
  Cases_on `compile_builtin_dispatch_body f ce rt ty bi args sa` >>
  strip_tac >> gvs[] >>
  mp_tac compiler_builtin_empty_refs >> simp[] >> metis_tac[pairTheory.FST, EVERY_DEF]
QED

Resume compiler_compile_refs_mutual[type_builtin]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_type_builtin_dispatch _ _ _ _ _ _ _ = _` mp_tac >>
  simp[Once compile_expr_raw_def] >>
  qmatch_goalsub_abbrev_tac `compile_type_builtin_dispatch_body f` >>
  `EVERY (\op. !x. op = Var x ==> not_fresh_at
    (SND (compile_type_builtin_dispatch_body f ce vt ty tb rt args sa)) x)
    (vv_refs (FST (compile_type_builtin_dispatch_body f ce vt ty tb rt args sa)))` by
    (irule compiler_type_builtin_refs >>
     simp[Abbr `f`, expr_child_callback_def] >> rpt gen_tac >> IF_CASES_TAC
     >- (fs[] >> qpat_assum `!e ce' ty' sa'. _ ==> _`
           (qspecl_then [`HD args`, `ce`, `expr_type (HD args)`, `sa`] mp_tac) >> simp[]) >>
     simp[invalid_expr_call_def, LET_THM] >>
     rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[]) >>
  strip_tac >> gvs[]
QED

Resume compiler_compile_refs_mutual[expr]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_expr _ _ _ _ = _` mp_tac >>
  simp[Once compile_expr_raw_def] >>
  qmatch_goalsub_abbrev_tac `compile_expr_body f bf tf` >>
  `!ce ty e s. ci_mono s (SND (f ce ty e s))` by
    simp[Abbr `f`, ci_mono_expr_child_callback, cj 1 compile_expr_ci_mono] >>
  `!ce ty e s vv t. f ce ty e s = (vv,t) /\ local_ptrs_reserved ce s ==>
     !x. vv_operand vv = Var x ==> not_fresh_at t x` by
    (qspec_then `cenv_defaults_size ce + expr_size e` mp_tac compiler_child_operand >>
     simp[Abbr `f`, SF ETA_ss]) >>
  `!ce ty e s vv t. f ce ty e s = (vv,t) /\ local_ptrs_reserved ce s ==>
     EVERY (\op. !x. op = Var x ==> not_fresh_at t x) (vv_refs vv)` by
    (simp[Abbr `f`, expr_child_callback_def] >> rpt gen_tac >> IF_CASES_TAC
     >- (fs[] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
     simp[invalid_expr_call_def, LET_THM] >>
     rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[]) >>
  `!ce rt ty bi args s vv t. bf ce rt ty bi args s = (vv,t) /\ local_ptrs_reserved ce s ==>
     EVERY (\op. !x. op = Var x ==> not_fresh_at t x) (vv_refs vv)` by
    (simp[Abbr `bf`, builtin_child_callback_def] >> rpt gen_tac >> IF_CASES_TAC
     >- (fs[] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
     simp[invalid_expr_call_def, LET_THM] >>
     rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[]) >>
  `!ce vt ty tb rt args s vv t. tf ce vt ty tb rt args s = (vv,t) /\ local_ptrs_reserved ce s ==>
     EVERY (\op. !x. op = Var x ==> not_fresh_at t x) (vv_refs vv)` by
    (simp[Abbr `tf`, type_child_callback_def] >> rpt gen_tac >> IF_CASES_TAC
     >- (fs[] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
     simp[invalid_expr_call_def, LET_THM] >>
     rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[]) >>
  rpt (qpat_x_assum `!e' ce ty sa. (_:num) < _ ==> _` kall_tac ORELSE
       qpat_x_assum `!args ce rt ty bi sa. (_:num) < _ ==> _` kall_tac ORELSE
       qpat_x_assum `!args ce vt ty tb rt sa. (_:num) < _ ==> _` kall_tac) >>
  rpt (qpat_x_assum `Abbrev _` kall_tac) >>
  Cases_on `e`
  >~ [`IfExp _ _ _ _`] >-
    (strip_tac >> drule_at (Pos last) compiler_ifexp_refs >> simp[] >>
     disch_then irule >> first_assum ACCEPT_TAC)
  >~ [`Builtin _ _ _`] >- suspend "expr_builtin"
  >~ [`TypeBuiltin _ _ _ _`] >-
    (simp[compile_expr_body_def, LET_THM] >> metis_tac[]) >>
  simp[compile_expr_body_def, LET_THM]
  >~ [`compile_subscript _ _ _ _ _ _ _ = _`] >-
    (strip_tac >> drule_at (Pos last) compiler_subscript_refs >> simp[] >>
     disch_then irule >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >~ [`compile_attribute _ _ _ _ _ _ _ = _`] >-
    (strip_tac >> drule_at (Pos last) compiler_attribute_refs >>
     disch_then irule >> metis_tac[]) >>
  TRY (simp[quantHeuristicsTheory.PAIR_EQ_EXPAND] >> rpt strip_tac >>
       gvs[compiler_call_empty_refs, compiler_name_refs, compiler_literal_refs] >> NO_TAC) >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  Cases_on `FLOOKUP ce.ce_module_vars p` >> gvs[] >>
  rename1 `SOME l` >> Cases_on `l` >> gvs[]
QED

Resume compiler_compile_refs_mutual[expr_builtin]:
  simp[quantHeuristicsTheory.PAIR_EQ_EXPAND] >> strip_tac >> gvs[] >>
  irule compiler_expr_builtin_refs >> simp[] >> metis_tac[]
QED

Finalise compiler_compile_refs_mutual

Theorem compiler_compile_refs_not_fresh:
  compile_expr cenv ty e sa = (vv,sb) /\ local_ptrs_reserved cenv sa ==>
  EVERY (\op. !x. op = Var x ==> not_fresh_at sb x) (vv_refs vv)
Proof
  metis_tac[cj 1 compiler_compile_refs_mutual]
QED
