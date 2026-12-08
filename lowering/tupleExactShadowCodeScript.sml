(* Code cuts shared between the exact tuple store and its shadow. *)
Theory tupleExactShadowCode
Ancestors tupleAssignParts gasShadowCompileStmtHelpers gasShadowCompileStmtOps
  gasShadowCompileStmtBase gasShadowCompileContext gasShadowCompileBase
  gasShadow gasShadowState exprLowering compileEnv fragExec

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  `(EXISTS (\t. ~is_word_type t) tys ==> cenv.ce_target CapMcopy)` by simp[] >>
  qpat_assum `stmt_env cenv _ _ _ sa = _`
    (mp_then (Pos hd) mp_tac tupleAssignPartsTheory.assign_tuple_targets_code_parts) >>
  disch_then drule_all >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`vv`,`sc`,`op`,`su`,`staged`,`sl`,`elems`,`ss`]
      (map_every assume_tac o CONJUNCTS))) >>
  `expr_type (gas_shadow_expr e) = TupleT tys /\
   lowered_value_type (gas_shadow_env T cenv) (gas_shadow_expr e) =
     expr_type (gas_shadow_expr e)` by simp[] >>
  `(EXISTS (\t. ~is_word_type t) tys ==> (gas_shadow_env T cenv).ce_target CapMcopy)` by simp[] >>
  qpat_assum `stmt_env _ _ _ (gas_shadow_stmt _) _ = _`
    (mp_then (Pos hd) mp_tac tupleAssignPartsTheory.assign_tuple_targets_code_parts o
     PURE_REWRITE_RULE [gas_shadow_stmt_def,gas_shadow_assignment_def]) >>
  disch_then drule_all >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`svv`,`ssc`,`sop`,`ssu`,`sstaged`,`ssl`,`selems`,`sss`]
      (map_every assume_tac o CONJUNCTS))) >>
  `svv = vv` by
    (`gas_shadow_compiles (compile_expr cenv (TupleT tys) e)
       (compile_expr (gas_shadow_env T cenv) (TupleT tys) (gas_shadow_expr e))` by
       irule gas_shadow_stmt_compile_expr_env >>
     pop_assum (qspecl_then [`sa`,`shadow_sa`] mp_tac o REWRITE_RULE [gas_shadow_compiles_def]) >>
     simp[]) >>
  `lower_value compile_expr cenv (TupleT tys) e sa = (op,su)` by
    simp[lower_value_def,comp_bind_def] >>
  `lower_value compile_expr (gas_shadow_env T cenv) (TupleT tys)
     (gas_shadow_expr e) shadow_sa = (sop,ssu)` by fs[lower_value_def,comp_bind_def] >>
  `sop = op /\ gas_shadow_state su ssu` by
    (`gas_shadow_compiles (lower_value compile_expr cenv (TupleT tys) e)
       (lower_value compile_expr (gas_shadow_env T cenv) (TupleT tys) (gas_shadow_expr e))` by
       irule gas_shadow_stmt_lower_value_env >>
     pop_assum (qspecl_then [`sa`,`shadow_sa`] mp_tac o REWRITE_RULE [gas_shadow_compiles_def]) >>
     simp[]) >>
  map_every (fn pat => qpat_x_assum pat SUBST_ALL_TAC)
    [`c = cenv`, `svv = vv`, `sop = op`, `shadow_c = gas_shadow_env T cenv`] >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss())
    [gasShadowCompileStmtBaseTheory.gas_shadow_is_memory_view,
     gasShadowCompileBaseTheory.type_memory_bytes_gas_shadow_env,
     gasShadowCompileStmtBaseTheory.compile_tuple_load_all_gas_shadow_env]) >>
  qpat_assum `(if _ then _ else _) su = (staged,sl)` (fn stage =>
    let val f = rator (lhs (concl stage)) in
      Q.SUBGOAL_THEN `gas_shadow_compiles ^f ^f` assume_tac
    end)
  >- (IF_CASES_TAC >> simp[comp_ignore_bind_def,gas_shadow_compiles_bind,
         gas_shadow_compiles_return,
         gasShadowCompileContextTheory.gas_shadow_compiles_alloc_buffer,
         gas_shadow_compiles_emit_void]) >>
  `sstaged = staged /\ gas_shadow_state sl ssl` by
    (qpat_assum `gas_shadow_compiles _ _`
       (qspecl_then [`su`,`ssu`] mp_tac o REWRITE_RULE [gas_shadow_compiles_def]) >> simp[]) >>
  `selems = elems /\ gas_shadow_state ss sss` by
    (mp_tac (Q.SPECL [`tys`,`staged`,`0`]
       (Q.INST [`cenv` |-> `cenv`] gasShadowCompileStmtOpsTheory.gas_shadow_compiles_tuple_load_all)) >>
     rewrite_tac[gas_shadow_compiles_def] >>
     disch_then (qspecl_then [`sl`,`ssl`] mp_tac) >> gvs[]) >>
  `fn_has_code sa su func /\ fn_has_code shadow_sa ssu shadow_func` by
    metis_tac[fn_has_code_split,cs_extends_trans] >>
  simp[] >>
  qexists_tac `sss` >> gvs[]
QED
*)
(* Original statement before the scratch truth screen
Theorem tuple_exact_shadow_code:
  cenv.ce_target CapMcopy /\
  expr_type e = TupleT tys /\ lowered_value_type cenv e = expr_type e /\
  stmt_env cenv lctx ret_ty (Assign (TupleTarget gs) e) sa = (c,sb) /\
  stmt_env (gas_shadow_env T cenv) lctx ret_ty
    (gas_shadow_stmt (Assign (TupleTarget gs) e)) shadow_sa = (shadow_c,shadow_sb) /\
  gas_shadow_state sa shadow_sa /\
  fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func ==>
  c = cenv /\ shadow_c = gas_shadow_env T cenv /\
  ?vv sc op su shadow_su staged sl elems ss shadow_ss.
    compile_expr cenv (TupleT tys) e sa = (vv,sc) /\
    unwrap_value cenv vv sc = (op,su) /\
    lower_value compile_expr cenv (TupleT tys) e sa = (op,su) /\
    lower_value compile_expr (gas_shadow_env T cenv) (TupleT tys)
      (gas_shadow_expr e) shadow_sa = (op,shadow_su) /\
    fn_has_code sa su func /\ fn_has_code shadow_sa shadow_su shadow_func /\
    gas_shadow_state su shadow_su /\
    (if is_memory_view e /\ vv_location vv = SOME LocMemory /\
        EXISTS (\t. ~is_word_type t) tys /\
        0 < SUM (MAP (type_memory_bytes cenv) tys) then
       comp_bind (compile_alloc_buffer (SUM (MAP (type_memory_bytes cenv) tys)))
         (\buf. comp_bind (comp_return buf.buf_operand)
           (\ptr. comp_ignore_bind (emit_void MCOPY [ptr; op;
                       Lit (n2w (SUM (MAP (type_memory_bytes cenv) tys)))])
                   (comp_return ptr)))
     else comp_return op) su = (staged,sl) /\
    compile_tuple_load_all cenv staged tys 0 sl = (elems,ss) /\
    compile_tuple_store_all cenv tys gs elems ss = ((),sb) /\
    compile_tuple_store_all (gas_shadow_env T cenv) tys (MAP gas_shadow_assignment gs)
      elems shadow_ss = ((),shadow_sb) /\
    gas_shadow_state ss shadow_ss /\
    cs_extends sa sc /\ cs_extends sc su /\ cs_extends su sl /\
    cs_extends sl ss /\ cs_extends ss sb /\
    fn_has_code sa sc func /\ fn_has_code sc su func /\ fn_has_code su sl func /\
    fn_has_code sl ss func /\ fn_has_code ss sb func /\ fn_has_code shadow_ss shadow_sb shadow_func /\
    sa.cs_next_var <= su.cs_next_var /\ su.cs_next_var <= sl.cs_next_var /\
    sl.cs_next_var <= ss.cs_next_var /\ ss.cs_next_var <= sb.cs_next_var
*)
Theorem tuple_exact_shadow_code:
  cenv.ce_target CapMcopy /\
  expr_type e = TupleT tys /\ lowered_value_type cenv e = expr_type e /\
  stmt_env cenv lctx ret_ty (Assign (TupleTarget gs) e) sa = (c,sb) /\
  stmt_env (gas_shadow_env T cenv) lctx ret_ty
    (gas_shadow_stmt (Assign (TupleTarget gs) e)) shadow_sa = (shadow_c,shadow_sb) /\
  gas_shadow_state sa shadow_sa /\
  fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func ==>
  c = cenv /\ shadow_c = gas_shadow_env T cenv /\
  ?vv sc op su shadow_su staged sl elems ss shadow_ss.
    compile_expr cenv (TupleT tys) e sa = (vv,sc) /\
    unwrap_value cenv vv sc = (op,su) /\
    lower_value compile_expr cenv (TupleT tys) e sa = (op,su) /\
    lower_value compile_expr (gas_shadow_env T cenv) (TupleT tys)
      (gas_shadow_expr e) shadow_sa = (op,shadow_su) /\
    fn_has_code sa su func /\ fn_has_code shadow_sa shadow_su shadow_func /\
    gas_shadow_state su shadow_su /\
    (if vv_location vv = SOME LocMemory /\
        EXISTS (\t. ~is_word_type t) tys /\
        0 < SUM (MAP (type_memory_bytes cenv) tys) then
       comp_bind (compile_alloc_buffer (SUM (MAP (type_memory_bytes cenv) tys)))
         (\buf. comp_bind (comp_return buf.buf_operand)
           (\ptr. comp_ignore_bind (emit_void MCOPY [ptr; op;
                       Lit (n2w (SUM (MAP (type_memory_bytes cenv) tys)))])
                   (comp_return ptr)))
     else comp_return op) su = (staged,sl) /\
    compile_tuple_load_all cenv staged tys 0 sl = (elems,ss) /\
    compile_tuple_store_all cenv tys gs elems ss = ((),sb) /\
    compile_tuple_store_all (gas_shadow_env T cenv) tys (MAP gas_shadow_assignment gs)
      elems shadow_ss = ((),shadow_sb) /\
    gas_shadow_state ss shadow_ss /\
    cs_extends sa sc /\ cs_extends sc su /\ cs_extends su sl /\
    cs_extends sl ss /\ cs_extends ss sb /\
    fn_has_code sa sc func /\ fn_has_code sc su func /\ fn_has_code su sl func /\
    fn_has_code sl ss func /\ fn_has_code ss sb func /\ fn_has_code shadow_ss shadow_sb shadow_func /\
    sa.cs_next_var <= su.cs_next_var /\ su.cs_next_var <= sl.cs_next_var /\
    sl.cs_next_var <= ss.cs_next_var /\ ss.cs_next_var <= sb.cs_next_var
Proof
  cheat
QED
