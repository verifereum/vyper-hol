(* Paired compiler cuts for a linked struct literal and its ordered fields. *)
Theory bodyStructFieldsCompileMods
Ancestors
  exprSimAggregateLayout exprSimFullBundleProps exprOperandVar
  stmtLoweringMono gasShadowCompile gasShadowCompileContext
  gasShadowCompileConvert gasShadowCompilePure gasShadowCompileBase
  gasShadowState gasShadow exprLowering exprLoweringProps compileEnv fragExec
  list pair alist context vyperAST venomInst


Theorem code_split_at_ci_mono[local]:
  ci_mono a b /\ ci_mono b c /\ fn_has_code a c f ==>
  fn_has_code a b f /\ fn_has_code b c f
Proof
  simp[ci_mono_def] >> metis_tac[fn_has_code_split]
QED

Theorem struct_fields_ci_mono[local]:
  compile_struct_lit compile_expr ce ty fs buf off a = (v,b) ==>
  ci_mono a b
Proof
  strip_tac >>
  `ci_mono a (SND (compile_struct_lit compile_expr ce ty fs buf off a))` by
    (irule ci_mono_compile_struct_lit_cfn >> simp[ci_mono_compile_expr_sa]) >>
  qpat_x_assum `ci_mono _ (SND _)` mp_tac >> simp[]
QED

Theorem shadow_compiler_result[local]:
  gas_shadow_compiles f g /\ gas_shadow_state a a' /\ f a = (v,b) ==>
  ?b'. g a' = (v,b') /\ gas_shadow_state b b'
Proof
  simp[gas_shadow_compiles_def] >> strip_tac >>
  first_x_assum drule >> Cases_on `g a'` >> simp[]
QED

Theorem struct_literal_paired_compile:
  compile_expr ce ty (StructLit ann nsid fs) a = (vv,b) /\
  compile_expr (gas_shadow_env T ce) ty (gas_shadow_expr (StructLit ann nsid fs)) a' = (vv,b') /\
  expr_sim_full_code (ctx,shctx,f,f') (a,b,a',b') /\
  n = SUM (MAP (SND o SND) (get_struct_fields ce.ce_struct_fields (nsid_to_string nsid))) ==>
  ?ba m m'.
    compile_alloc_buffer n a = (ba,m) /\
    compile_alloc_buffer n a' = (ba,m') /\
    vv = LocatedValue (expr_type (StructLit ann nsid fs)) (base_ptr ba) /\
    compile_struct_lit compile_expr ce (StructT nsid) fs ba.buf_operand 0 m =
      (ba.buf_operand,b) /\
    compile_struct_lit compile_expr (gas_shadow_env T ce) (StructT nsid)
      (MAP (I ## gas_shadow_expr) fs) ba.buf_operand 0 m' = (ba.buf_operand,b') /\
    expr_sim_full_code (ctx,shctx,f,f') (a,m,a',m') /\
    expr_sim_full_code (ctx,shctx,f,f') (m,b,m',b') /\
    ci_mono a m /\ ci_mono m b /\ ci_mono a' m' /\ ci_mono m' b'
Proof
  strip_tac >>
  drule_then (qx_choosel_then [`ba`,`m`,`u`] strip_assume_tac) compile_struct_literal_inv >>
  qpat_x_assum `expr_sim_full_code _ _`
    (strip_assume_tac o REWRITE_RULE [expr_sim_full_code_def]) >>
  `?m'. compile_alloc_buffer n a' = (ba,m') /\ gas_shadow_state m m'` by
    (irule shadow_compiler_result >>
     irule_at Any gas_shadow_compiles_alloc_buffer >> qexists_tac `a` >> simp[]) >>
  `u = ba.buf_operand` by metis_tac[compiler_struct_lit_result] >>
  `compile_struct_lit compile_expr (gas_shadow_env T ce) (StructT nsid)
      (MAP (I ## gas_shadow_expr) fs) ba.buf_operand 0 m' = (ba.buf_operand,b')` by
    (qpat_assum `n = SUM _` (fn sz =>
       qpat_assum `compile_alloc_buffer n a' = _` (assume_tac o REWRITE_RULE [sz])) >>
     qpat_x_assum `compile_expr _ _ (gas_shadow_expr _) _ = _` mp_tac >>
     simp[gas_shadow_expr_def, compile_struct_literal] >>
     Cases_on `compile_struct_lit compile_expr (gas_shadow_env T ce) (StructT nsid)
       (MAP (I ## gas_shadow_expr) fs) ba.buf_operand 0 m'` >>
     drule_then assume_tac compiler_struct_lit_result >> simp[]) >>
  `ci_mono a m /\ ci_mono a' m'` by
    (mp_tac (Q.SPECL [`n`,`a`] ci_mono_compile_alloc_buffer) >>
     mp_tac (Q.SPECL [`n`,`a'`] ci_mono_compile_alloc_buffer) >> simp[]) >>
  qpat_assum `compile_struct_lit _ _ _ _ _ _ m = _`
    (mp_then Any assume_tac struct_fields_ci_mono) >>
  qpat_assum `compile_struct_lit _ _ _ _ _ _ m' = _`
    (mp_then Any assume_tac struct_fields_ci_mono) >>
  qpat_assum `fn_has_code a b f`
    (mp_then Any (drule_all_then strip_assume_tac) code_split_at_ci_mono) >>
  qpat_assum `fn_has_code a' b' f'`
    (mp_then Any (drule_all_then strip_assume_tac) code_split_at_ci_mono) >>
  qexistsl [`ba`,`m`,`m'`] >> simp[expr_sim_full_code_def]
QED
