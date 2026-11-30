(* Linked source typing and layout for the tuple literal allocation. *)
Theory bodyMemTupleLayoutMods
Ancestors
  exprSimAggregateLayout exprBodyPreProps exprSimHypsDefs internalReturnMemoryMem
  exprSimAlloc exprLoweringProps fragExec allocLimits structFieldsProps
  valueEncoding vyperAST

Theorem make_tuple_evaluated_layout_mods:
  expr_body_pre_mods mods ce cx env (Builtin ann (MakeArray NONE bnd) args) es ==>
  ?tys tvs. ann = TupleT tys /\
    LIST_REL (\t e. arg_type_fits (expr_type e) t) tys args /\
    OPT_MMAP (evaluate_type (get_tenv cx)) tys = SOME tvs /\
    evaluate_type (get_tenv cx) ann = SOME (TupleTV tvs) /\
    SUM (MAP (type_memory_bytes ce) tys) = type_memory_size_list tvs
Proof
  strip_tac >>
  drule expr_body_pre_mods_well_typed >> strip_tac >>
  drule expr_body_pre_mods_inv >> strip_tac >>
  drule expr_sim_inv_mods_env >>
  simp[vyperTypeInvariantsTheory.env_consistent_def,
       vyperTypeInvariantsTheory.env_context_consistent_def] >> strip_tac >>
  drule expr_sim_inv_mods_memory_layout >> strip_tac >>
  gvs[vyperTypeSystemTheory.well_typed_expr_def,
      vyperTypeSystemTheory.well_typed_builtin_app_def,
      vyperTypeSystemTheory.well_formed_type_def,
      vyperTypeArgFitsTheory.arg_types_fit_LIST_REL,
      vyperValueTheory.evaluate_type_def, vyperValueTheory.evaluate_types_OPT_MMAP,
      AllCaseEqs()] >>
  Cases_on `OPT_MMAP (evaluate_type (get_tenv cx)) tys` >> gvs[] >>
  conj_tac >- gvs[listTheory.LIST_REL_EL_EQN, listTheory.EL_MAP] >>
  irule tuple_memory_bytes_size >> goal_assum (drule_at Any) >> simp[]
QED

Theorem tuple_body_allocation_layout_mods:
  expr_body_pre_mods mods ce cx env (Builtin ann (MakeArray NONE bnd) args) st /\
  compile_expr ce ty (Builtin ann (MakeArray NONE bnd) args) sa = (vv,sb) /\
  fn_has_code sa sb func ==>
  ?tys tvs ba sm u.
    ann = TupleT tys /\
    LIST_REL (\t e. arg_type_fits (expr_type e) t) tys args /\
    vv = LocatedValue ann (mk_ptr u LocMemory) /\
    compile_alloc_buffer (type_memory_size_list tvs) sa = (ba,sm) /\
    compile_make_tuple compile_expr ce args tys ba.buf_operand 0 sm = (u,sb) /\
    OPT_MMAP (evaluate_type (get_tenv cx)) tys = SOME tvs /\
    evaluate_type (get_tenv cx) ann = SOME (TupleTV tvs) /\
    SUM (MAP (type_memory_bytes ce) tys) = type_memory_size_list tvs /\
    type_memory_size_list tvs < dimword (:256) /\
    ci_mono sa sm /\ ci_mono sm sb /\ cs_extends sa sm /\ cs_extends sm sb /\
    fn_has_code sa sm func /\ fn_has_code sm sb func /\
    MEM (mk_inst sa.cs_next_id ALLOCA [Lit (n2w (type_memory_size_list tvs))]
      [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func)
Proof
  strip_tac >> drule compile_tuple_literal_inv >> strip_tac >> gvs[] >>
  drule make_tuple_evaluated_layout_mods >> strip_tac >> gvs[] >>
  gvs[exprLoweringTheory.tuple_literal_types_def, listTheory.MAP_MAP_o] >>
  `ci_mono sa sm` by metis_tac[ci_mono_compile_alloc_buffer, pairTheory.SND] >>
  `ci_mono sm sb` by
    metis_tac[ci_mono_compile_make_tuple_cfn, compile_expr_ci_mono, pairTheory.SND] >>
  `cs_extends sa sm /\ cs_extends sm sb` by gvs[ci_mono_def] >>
  drule_all fn_has_code_split >> strip_tac >>
  `SUM (MAP (type_memory_bytes ce) tys) < 2 ** 64` by
    gvs[expr_body_pre_mods_def, alloc_limits_expr_def, type_alloc_ok_def,
        compileEnvTheory.type_memory_bytes_def,
        compileEnvTheory.is_word_type_def] >>
  `SUM (MAP (type_memory_bytes ce) tys) < dimword (:256)` by
    fs[wordsTheory.dimword_def] >>
  `type_memory_size_list tvs < dimword (:256)` by metis_tac[] >>
  drule_all buffer_alloc_code >> strip_tac >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED
