(* Compiler-only suffix preservation for selected argument registration. *)
Theory actualRegistrationCode
Ancestors
  actualDecoderPackaging abiDecoderAppend moduleLowering moduleLoweringProps fragExec compileEnv arithmetic list
  loweringShapeProps loweringShapeDefs loweringShapeRules supportedStmtTraverse
  supportedTraverseFalse vyperCompiler venomInst

Theorem cs_appends_register_positional_args:
  !args cenv off. cs_appends (compile_register_positional_args cenv args off)
Proof
  Induct >- simp[compile_register_positional_args_def, cs_appends_return] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[Once compile_register_positional_args_def] >>
  Cases_on `FLOOKUP cenv.ce_vars h0` >> simp[] >>
  Cases_on `var_location_memory_size x` >> simp[] >>
  ho_match_mp_tac cs_appends_bind >> simp[cs_appends_register_abi_arg]
QED

Theorem register_positional_args_append:
  !xs ys cenv off st cenvf stf.
    compile_register_positional_args cenv (xs ++ ys) off st = (cenvf,stf) <=>
    ?cenvm stm.
      compile_register_positional_args cenv xs off st = (cenvm,stm) /\
      compile_register_positional_args cenvm ys
        (off + SUM (MAP (\(name,prim,dyn,sz,info). sz) xs)) stm = (cenvf,stf)
Proof
  Induct >- simp[compile_register_positional_args_def, comp_return_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp_tac (srw_ss()) [APPEND, MAP, SUM, pairTheory.pair_case_thm] >>
  Cases_on `FLOOKUP cenv.ce_vars h0`
  >- (asm_simp_tac (srw_ss()) [compile_register_positional_args_def] >>
      qpat_x_assum `!ys cenv off st cenvf stf. _` (fn th => rewrite_tac[th]) >> simp_tac std_ss [ADD_ASSOC]) >>
  Cases_on `var_location_memory_size x`
  >- (asm_simp_tac (srw_ss()) [compile_register_positional_args_def] >>
      qpat_x_assum `!ys cenv off st cenvf stf. _` (fn th => rewrite_tac[th]) >> simp_tac std_ss [ADD_ASSOC]) >>
  asm_simp_tac (srw_ss()) [compile_register_positional_args_def, comp_bind_def] >>
  Cases_on `compile_register_abi_arg cenv h0 h1 h2 h4 x' off CALLDATALOAD (Lit 0w) 4 st` >>
  simp_tac std_ss [LET_THM, pairTheory.UNCURRY] >>
  qpat_x_assum `!ys cenv off st cenvf stf. _` (fn th => rewrite_tac[th]) >>
  simp_tac std_ss [ADD_ASSOC]
QED

Theorem register_positional_args_suffix_extends:
  compile_register_positional_args cenv args off st = (cenvf,stf) ==>
  cs_extends st stf
Proof
  metis_tac[cs_appends_def, cs_appends_register_positional_args]
QED

Theorem decode_args_suffix_extends:
  compile_decode_args cenv args off opc hi base_adj st = ((),stf) ==>
  cs_extends st stf
Proof
  metis_tac[cs_appends_def, cs_appends_decode_args]
QED

Theorem external_function_registration_boundary:
  compile_external_function_body cenv args nr nkey transient view ss ret_type st =
    ((),stf) /\
  shape_state st /\ cenv_static_ok cenv /\ cenv.ce_return_pc = NONE /\
  ~supported_stmts_expr_exists expr_shape_root ss ==>
  ?ce registered.
    compile_register_positional_args cenv args 4 st = (ce,registered) /\
    compile_guarded_body ce nr nkey transient view ss ret_type registered = ((),stf) /\
    shape_state registered /\ cs_extends registered stf
Proof
  strip_tac >>
  qpat_x_assum `compile_external_function_body _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[compile_external_function_body_def, comp_bind_def] >>
  pairarg_tac >> simp[] >> strip_tac >>
  `cenv_shape_ok (K T) st cenv` by metis_tac[cenv_static_ok_shape_ok] >>
  mp_tac (Q.INST [`VP` |-> `K T`] compile_register_positional_args_shape) >>
  simp[shape_step_def] >> disch_then drule >> simp[] >> strip_tac >>
  `expr_shape_root_mode F = (\e. F)` by simp[FUN_EQ_THM, expr_shape_root_mode_def] >>
  `~supported_stmts_expr_exists (expr_shape_root_mode F) ss` by
    (qspecl_then [`expr_shape_root_mode F`, `ss`, `expr_shape_root`] mp_tac
       (CONJUNCT2 supported_stmt_expr_exists_disj) >>
     simp[ETA_AX]) >>
  rename1 `compile_register_positional_args cenv args 4 st = (ce,registered)` >>
  `cenv_shape_mode_ok (K T) F registered ce` by
    (fs[cenv_shape_ok_def, cenv_shape_mode_ok_def, EVERY_MEM, supported_exists_false] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.SPECL [`ce`, `nr`, `nkey`, `transient`, `view`, `ss`, `ret_type`]
    (Q.INST [`static` |-> `F`, `VP` |-> `K T`] compile_guarded_body_env_shape_mode)) >>
  simp[shape_mode_step_def, shape_mode_extends_def] >>
  disch_then (qspecl_then [`registered`, `stf`] mp_tac) >> simp[]
QED

Theorem external_bodies_run_shape:
  EVERY external_fn_shape_ok fns /\ shape_state st /\
  compile_external_fn_bodies fns st = ((),stf) ==>
  shape_state stf /\ cs_extends st stf
Proof
  strip_tac >> drule (Q.INST [`VP` |-> `K T`] compile_external_fn_bodies_shape) >>
  simp[shape_step_def, shape_extends_def] >> disch_then drule >> simp[]
QED

Theorem external_bodies_append:
  !xs ys st stf.
    compile_external_fn_bodies (xs ++ ys) st = ((),stf) <=>
    ?mid. compile_external_fn_bodies xs st = ((),mid) /\
      compile_external_fn_bodies ys mid = ((),stf)
Proof
  Induct >- simp[compile_external_fn_bodies_def, comp_return_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[compile_external_fn_bodies_def, comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> simp[]) >>
  first_x_assum (fn th => rewrite_tac[th]) >>
  simp[]
QED

Theorem external_bodies_cons_split:
  compile_external_fn_bodies (fn_desc::rest) st = ((),stf) <=>
  ?mid. compile_external_fn_bodies [fn_desc] st = ((),mid) /\
    compile_external_fn_bodies rest mid = ((),stf)
Proof
  MATCH_ACCEPT_TAC (SIMP_RULE std_ss [APPEND]
    (Q.SPEC `[fn_desc]` external_bodies_append))
QED

Theorem external_fallback_suffix_extends:
  shape_state st /\ fallback_shape_ok fallback_fn /\
  new_block fallback_lbl st = (old,fallback_st) /\
  (case fallback_fn of
     NONE => emit_inst REVERT [Lit 0w; Lit 0w] []
   | SOME (ce,pay,nr,key,trans,view,ss,ret) =>
       compile_fallback_body ce pay nr key trans view ss ret)
    fallback_st = ((),entry_end) ==>
  cs_extends st entry_end
Proof
  strip_tac >>
  drule_all shape_state_new_block >> strip_tac >>
  drule cs_extends_new_block >> strip_tac >>
  drule (Q.INST [`VP` |-> `K T`] runtime_fallback_shape) >> simp[shape_step_def] >>
  disch_then drule >> simp[] >> strip_tac >>
  gvs[shape_extends_def] >> metis_tac[cs_extends_trans]
QED

Theorem runtime_dispatch_shape_boundary:
  EVERY (\(sel,lbl,z). isPREFIX "fn_" lbl) selectors /\ shape_state st /\
  fresh_label "fallback" st = (fallback_lbl,label_st) /\
  compile_selector_dispatch_linear (MAP (\(sel,lbl,z). (sel,lbl)) selectors)
    fallback_lbl label_st = ((),dispatch_st) ==>
  shape_state dispatch_st /\ cs_extends st dispatch_st
Proof
  strip_tac >>
  `shape_step F jump_label_ok (\st. T) (fresh_label "fallback")
     (\l st. T /\ compiler_label l /\ label_sfx "fallback" l)` by
    (ho_match_mp_tac shape_step_fresh_label_sfx >> simp[shape_stable_def]) >>
  pop_assum mp_tac >> simp[shape_step_def] >> disch_then drule >>
  simp[] >> strip_tac >>
  `EVERY (\(sel,lbl). jump_label_ok lbl)
     (MAP (\(sel,lbl,z). (sel,lbl)) selectors)` by
    (fs[EVERY_MAP, EVERY_MEM, pairTheory.FORALL_PROD, jump_label_ok_def] >> metis_tac[]) >>
  `jump_label_ok fallback_lbl` by simp[jump_label_ok_def] >>
  `~label_sfx "dispatch" fallback_lbl` by
    (`"fallback" <> "dispatch"` by simp[] >> metis_tac[label_sfx_distinct]) >>
  drule_all (Q.INST [`VP` |-> `K T`] compile_selector_dispatch_linear_shape) >>
  simp[shape_step_def] >> disch_then drule >> simp[] >> strip_tac >>
  gvs[shape_extends_def] >> metis_tac[cs_extends_trans]
QED

Theorem run_lowering_packaged_entry_member:
  run_lowering selectors external_fns internal_fns fallback_fn rpolicy
    bucket_count fn_metadata_bytes dense_buckets entry_info "__entry" = SOME unit /\
  compile_generate_runtime selectors external_fns internal_fns fallback_fn
    rpolicy.rpol_frontend_dispatch bucket_count fn_metadata_bytes dense_buckets
    entry_info (initial_compile_state "__entry") = ((),final) /\
  compile_internal_fn_bodies internal_fns entry_end = (r,final) /\
  shape_state entry_end /\
  shape_extends F jump_label_ok (initial_compile_state "__entry") entry_end /\
  EVERY internal_fn_shape_ok internal_fns /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internal_fns) /\
  ALL_DISTINCT (MAP FST (internal_fn_descriptors internal_fns)) ==>
  MEM (mk_raw_function "__entry" (order_abi_encode_blocks (all_blocks entry_end))) unit.cu_context.ctx_functions
Proof
  strip_tac >> drule runtime_entry_blocks_shape >> strip_tac >>
  `EVERY (\d. ~compiler_label (FST d) /\
    ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks entry_end)))
      (internal_fn_descriptors internal_fns)` by
    (rewrite_tac[EVERY_MEM] >> rpt strip_tac >> BETA_TAC >>
     irule internal_name_not_entry_label >> simp[] >> fs[EVERY_MEM]) >>
  drule_all external_phase_packaged_entry >> strip_tac >>
  qpat_x_assum `run_lowering _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[run_lowering_def] >>
  Cases_on `lowering_policy_ok rpolicy` >> simp[] >>
  Cases_on `lowering_context_ok
    (mk_venom_context (mk_raw_function "__entry" (order_abi_encode_blocks (all_blocks entry_end))::functions)
      (SOME "__entry"))` >> simp[] >> strip_tac >>
  gvs[mk_venom_context_def]
QED
