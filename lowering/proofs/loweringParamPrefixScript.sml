(* Raw unit functions keep their indexed parameter declarations at entry. *)
Theory loweringParamPrefix
Ancestors
  callLayoutDefs context compileEnv moduleLowering list arithmetic
  ctorCallFreeRules intCallCallee emitHelper venomInst loweringShapeDefs rich_list
  loweringRuntimeOpcodes loweringFunctionOpcodes ctorCallFreeValues
  fragExec entryCompileIntervals entryInternalAppend abiDecoderAppend stmtLowering
  finite_map externalEntryShape bodyFullShadowInternalCode
  internalBlockPackagingProps bodyFullShadowInternalRun vyperCompiler venomWf pair
  loweringPackageInsts loweringGroupedOpcodes compileUnit groupedInternalLabels
  supportedStmtTraverse supportedStmtTraverseFalse supportedTraverseFalse
  supportedExprTraverse ctorCallFreeExpr ctorCallFreeStmt loweringShapeProps compileVyper
Libs monadsyntax

Theorem internal_param_decls_prefix[local]:
  !params idx st caps next st'.
    compile_internal_param_decls params idx st = ((caps,next),st') ==>
    st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
    ?insts. st'.cs_current_insts = st.cs_current_insts ++ insts /\
      next = idx + LENGTH insts /\
      EVERY (\i. i.inst_opcode = PARAM) insts /\ param_insts_from idx insts
Proof
  Induct >-
    simp[compile_internal_param_decls_def, comp_return_def, param_insts_from_def] >>
  PairCases >> rpt gen_tac >>
  simp[compile_internal_param_decls_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  PairCases_on `rest_result` >> first_x_assum drule >> strip_tac >>
  gvs[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
      fresh_id_def, fresh_var_def, emit_def] >>
  simp[param_insts_from_def, param_inst_at_def, mk_inst_def, is_param_opcode_def,
       ADD1]
QED

Theorem internal_entry_prefix_layout[local]:
  compile_internal_entry_prefix ce params rb st = (prefix,st') ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  ?users retpc.
    st'.cs_current_insts = st.cs_current_insts ++ users ++ [retpc] /\
    EVERY (\i. i.inst_opcode = PARAM) users /\ retpc.inst_opcode = RETPC_PARAM /\
    param_insts_from 0 (users ++ [retpc])
Proof
  Cases_on `rb` >>
  simp[compile_internal_entry_prefix_def, comp_bind_def, comp_return_def,
       emit_op_def, comp_ignore_bind_def, fresh_id_def, fresh_var_def, emit_def] >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  rename1 `compile_internal_param_decls params _ _ = (decls,_)` >>
  PairCases_on `decls` >> drule internal_param_decls_prefix >> strip_tac >>
  gvs[param_insts_from_append, ADD1, param_inst_at_def, mk_inst_def,
      is_param_opcode_def, param_insts_from_def, APPEND_ASSOC]

QED

Theorem internal_entry_prefix_all_blocks[local]:
  compile_internal_entry_prefix ce params rb st = (prefix,front) /\
  st.cs_current_insts = [] /\ cs_extends front final /\
  no_param_insts (added_insts front final) ==>
  ?bb tail.
    all_blocks final = REVERSE st.cs_blocks ++ bb::tail /\
    bb.bb_label = st.cs_current_bb /\
    canonical_entry_params_from 0 bb.bb_instructions /\
    EVERY (\b. no_param_insts b.bb_instructions) tail
Proof
  strip_tac >> drule internal_entry_prefix_layout >> strip_tac >>
  drule cs_extends_block_stream >> strip_tac >>
  gvs[no_param_insts_def, EVERY_APPEND, EVERY_FLAT, EVERY_MAP, APPEND_ASSOC] >>
  mp_tac (Q.SPECL [`0`, `users`, `[]`, `[retpc]`, `insts`]
    canonical_entry_params_from_complete) >>
  simp[no_param_insts_def, APPEND_ASSOC]
QED

Theorem compile_stmts_no_param_suffix:
  EVERY (\i. ~is_param_opcode i.inst_opcode) (state_inst_suffix n st) ==>
  EVERY (\i. ~is_param_opcode i.inst_opcode)
    (state_inst_suffix n (SND (compile_stmts ce lc ty ss st)))
Proof
  mp_tac (Q.INST [`P` |-> `\opc. ~is_param_opcode opc`,
    `prefix_len` |-> `n`, `allow_params` |-> `F`,
    `R` |-> `(\e. F) : expr -> bool`, `extra_root` |-> `(\e. F) : expr -> bool`]
    compile_stmts_opcode_every_from_expr_suffix) >>
  impl_tac >- rw[is_param_opcode_iff] >>
  simp_tac bool_ss [supported_exists_false, supported_stmt_exists_false, EVERY_MEM] >>
  impl_tac >-
    (map_every qx_gen_tac [`env`, `ret_ty`, `expr`, `s`] >>
     ACCEPT_TAC (SIMP_RULE bool_ss [EVERY_MEM]
       (Q.INST [`prefix_len` |-> `n`, `ce` |-> `env`, `ty` |-> `ret_ty`,
                `e` |-> `expr`, `st` |-> `s`] compile_expr_no_param_suffix))) >>
  disch_then (qspecl_then [`ce`, `lc`, `ty`, `ss`, `st`] ACCEPT_TAC)
QED

val no_param = Q.INST [`P` |-> `\opc. ~is_param_opcode opc`, `allow_params` |-> `F`];
val no_param_steps = map (SRULE [is_param_opcode_iff, DISJ_IMP_THM, FORALL_AND_THM] o no_param)
  [opcode_every_emit_inst_suffix, outcomes_free_alloc_buffer_suffix,
   outcomes_free_fixed_region, outcomes_free_nonreentrant, opcode_every_materialize_internal_params];

Theorem internal_function_entry_segment[local]:
  compile_internal_function ce params rb nr key tr vw ctor imm ss rt entry =
    ((),final) /\ entry.cs_current_insts = [] ==>
  ?bb tail.
    all_blocks final = REVERSE entry.cs_blocks ++ bb::tail /\
    bb.bb_label = entry.cs_current_bb /\
    canonical_entry_params_from 0 bb.bb_instructions /\
    EVERY (\b. no_param_insts b.bb_instructions) tail
Proof
  strip_tac >>
  Cases_on `compile_internal_entry_prefix ce params rb entry` >>
  rename1 `compile_internal_entry_prefix ce params rb entry = (prefix,front)` >>
  qpat_x_assum `compile_internal_function _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[compile_internal_function_entry_factorization, compile_internal_function_entry_def,
       comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  PURE_REWRITE_TAC [Once comp_bind_def] >>
  asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY, FST, SND] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `rest front = _` >>
  `cs_appends rest` by
    (unabbrev_all_tac >>
     rpt (FIRST [
       irule cs_appends_bind >> conj_tac, gen_tac,
       IF_CASES_TAC,
       CHANGED_TAC (simp[cs_appends_prims, cs_appends_emit_helpers, cs_appends_return,
         cs_appends_abi_alloc_buffer, cs_appends_nonreentrant, cs_appends_comp_get,
         cs_appends_stmts]),
       CASE_TAC]) >>
     rw[cs_appends_def] >>
     metis_tac[materialize_internal_params_labels, compile_fixed_region_with_id_labels, pairTheory.SND]) >>
  `cs_extends front final` by fs[cs_appends_def] >>
  `!n st. EVERY (\i. ~is_param_opcode i.inst_opcode) (state_inst_suffix n st) ==>
    EVERY (\i. ~is_param_opcode i.inst_opcode) (state_inst_suffix n (SND (rest st)))` by
    (unabbrev_all_tac >> fs[is_param_opcode_iff] >>
     rpt (FIRST [
       ho_match_mp_tac every_state_insts_bind_suffix >> conj_tac,
       ho_match_mp_tac every_state_insts_ignore_bind_suffix >> conj_tac,
       CHANGED_TAC (simp ([every_state_insts_get_suffix, every_state_insts_return_suffix,
         SRULE [is_param_opcode_iff] compile_stmts_no_param_suffix] @
         no_param_steps)),
       IF_CASES_TAC, CASE_TAC, gen_tac])) >>
  `no_param_insts (added_insts front final)` by
    (first_x_assum (qspecl_then [`LENGTH (state_insts front)`, `front`] mp_tac) >>
     simp[no_param_insts_def, state_inst_suffix_def, added_insts_def]) >>
  drule internal_entry_prefix_all_blocks >> simp[] >> metis_tac[]
QED

Theorem internal_segments_param_prefix[local]:
  compile_internal_fn_bodies packages start = ((),final) ==>
  ?segments.
    all_blocks final = all_blocks start ++ FLAT segments /\
    LIST_REL
      (\d blocks. blocks <> [] /\ (HD blocks).bb_label = FST d /\
        EVERY (\bb. isPREFIX "@" bb.bb_label) (TL blocks) /\
        canonical_param_prefix (mk_internal_function (FST d) blocks (FST (SND d)) (SND (SND d))))
      (internal_fn_descriptors packages) segments
Proof
  disch_tac >> drule compile_internal_fn_bodies_label_segments >> strip_tac >>
  qexists_tac `segments` >> simp[] >>
  rewrite_tac[internal_fn_descriptors_map, LIST_REL_MAP1] >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[combinTheory.o_DEF, pairTheory.FORALL_PROD] >>
  rpt strip_tac >>
  `REVERSE entry.cs_blocks = all_blocks before /\ entry.cs_current_insts = []` by
    gvs[new_block_def, all_blocks_def, LET_THM] >>
  drule internal_function_entry_segment >> simp[] >>
  strip_tac >> gvs[canonical_param_prefix_def, mk_internal_function_def, mk_raw_function_def]
QED

Theorem canonical_entry_without_params[local]:
  no_param_insts insts ==> canonical_entry_params_from k insts
Proof
  Cases_on `insts` >> simp[canonical_entry_params_from_def, no_param_insts_def] >>
  Cases_on `h.inst_opcode` >> simp[is_param_opcode_def]
QED

Theorem raw_entry_param_prefix[local]:
  no_param_insts (state_insts start) ==>
  canonical_param_prefix (mk_raw_function name (all_blocks start))
Proof
  `all_blocks start <> []` by simp[all_blocks_def] >>
  `no_param_insts (state_insts start) <=>
    EVERY (\bb. no_param_insts bb.bb_instructions) (all_blocks start)` by
    simp[state_insts_def, no_param_insts_def, EVERY_FLAT, EVERY_MAP] >>
  Cases_on `all_blocks start` >>
  fs[canonical_param_prefix_def, mk_raw_function_def, canonical_entry_without_params]
QED

Theorem extract_context_param_prefix[local]:
  compile_internal_fn_bodies packages start = ((),final) /\
  no_param_insts (state_insts start) /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors packages) /\
  extract_context_with_internals name packages final = SOME (ctx,data) /\
  ALL_DISTINCT (ctx_fn_names ctx) ==>
  EVERY canonical_param_prefix ctx.ctx_functions
Proof
  strip_tac >>
  drule internal_segments_param_prefix >> simp[] >> strip_tac >>
  `ALL_DISTINCT (MAP FST (internal_fn_descriptors packages))` by
    (drule extract_context_internal_names >> disch_tac >>
     fs[ctx_fn_names_def]) >>
  `EVERY (\d. ~isPREFIX "@" (FST d) /\
         ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks start)))
      (internal_fn_descriptors packages)` by
    (`!lbl. isPREFIX "@" lbl ==> ~internal_label_ok lbl` by
       (Cases >> simp[internal_label_ok_def]) >>
     fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `LIST_REL (\d blocks. blocks <> [] /\ (HD blocks).bb_label = FST d /\
       EVERY (\bb. isPREFIX "@" bb.bb_label) (TL blocks))
     (internal_fn_descriptors packages) segments` by
    (irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[]) >>
  drule_all (Q.SPECL [`internal_fn_descriptors packages`, `segments`,
    `all_blocks start`, `isPREFIX "@"`] package_internal_blocks_separated_segments) >>
  strip_tac >>
  qpat_x_assum `extract_context_with_internals _ _ _ = _` mp_tac >>
  simp[extract_context_with_internals_def, GSYM all_blocks_def, mk_venom_context_def] >>
  strip_tac >> gvs[] >>
  simp[raw_entry_param_prefix] >>
  qpat_x_assum `LIST_REL (\d blocks. _ /\ _ /\ _ /\ _) _ _` mp_tac >>
  simp[LIST_REL_EL_EQN, EVERY_EL, LENGTH_MAP2, EL_MAP2] >> metis_tac[]
QED

Theorem external_package_avoids_false[local]:
  !package. external_package_avoids (\e. F) package
Proof
  PairCases >> simp[external_package_avoids_def, package_body_avoids_def,
    supported_exists_false, supported_stmt_exists_false, EVERY_MEM]
QED

Theorem package_avoids_false[local]:
  package_body_avoids (\e. F) ce ss /\
  fallback_package_avoids (\e. F) fb /\ external_group_avoids (\e. F) group
Proof
  simp[package_body_avoids_def, supported_exists_false, supported_stmt_exists_false, EVERY_MEM] >>
  conj_tac
  >- (Cases_on `fb` >> simp[fallback_package_avoids_def] >>
      PairCases_on `x` >> simp[fallback_package_avoids_def, package_body_avoids_def,
        supported_exists_false, supported_stmt_exists_false, EVERY_MEM]) >>
  Cases_on `group` >> simp[external_group_avoids_def, kwarg_specs_avoid_def,
    external_package_avoids_false, package_body_avoids_def, supported_exists_false,
    supported_stmt_exists_false, EVERY_MEM, FORALL_PROD]
QED

val no_param_ops =
  Q.INST [`P` |-> `\opc. ~is_param_opcode opc`, `allow_params` |-> `F`,
          `root` |-> `(\e. F) : expr -> bool`, `prefix_len` |-> `0`];
val finish_entry_tac =
  disch_then (qspec_then `initial_compile_state "__entry"` mp_tac) >>
  simp_tac (srw_ss()) [state_inst_suffix_zero, no_param_insts_def, initial_compile_state_insts];

val no_param_stmts_at_start = Q.GENL [`ce`, `ty`, `ss`, `st`]
  (Q.INST [`n` |-> `0`, `lc` |-> `NoLoop`] compile_stmts_no_param_suffix);
val no_param_expr_at_start = Q.GENL [`e`, `ce`, `ty`, `st`]
  (Q.INST [`prefix_len` |-> `0`] compile_expr_no_param_suffix);

Theorem runtime_entry_no_params[local]:
  no_param_insts (state_insts (SND (compile_generate_runtime sels exts [] fb
    Linear buckets metadata dense info (initial_compile_state "__entry"))))
Proof
  mp_tac (no_param_ops (Q.INST [`ints` |-> `[]`] opcode_every_generate_runtime_linear_suffix)) >>
  impl_tac >- simp[is_param_opcode_iff] >>
  impl_tac >-
    (simp_tac bool_ss [EVERY_MEM, MEM, supported_exists_false, supported_stmt_exists_false,
       external_package_avoids_false, package_avoids_false] >>
     ACCEPT_TAC (SIMP_RULE bool_ss [EVERY_MEM] no_param_stmts_at_start)) >>
  finish_entry_tac
QED

Theorem grouped_entry_no_params[local]:
  no_param_insts (state_insts (SND (compile_generate_grouped_runtime groups [] fb
    (initial_compile_state "__entry"))))
Proof
  mp_tac (no_param_ops (Q.INST [`ints` |-> `[]`] opcode_every_generate_grouped_runtime_suffix)) >>
  impl_tac >- simp[is_param_opcode_iff] >>
  impl_tac >-
    (simp_tac bool_ss [package_avoids_false, supported_exists_false] >>
     ACCEPT_TAC no_param_expr_at_start) >>
  impl_tac >-
    (simp_tac bool_ss [package_avoids_false] >>
     ACCEPT_TAC no_param_stmts_at_start) >>
  impl_tac >- simp[EVERY_MEM, package_avoids_false] >>
  finish_entry_tac
QED

Theorem deploy_entry_no_params[local]:
  no_param_insts (state_insts (SND (compile_generate_deploy has code_size cap args data_size []
    ce ss pay nr key trans (initial_compile_state "__deploy"))))
Proof
  Cases_on `has` >>
  PURE_REWRITE_TAC [compile_generate_deploy_def, COND_CLAUSES,
    compile_internal_fn_bodies_def, comp_ignore_bind_return_unit, LET_THM,
    pairTheory.ELIM_UNCURRY, no_param_insts_def] >> BETA_TAC
  >- (irule (BETA_RULE (no_param constructor_prefix_opcode_every)) >>
      simp[initial_compile_state_insts, is_param_opcode_iff, EVERY_MEM] >>
      conj_tac
      >- (map_every qx_gen_tac [`env`, `st`] >> strip_tac >>
          mp_tac (Q.SPECL [`env`, `NoneT`, `ss`, `st`]
            (SRULE [state_inst_suffix_zero, EVERY_MEM, is_param_opcode_iff]
              no_param_stmts_at_start)) >> simp[]) >>
      rw[]) >>
  `compile_simple_deploy code_size cap =
      compile_constructor_epilogue (code_size + cap) 0 (Lit 0w)` by
    simp[compile_simple_deploy_def, compile_constructor_epilogue_def] >>
  pop_assum SUBST1_TAC >>
  irule (BETA_RULE (no_param outcomes_free_constructor_epilogue)) >>
  simp[initial_compile_state_insts, is_param_opcode_iff]
QED

fun runtime_param_prefix_tac entry_no_params =
  qmatch_asmsub_abbrev_tac `extract_context_with_internals "__entry" packages final = _` >>
  irule extract_context_param_prefix >>
  conj_tac >- fs[lowering_context_ok_def] >>
  qexistsl_tac [`data`, `final`, `"__entry"`, `packages`, `start`] >>
  simp[] >> conj_tac
  >- metis_tac[entry_no_params, SND] >>
  simp[Abbr `packages`, unit_package_internal_labels];

Theorem lower_vyper_runtime_unit_mods_param_prefix:
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit ==>
  EVERY canonical_param_prefix unit.cu_context.ctx_functions
Proof
  simp[lower_vyper_runtime_unit_mods_def] >>
  pairarg_tac >> simp[AllCaseEqs()] >> strip_tac
  >- (drule grouped_internal_run_labels >>
      simp[EVERY_MAP, package_external_group_unit_labels] >> strip_tac >>
      runtime_param_prefix_tac grouped_entry_no_params) >>
  drule runtime_internal_run_labels >>
  impl_tac >-
    simp[build_selectors_fn_labels, EVERY_MAP, EVERY_MEM, FORALL_PROD,
         package_external_fn_unit_def, set_external_package_target_def,
         unit_package_internal_labels] >>
  strip_tac >>
  runtime_param_prefix_tac runtime_entry_no_params
QED

Theorem lower_vyper_deploy_unit_mods_param_prefix:
  lower_vyper_deploy_unit_mods mods exps rp bc = SOME unit ==>
  EVERY canonical_param_prefix unit.cu_context.ctx_functions
Proof
  simp[lower_vyper_deploy_unit_mods_def] >>
  pairarg_tac >> simp[] >>
  rename1 `classify_functions_unit mods exps = (_,_,_,ctor,_)` >>
  Cases_on `ctor` >> simp[] >> pairarg_tac >> simp[AllCaseEqs()] >> strip_tac
  >- (qpat_x_assum `run_deploy_lowering F _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
      simp[run_deploy_lowering_def] >> pairarg_tac >>
      simp[AllCaseEqs(), extract_context_with_internals_def, GSYM all_blocks_def,
        internal_fn_descriptors_def, package_internal_blocks_def] >>
      strip_tac >> gvs[install_immutable_reservation_def, mk_venom_context_def] >>
      irule raw_entry_param_prefix >> metis_tac[deploy_entry_no_params, SND]) >>
  drule deploy_internal_run_labels >> strip_tac >>
  qmatch_asmsub_abbrev_tac `extract_context_with_internals "__deploy" packages final = _` >>
  `unit.cu_context.ctx_functions = raw.ctx_functions` by fs[install_immutable_reservation_def] >>
  simp[] >> irule extract_context_param_prefix >>
  conj_tac >- fs[lowering_context_ok_def, ctx_fn_names_def] >>
  qexistsl_tac [`data`, `final`, `"__deploy"`, `packages`, `start`] >>
  simp[] >> conj_tac
  >- metis_tac[deploy_entry_no_params, SND] >>
  simp[Abbr `packages`, unit_package_internal_labels]
QED
