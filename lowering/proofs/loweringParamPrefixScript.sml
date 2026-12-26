(* Raw lowering confines parameters to the internal prologue. *)
Theory loweringParamPrefix
Ancestors
  callLayoutDefs context compileEnv moduleLowering list arithmetic
  intCallCalleeInterleavedStatic
  ctorCallFreeRules intCallCallee emitHelper venomInst loweringShapeDefs rich_list
  loweringRuntimeOpcodes loweringFunctionOpcodes ctorCallFreeValues
  fragExec entryCompileIntervals entryInternalAppend abiDecoderAppend stmtLowering
  finite_map externalEntryShape bodyFullShadowInternalCode
  internalBlockPackagingProps bodyFullShadowInternalRun vyperCompiler venomWf pair
  loweringPackageInsts loweringGroupedOpcodes compileUnit groupedInternalLabels
  supportedStmtTraverse supportedStmtTraverseFalse supportedTraverseFalse
  supportedExprTraverse ctorCallFreeExpr ctorCallFreeStmt loweringShapeProps compileVyper
  paramLayout[qualified] intCallPrologueShape[qualified]
Libs monadsyntax

Definition params_in_entry_prologue_def:
  params_in_entry_prologue fn <=>
    ?bb tail prologue code.
      fn.fn_blocks = bb::tail /\ bb.bb_instructions = prologue ++ code /\
      EVERY (\i. MEM i.inst_opcode [ASSIGN; PARAM; ALLOCA; MSTORE; RETPC_PARAM]) prologue /\
      no_param_insts code /\ EVERY (\b. no_param_insts b.bb_instructions) tail
End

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
   outcomes_free_nonreentrant];

Theorem internal_function_entry_segment[local]:
  compile_internal_function ce params rb nr key tr vw ctor imm ss rt entry =
    ((),final) /\ entry.cs_current_insts = [] ==>
  ?bb tail.
    all_blocks final = REVERSE entry.cs_blocks ++ bb::tail /\
    bb.bb_label = entry.cs_current_bb /\
    (?prologue code. bb.bb_instructions = prologue ++ code /\
      EVERY (\i. MEM i.inst_opcode [ASSIGN; PARAM; ALLOCA; MSTORE; RETPC_PARAM]) prologue /\
      no_param_insts code) /\
    EVERY (\b. no_param_insts b.bb_instructions) tail
Proof
  strip_tac >>
  Cases_on `compile_internal_function_entry ce params rb ctor imm rt entry` >>
  rename1 `compile_internal_function_entry ce params rb ctor imm rt entry = (en,front)` >>
  qpat_x_assum `compile_internal_function _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  once_rewrite_tac[compile_internal_function_entry_factorization] >>
  simp[Once comp_bind_def] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `rest front = ((),final)` >>
  PairCases_on `en` >>
  drule_then strip_assume_tac internal_function_entry_opcodes >>
  `cs_appends rest` by
    (unabbrev_all_tac >>
     rpt (FIRST [
       irule cs_appends_bind >> conj_tac,
       irule cs_appends_ignore_bind >> conj_tac, gen_tac,
       IF_CASES_TAC,
       CHANGED_TAC (simp[cs_appends_prims, cs_appends_emit_helpers, cs_appends_return,
         cs_appends_nonreentrant, cs_appends_comp_get,
         cs_appends_stmts]),
       CASE_TAC]) >>
     simp[cs_appends_def]) >>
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
  drule cs_extends_block_stream >> strip_tac >>
  fs[no_param_insts_def, EVERY_APPEND, EVERY_FLAT, EVERY_MAP] >>
  qexistsl_tac [`code`, `insts`] >> simp[]
QED

Theorem internal_segments_param_prefix[local]:
  compile_internal_fn_bodies packages start = ((),final) ==>
  ?segments.
    all_blocks final = all_blocks start ++ FLAT segments /\
    LIST_REL
      (\d blocks. blocks <> [] /\ (HD blocks).bb_label = FST d /\
        EVERY (\bb. isPREFIX "@" bb.bb_label) (TL blocks) /\
        params_in_entry_prologue (mk_internal_function (FST d) blocks (FST (SND d)) (SND (SND d))))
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
  strip_tac >> gvs[params_in_entry_prologue_def, mk_internal_function_def, mk_raw_function_def] >>
  qexistsl_tac [`prologue`, `code`] >> simp[]
QED

Theorem raw_entry_param_prefix[local]:
  no_param_insts (state_insts start) ==>
  params_in_entry_prologue (mk_raw_function name (all_blocks start))
Proof
  `no_param_insts (state_insts start) <=>
    EVERY (\bb. no_param_insts bb.bb_instructions) (all_blocks start)` by
    simp[state_insts_def, no_param_insts_def, EVERY_FLAT, EVERY_MAP] >>
  simp[] >> Cases_on `all_blocks start` >- fs[all_blocks_def] >>
  simp[params_in_entry_prologue_def, mk_raw_function_def] >>
  strip_tac >> qexistsl_tac [`[]`, `h.bb_instructions`] >> simp[]
QED

Theorem params_in_entry_prologue_order_abi_encode_blocks[local]:
  params_in_entry_prologue (fn with fn_blocks := order_abi_encode_blocks fn.fn_blocks) <=>
  params_in_entry_prologue fn
Proof
  qspec_then `fn.fn_blocks` strip_assume_tac order_abi_encode_blocks_entry >>
  Cases_on `fn.fn_blocks` >>
  Cases_on `order_abi_encode_blocks fn.fn_blocks` >>
  gvs[params_in_entry_prologue_def, EVERY_MEM]
QED

Theorem raw_ordered_entry_param_prefix[local]:
  no_param_insts (state_insts start) ==>
  params_in_entry_prologue (mk_raw_function name (order_abi_encode_blocks (all_blocks start)))
Proof
  strip_tac >>
  `mk_raw_function name (order_abi_encode_blocks (all_blocks start)) =
    (mk_raw_function name (all_blocks start)) with
    fn_blocks := order_abi_encode_blocks (all_blocks start)` by
    simp[mk_raw_function_def] >>
  pop_assum SUBST1_TAC >>
  mp_tac (Q.INST [`fn` |-> `mk_raw_function name (all_blocks start)`]
    params_in_entry_prologue_order_abi_encode_blocks) >>
  simp[mk_raw_function_def, params_in_entry_prologue_def] >>
  mp_tac (Q.INST [`name` |-> `name`, `start` |-> `start`] raw_entry_param_prefix) >>
  simp[mk_raw_function_def, params_in_entry_prologue_def]
QED

Theorem extract_context_param_prefix[local]:
  compile_internal_fn_bodies packages start = ((),final) /\
  no_param_insts (state_insts start) /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors packages) /\
  extract_context_with_internals name packages final = SOME (ctx,data) /\
  ALL_DISTINCT (ctx_fn_names ctx) ==>
  EVERY params_in_entry_prologue ctx.ctx_functions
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
  simp[EL_MAP, raw_ordered_entry_param_prefix, params_in_entry_prologue_order_abi_encode_blocks] >>
  qpat_x_assum `LIST_REL (\d blocks. _ /\ _ /\ _ /\ _) _ _` mp_tac >>
  simp[LIST_REL_EL_EQN, EVERY_EL, LENGTH_MAP2, EL_MAP2, EL_MAP,
       params_in_entry_prologue_order_abi_encode_blocks] >> metis_tac[]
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

Theorem runtime_entry_no_params:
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

Theorem grouped_entry_no_params:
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

Theorem deploy_entry_no_params:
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
  EVERY params_in_entry_prologue unit.cu_context.ctx_functions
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
  EVERY params_in_entry_prologue unit.cu_context.ctx_functions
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
      irule raw_ordered_entry_param_prefix >> metis_tac[deploy_entry_no_params, SND]) >>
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

Theorem prologue_args_indexed_params[local]:
  !params ce idx st pr st'.
    compile_internal_prologue_args ce params idx st = (pr,st') ==>
    ?new.
      st'.cs_current_insts = st.cs_current_insts ++ new /\
      param_insts_from idx (FILTER (\i. is_param_opcode i.inst_opcode) new) /\
      EVERY (\i. i.inst_opcode = PARAM)
        (FILTER (\i. is_param_opcode i.inst_opcode) new) /\
      LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) new) = LENGTH params
Proof
  Induct >- simp[compile_internal_prologue_args_def, comp_return_def, param_insts_from_def] >>
  Cases >> rpt gen_tac >>
  simp[compile_internal_prologue_args_def, emit_op_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, fresh_id_def, fresh_var_def,
       emit_def] >>
  pairarg_tac >> gvs[] >> strip_tac >>
  drule intCallPrologueShapeTheory.materialize_internal_params_shape >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  rename1 `EVERY (\i. i.inst_opcode = ALLOCA \/ i.inst_opcode = MSTORE) mat` >>
  `FILTER (\i. is_param_opcode i.inst_opcode) mat = []` by
    (fs[FILTER_EQ_NIL, EVERY_MEM] >> rpt strip_tac >> res_tac >> gvs[is_param_opcode_def]) >>
  gvs[APPEND_ASSOC, FILTER_APPEND_DISTRIB, mk_inst_def,
      param_insts_from_def, param_inst_at_def, is_param_opcode_def, ADD1]
QED

Theorem fixed_region_entry_insts[local]:
  compile_fixed_region_with_id sz st = (r,st') ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  ?new. st'.cs_current_insts = st.cs_current_insts ++ new /\
    no_param_insts new /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) new
Proof
  simp[compile_fixed_region_with_id_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, fresh_id_def, fresh_var_def, emit_def,
       mk_inst_def, no_param_insts_def, is_param_opcode_def] >> strip_tac >> gvs[is_param_opcode_def]
QED

Theorem indexed_user_return_layout[local]:
  !ps idx.
    param_insts_from idx ps /\ EVERY (\i. i.inst_opcode = PARAM) ps /\
    pc.inst_opcode = RETPC_PARAM /\ param_inst_at (idx + LENGTH ps) pc ==>
    canonical_entry_params_from idx (ps ++ [pc])
Proof
  Induct >> simp[canonical_entry_params_from_def, param_insts_from_def,
                no_param_insts_def, ADD_CLAUSES] >>
  rpt strip_tac >> first_x_assum (qspec_then `SUC idx` mp_tac) >>
  simp[ADD_CLAUSES]
QED

Theorem internal_prologue_param_layout[local]:
  compile_internal_prologue ce params rb rt st = (r,st') ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  ?insts.
    st'.cs_current_insts = st.cs_current_insts ++ insts /\
    canonical_entry_params_from 0 (FILTER (\i. is_param_opcode i.inst_opcode) insts) /\
    LENGTH (FILTER (\i. i.inst_opcode = PARAM) insts) =
      LENGTH params + (if rb then 1 else 0) /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) insts
Proof
  Cases_on `rb` >> Cases_on `rt` >> Cases_on `0 < ce.ce_returns_count` >>
  simp[compile_internal_prologue_def, compile_alloc_buffer_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_op_def, fresh_id_def, fresh_var_def, emit_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >>
  drule intCallPrologueShapeTheory.compile_internal_prologue_args_shape >> strip_tac >>
  drule prologue_args_indexed_params >> strip_tac >>
  gvs[compile_alloc_buffer_def, comp_bind_def, comp_ignore_bind_def,
      comp_return_def, emit_op_def, fresh_id_def, fresh_var_def, emit_def] >>
  rename1 `EVERY (\i. i.inst_opcode = PARAM \/ i.inst_opcode = ALLOCA \/ i.inst_opcode = MSTORE) new` >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) new` by
    (fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> gvs[]) >>
  `FILTER (\i. i.inst_opcode = PARAM) new = FILTER (\i. is_param_opcode i.inst_opcode) new` by
    (fs[FILTER_EQ] >> fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> gvs[is_param_opcode_def]) >>
  gvs[APPEND_ASSOC, FILTER_APPEND_DISTRIB, mk_inst_def, is_param_opcode_def,
      EVERY_APPEND, param_insts_from_def, param_inst_at_def] >>
  FIRST [irule indexed_user_return_layout,
         simp[Once canonical_entry_params_from_def, param_inst_at_def, mk_inst_def, is_param_opcode_def] >>
         irule indexed_user_return_layout] >>
  simp[param_inst_at_def, mk_inst_def, is_param_opcode_def, ADD1, ADD_COMM]
QED

Theorem internal_function_entry_param_layout[local]:
  compile_internal_function_entry ce params rb ctor ilen rt st = (r,st') ==>
  st'.cs_blocks = st.cs_blocks /\ st'.cs_current_bb = st.cs_current_bb /\
  ?insts.
    st'.cs_current_insts = st.cs_current_insts ++ insts /\
    canonical_entry_params_from 0 (FILTER (\i. is_param_opcode i.inst_opcode) insts) /\
    LENGTH (FILTER (\i. i.inst_opcode = PARAM) insts) =
      LENGTH params + (if rb then 1 else 0) /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) insts
Proof
  Cases_on `ctor /\ ilen > 0`
  >- (Cases_on `compile_fixed_region_with_id ilen st` >>
      rename1 `compile_fixed_region_with_id ilen st = (res,s1)` >>
      Cases_on `compile_internal_prologue ce params rb rt s1` >>
      simp[compile_internal_function_entry_def, comp_bind_def, comp_return_def] >>
      strip_tac >> drule fixed_region_entry_insts >> strip_tac >>
      drule internal_prologue_param_layout >> strip_tac >>
      rename1 `no_param_insts pre` >>
      `FILTER (\i. is_param_opcode i.inst_opcode) pre = [] /\
       FILTER (\i. i.inst_opcode = PARAM) pre = []` by
        (fs[no_param_insts_def, FILTER_EQ_NIL, EVERY_MEM, is_param_opcode_iff] >> metis_tac[]) >>
      gvs[APPEND_ASSOC, FILTER_APPEND_DISTRIB, EVERY_APPEND]) >>
  Cases_on `compile_internal_prologue ce params rb rt st` >>
  simp[compile_internal_function_entry_def, comp_bind_def, comp_return_def] >>
  strip_tac >> drule internal_prologue_param_layout >> strip_tac >> gvs[]
QED

Theorem internal_function_entry_layout_segment[local]:
  compile_internal_function ce params rb nr key tr vw ctor imm ss rt entry =
    ((),final) /\ entry.cs_current_insts = [] ==>
  ?bb tail.
    all_blocks final = REVERSE entry.cs_blocks ++ bb::tail /\
    bb.bb_label = entry.cs_current_bb /\
    param_layout_ok (mk_raw_function entry.cs_current_bb (bb::tail)) /\
    LENGTH (FILTER (\i. i.inst_opcode = PARAM) bb.bb_instructions) =
      LENGTH params + (if rb then 1 else 0)
Proof
  strip_tac >>
  Cases_on `compile_internal_function_entry ce params rb ctor imm rt entry` >>
  rename1 `compile_internal_function_entry ce params rb ctor imm rt entry = (prefix,front)` >>
  drule internal_function_entry_param_layout >> strip_tac >>
  qpat_x_assum `compile_internal_function _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[compile_internal_function_entry_factorization, comp_ignore_bind_def,
       comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  PURE_REWRITE_TAC [Once comp_bind_def] >>
  asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY, FST, SND] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `rest front = _` >>
  `cs_appends rest` by
    (unabbrev_all_tac >>
     rpt (FIRST [irule cs_appends_bind >> conj_tac, gen_tac, IF_CASES_TAC,
       CHANGED_TAC (simp[cs_appends_prims, cs_appends_emit_helpers, cs_appends_return,
         cs_appends_nonreentrant, cs_appends_comp_get, cs_appends_stmts]), CASE_TAC])) >>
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
  drule cs_extends_block_stream >> strip_tac >>
  fs[no_param_insts_def, EVERY_APPEND, EVERY_FLAT, EVERY_MAP] >>
  simp[mk_raw_function_def, paramLayoutTheory.param_layout_ok_def, FILTER_APPEND_DISTRIB,
       dropWhile_APPEND_EVERY] >>
  rename1 `canonical_entry_params_from 0 (FILTER _ pre)` >>
  rename1 `added_insts front final = suffix ++ _` >>
  `FILTER (\i. is_param_opcode i.inst_opcode) suffix = [] /\
    FILTER (\i. i.inst_opcode = PARAM) suffix = []` by
    (fs[FILTER_EQ_NIL, EVERY_MEM, is_param_opcode_iff] >> metis_tac[]) >>
  fs[no_param_insts_def, EVERY_MEM] >> metis_tac[MEM_dropWhile_IMP]
QED

val internal_segment_param_layout = ``
  \(label,ce,params:(string # bool) list,buf,nr:bool,key:num,trans:bool,
     view:bool,ctor:bool,ilen:num,ss:stmt list,rt:type option) blocks.
    blocks <> [] /\ (HD blocks).bb_label = label /\
    EVERY (\bb. isPREFIX "@" bb.bb_label) (TL blocks) /\
    param_layout_ok (mk_internal_function label blocks buf ce.ce_returns_count) /\
    LENGTH (fn_user_param_insts (mk_internal_function label blocks buf ce.ce_returns_count)) =
      LENGTH params + (if buf then 1 else 0)``;

Theorem internal_segments_param_layout[local]:
  compile_internal_fn_bodies packages start = ((),final) ==>
  ?segments.
    all_blocks final = all_blocks start ++ FLAT segments /\
    LIST_REL ^internal_segment_param_layout packages segments
Proof
  strip_tac >> drule compile_internal_fn_bodies_label_segments >> strip_tac >>
  qexists_tac `segments` >> simp[] >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >>
  simp[pairTheory.FORALL_PROD] >>
  rpt strip_tac >>
  `REVERSE entry.cs_blocks = all_blocks before /\ entry.cs_current_insts = []` by
    gvs[new_block_def, all_blocks_def, LET_THM] >>
  drule_all internal_function_entry_layout_segment >> simp[] >> strip_tac >>
  gvs[paramLayoutTheory.param_layout_ok_def, mk_internal_function_def, mk_raw_function_def,
      fn_user_param_insts_def, callLayoutDefsTheory.fn_entry_insts_def, entry_block_def]
QED

Theorem raw_entry_param_layout[local]:
  no_param_insts (state_insts start) ==>
  param_layout_ok (mk_raw_function name (order_abi_encode_blocks (all_blocks start))) /\
  fn_user_param_insts (mk_raw_function name (order_abi_encode_blocks (all_blocks start))) = []
Proof
  `all_blocks start <> []` by simp[all_blocks_def] >>
  `order_abi_encode_blocks (all_blocks start) <> []` by simp[order_abi_encode_blocks_entry] >>
  simp[state_insts_def, no_param_insts_def, EVERY_FLAT, EVERY_MAP] >>
  strip_tac >>
  Cases_on `order_abi_encode_blocks (all_blocks start)` >> gvs[] >>
  `EVERY (\i. ~is_param_opcode i.inst_opcode) h.bb_instructions /\
     EVERY (\b. EVERY (\i. ~is_param_opcode i.inst_opcode) b.bb_instructions) t` by
    (fs[EVERY_MEM] >> rpt strip_tac >>
     metis_tac[order_abi_encode_blocks_mem, MEM]) >>
  `FILTER (\i. is_param_opcode i.inst_opcode) h.bb_instructions = [] /\
   FILTER (\i. i.inst_opcode = PARAM) h.bb_instructions = []` by
    (fs[FILTER_EQ_NIL, EVERY_MEM, is_param_opcode_iff] >> metis_tac[]) >>
  simp[paramLayoutTheory.param_layout_ok_def, mk_raw_function_def, fn_user_param_insts_def,
       callLayoutDefsTheory.fn_entry_insts_def, entry_block_def, canonical_entry_params_from_def,
       no_param_insts_def, EVERY_MEM] >>
  fs[EVERY_MEM] >> metis_tac[MEM_dropWhile_IMP]
QED

Theorem order_abi_encode_param_layout[local]:
  param_layout_ok (f with fn_blocks := order_abi_encode_blocks f.fn_blocks) <=>
  param_layout_ok f
Proof
  Cases_on `f.fn_blocks`
  >- simp[paramLayoutTheory.param_layout_ok_def, order_abi_encode_blocks_def] >>
  rename1 `f.fn_blocks = bb::bbs` >>
  mp_tac (Q.SPEC `bb::bbs` order_abi_encode_blocks_entry) >>
  Cases_on `order_abi_encode_blocks (bb::bbs)` >> simp[] >>
  gvs[paramLayoutTheory.param_layout_ok_def, EVERY_MEM]
QED

Theorem order_abi_encode_user_params:
  fn_user_param_insts (f with fn_blocks := order_abi_encode_blocks f.fn_blocks) =
  fn_user_param_insts f
Proof
  simp[fn_user_param_insts_def, callLayoutDefsTheory.fn_entry_insts_def, entry_block_def,
       NULL_EQ, order_abi_encode_blocks_entry]
QED

Theorem package_segments_param_layout[local]:
  !packages segments.
    LIST_REL ^internal_segment_param_layout packages segments ==>
    EVERY param_layout_ok
      (MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d)) (SND (SND d)))
        (internal_fn_descriptors packages) segments) /\
    MAP (LENGTH o fn_user_param_insts)
      (MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d)) (SND (SND d)))
        (internal_fn_descriptors packages) segments) =
    MAP (\(label,ce,params,buf,nr,key,trans,view,ctor,ilen,ss,rt).
      LENGTH params + (if buf then 1 else 0)) packages
Proof
  Induct >- (Cases >> simp[internal_fn_descriptors_def]) >>
  PairCases >> Cases >> simp[internal_fn_descriptors_def]
QED

Theorem extract_context_param_layout[local]:
  compile_internal_fn_bodies packages start = ((),final) /\
  no_param_insts (state_insts start) /\
  EVERY (\bb. ~internal_label_ok bb.bb_label) (all_blocks start) /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors packages) /\
  extract_context_with_internals name packages final = SOME (ctx,data) /\
  ALL_DISTINCT (ctx_fn_names ctx) ==>
  EVERY param_layout_ok ctx.ctx_functions /\
  MAP (LENGTH o fn_user_param_insts) ctx.ctx_functions =
    0 :: MAP (\(label,ce,params,buf,nr,key,trans,view,ctor,ilen,ss,rt).
      LENGTH params + (if buf then 1 else 0)) packages
Proof
  strip_tac >>
  drule_all internal_segments_param_layout >> simp[] >> strip_tac >>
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
    (rewrite_tac[internal_fn_descriptors_map, LIST_REL_MAP1] >>
     irule LIST_REL_mono >> goal_assum (drule_at Any) >>
     simp[combinTheory.o_DEF, pairTheory.FORALL_PROD]) >>
  drule_all (Q.SPECL [`internal_fn_descriptors packages`, `segments`,
    `all_blocks start`, `isPREFIX "@"`] package_internal_blocks_separated_segments) >>
  strip_tac >>
  qpat_x_assum `extract_context_with_internals _ _ _ = _` mp_tac >>
  simp[extract_context_with_internals_def, GSYM all_blocks_def, mk_venom_context_def] >>
  strip_tac >> gvs[] >>
  simp[raw_entry_param_layout, order_abi_encode_param_layout,
       order_abi_encode_user_params, EVERY_MAP, MAP_MAP_o, combinTheory.o_DEF] >>
  qspecl_then [`packages`,`segments`] mp_tac package_segments_param_layout >>
  simp[combinTheory.o_DEF, SF ETA_ss]
QED

val extract_context_layout = DISCH_ALL
  (CONJUNCT1 (UNDISCH extract_context_param_layout));

fun runtime_param_layout_tac entry_no_params =
  qmatch_asmsub_abbrev_tac `extract_context_with_internals "__entry" packages final = _` >>
  `no_param_insts (state_insts start)` by
    metis_tac[entry_no_params, SND] >>
  mp_tac (Q.INST [`data` |-> `data`, `final` |-> `final`,
     `name` |-> `"__entry"`, `packages` |-> `packages`,
     `start` |-> `start`, `ctx` |-> `unit.cu_context`] extract_context_layout) >>
  simp[] >> fs[lowering_context_ok_def] >>
  simp[Abbr `packages`, unit_package_internal_labels];

Theorem lower_runtime_param_layout[local]:
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit ==>
  EVERY param_layout_ok unit.cu_context.ctx_functions
Proof
  strip_tac >>
  qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
  simp[lower_vyper_runtime_unit_mods_def] >>
  pairarg_tac >> simp[AllCaseEqs()] >> strip_tac
  >- (drule grouped_internal_run_labels >>
      simp[EVERY_MAP, package_external_group_unit_labels] >> strip_tac >>
      runtime_param_layout_tac grouped_entry_no_params) >>
  drule runtime_internal_run_labels >>
  impl_tac >-
    simp[build_selectors_fn_labels, EVERY_MAP, EVERY_MEM, FORALL_PROD,
         package_external_fn_unit_def, set_external_package_target_def,
         unit_package_internal_labels] >>
  strip_tac >>
  runtime_param_layout_tac runtime_entry_no_params
QED

Theorem lower_deploy_param_layout[local]:
  lower_vyper_deploy_unit_mods mods exps rp bc = SOME unit ==>
  EVERY param_layout_ok unit.cu_context.ctx_functions
Proof
  strip_tac >>
  qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
  simp[lower_vyper_deploy_unit_mods_def] >>
  pairarg_tac >> simp[] >>
  rename1 `classify_functions_unit mods exps = (_,_,_,ctor, _)` >>
  Cases_on `ctor` >> simp[] >> pairarg_tac >> simp[AllCaseEqs()] >> strip_tac
  >- (qpat_x_assum `run_deploy_lowering F _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
      simp[run_deploy_lowering_def] >> pairarg_tac >>
      simp[AllCaseEqs(), extract_context_with_internals_def, GSYM all_blocks_def,
        internal_fn_descriptors_def, package_internal_blocks_def] >>
      strip_tac >> gvs[install_immutable_reservation_def, mk_venom_context_def] >>
      irule (cj 1 (UNDISCH raw_entry_param_layout) |> DISCH_ALL) >>
      metis_tac[deploy_entry_no_params, SND]) >>
  drule deploy_internal_run_labels >> strip_tac >>
  qmatch_asmsub_abbrev_tac `extract_context_with_internals "__deploy" packages final = _` >>
  `unit.cu_context.ctx_functions = raw.ctx_functions` by fs[install_immutable_reservation_def] >>
  `no_param_insts (state_insts start)` by metis_tac[deploy_entry_no_params, SND] >>
  mp_tac (Q.INST [`data` |-> `data`, `final` |-> `final`,
     `name` |-> `"__deploy"`, `packages` |-> `packages`,
     `start` |-> `start`, `ctx` |-> `raw`] extract_context_layout) >>
  simp[] >> fs[lowering_context_ok_def, ctx_fn_names_def] >>
  simp[Abbr `packages`, unit_package_internal_labels]
QED

Theorem lower_vyper_unit_param_layout_ok:
  !deploy mods exps rp runtime_bc unit.
      (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
    EVERY param_layout_ok unit.cu_context.ctx_functions
Proof
  Cases >> simp[] >> metis_tac[lower_runtime_param_layout, lower_deploy_param_layout]
QED

(* Two functions a contract declares under one name in one module are one
   declaration.  linked_raw_package_origin turns a member of
   unit_internal_fns mods ++ imported_ctors mods into the FunctionDecl that
   this takes. *)
Theorem contract_namespaces_ok_function_decl_unique:
  contract_namespaces_ok deploy mods /\
  MEM (src,tops) mods /\ MEM (src,tops') mods /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  MEM (FunctionDecl vis' mut' nr' rr' name args' dflts' ret' ss') tops' ==>
  FunctionDecl vis' mut' nr' rr' name args' dflts' ret' ss' =
  FunctionDecl vis mut nr rr name args dflts ret ss
Proof
  cheat
QED

(* The package a callee's label selects in the lowered unit has the declared
   function's parameter count and return-buffer flag.  The package list is
   the one runtime_unit_ordered_run and deploy_unit_ordered_run compile. *)
Theorem lower_vyper_unit_label_package_signature:
  !deploy mods exps rp runtime_bc unit
   src mut nr rr name args dflts ret body exts ints fb cf ctors
   ce params buf nr' key trans view ctor ilen ss rt.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    contract_namespaces_ok deploy mods /\
    MEM (src,(mut,nr,rr,name,args,dflts,ret,body))
      (unit_internal_fns mods ++ imported_ctors mods) /\
    classify_functions_unit mods exps = (exts,ints,fb,cf,ctors) /\
    MEM (internal_fn_label
           (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
           (nsid_to_string (src,name)) (MAP SND args) deploy,
         ce,params,buf,nr',key,trans,view,ctor,ilen,ss,rt)
      (MAP (set_internal_package_target rp.rpol_target o
            package_internal_fn_unit mods T (K global_nonreentrant_slot) deploy
              (if deploy then imm_len_mods mods else 0))
         (if deploy then
            order_internals_unit
              (deploy_internal_order_unit cf (ints ++ ctors)) (ints ++ ctors)
          else
            order_internals_unit
              (runtime_internal_order_unit (exported_runtime_fns mods exps)
                 (main_module mods) ints) ints)) ==>
    LENGTH params = LENGTH args /\
    (buf <=>
       returns_stack_count
         (\n. MAP (FST o SND)
            (get_struct_fields (make_struct_fields_map_mods mods) n))
         ret = 0 /\ ret <> NoneT)
Proof
  cheat
QED

(* An internal function's entry block takes the return buffer when there is
   one, the declared arguments, then the return PC. *)
Theorem lower_vyper_unit_internal_entry_params:
  !deploy mods exps rp runtime_bc unit
   src mut nr rr name args dflts ret body callee.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    contract_namespaces_ok deploy mods /\
    MEM (src,(mut,nr,rr,name,args,dflts,ret,body))
      (unit_internal_fns mods ++ imported_ctors mods) /\
    MEM callee unit.cu_context.ctx_functions /\
    callee.fn_name =
      internal_fn_label
        (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
        (nsid_to_string (src,name)) (MAP SND args) deploy ==>
    MAP (\i. i.inst_opcode)
      (FILTER (\i. is_param_opcode i.inst_opcode)
        (callLayoutDefs$fn_entry_insts callee)) =
    REPLICATE
      ((if returns_stack_count
              (\n. MAP (FST o SND)
                 (get_struct_fields (make_struct_fields_map_mods mods) n))
              ret = 0 /\ ret <> NoneT
        then 1 else 0) + LENGTH args)
      PARAM ++ [RETPC_PARAM]
Proof
  cheat
QED
