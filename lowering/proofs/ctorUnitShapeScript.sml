Theory ctorUnitShape
Ancestors
  list rich_list string
  ctorGeneratorShape loweringShapeProps loweringShapeDefs vyperCompiler
  moduleLowering compileEnv context emitHelper unitShapeDefs venomInst loweringPackageInsts

Theorem deploy_label_names[local]:
  ~jump_label_ok "__deploy" /\ ~reserved_label "__deploy"
Proof
  simp[jump_label_ok_def, reserved_label_def] >>
  strip_tac >> drule compiler_label_prefix >> simp[]
QED

Theorem deploy_internal_label_separate:
  !n entry.
    internal_label_ok n /\ entry <> [] /\
    (HD entry).bb_label = "__deploy" /\
    EVERY jump_label_ok (TL (MAP (\bb. bb.bb_label) entry)) ==>
    ~compiler_label n /\ ~MEM n (MAP (\bb. bb.bb_label) entry)
Proof
  rpt gen_tac >> strip_tac >>
  `?rest. n = "internal " ++ rest` by
    (qpat_x_assum `internal_label_ok n` mp_tac >>
     REWRITE_TAC[internal_label_ok_def, IS_PREFIX_APPEND] >> metis_tac[]) >>
  conj_tac
  >- (strip_tac >> drule compiler_label_prefix >> simp[] >> gvs[]) >>
  Cases_on `entry` >> gvs[EVERY_MEM, MEM_MAP] >>
  gen_tac >> disch_tac >> conj_tac
  >- (strip_tac >> gvs[]) >>
  metis_tac[jump_label_ok_names]
QED

Theorem deploy_unit_reservation_shape[local]:
  !ctx data data' len.
    o1_source_unit_ok <|cu_context := ctx; cu_data_segment := data|> ==>
    o1_source_unit_ok
      <|cu_context := install_immutable_reservation len ctx;
        cu_data_segment := data'|>
Proof
  simp[install_immutable_reservation_def, o1_source_unit_ok_def,
       unit_shape_ok_def, entry_fn_first_def, internal_termination_ok_def]
QED

Theorem run_deploy_lowering_source_unit_ok_mode:
  !has_constructor rpolicy runtime_bytecode immutables_len constructor_args
   data_size ctor_internal_fns cenv body is_payable is_nonreentrant nkey
   use_transient unit.
    run_deploy_lowering has_constructor rpolicy runtime_bytecode immutables_len
      constructor_args data_size ctor_internal_fns cenv body is_payable
      is_nonreentrant nkey use_transient "__deploy" = SOME unit /\
    (has_constructor ==>
      cenv_static_mode_ok static cenv /\ cenv.ce_return_pc = NONE /\
      ~supported_stmts_expr_exists (expr_shape_root_mode static) body /\
      (static ==> ~EXISTS stmt_has_extend body)) /\
    (~has_constructor ==> ctor_internal_fns = []) /\
    EVERY (internal_fn_shape_mode_ok static) ctor_internal_fns /\
    EVERY (\d. internal_label_ok (FST d))
      (internal_fn_descriptors ctor_internal_fns) /\
    ALL_DISTINCT (MAP FST (internal_fn_descriptors ctor_internal_fns)) ==>
    o1_source_unit_ok unit /\
    EVERY (\inst. ~is_param_opcode inst.inst_opcode)
      (fn_insts (HD unit.cu_context.ctx_functions)) /\
    (static ==> EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
      unit.cu_context.ctx_functions)
Proof
  rpt gen_tac >> strip_tac >>
  rename1 `~supported_stmts_expr_exists (expr_shape_root_mode static) ss` >>
  `(if has_constructor then ctor_internal_fns else []) = ctor_internal_fns`
    by (Cases_on `has_constructor` >> gvs[]) >>
  `lowering_policy_ok rpolicy` by
    (qpat_x_assum `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _`
       mp_tac >> rw[run_deploy_lowering_def]) >>
  Cases_on `compile_generate_deploy has_constructor (LENGTH runtime_bytecode)
    immutables_len constructor_args data_size ctor_internal_fns cenv ss
    is_payable is_nonreentrant nkey use_transient
    (initial_compile_state "__deploy")` >>
  rename1 `_ = (u, st1)` >> Cases_on `u` >>
  drule compile_generate_deploy_shape_mode >>
  disch_then (qspec_then `static` mp_tac) >> impl_tac
  >- metis_tac[] >>
  qpat_assum `(if has_constructor then ctor_internal_fns else []) = ctor_internal_fns`
    (fn th => PURE_REWRITE_TAC [th]) >>
  strip_tac >>
  drule_all shape_state_source_certificates >> strip_tac >>
  `package_internal_blocks (internal_fn_descriptors ctor_internal_fns)
     (entry_blocks ++ FLAT segs) =
   SOME (entry_blocks,
         MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                         (SND (SND d))) (internal_fn_descriptors ctor_internal_fns)
              segs)`
    by (match_mp_tac package_internal_blocks_segments_mode >> ASM_REWRITE_TAC [] >>
        REWRITE_TAC[EVERY_MEM] >> gen_tac >> strip_tac >> BETA_TAC >>
        irule deploy_internal_label_separate >> fs[EVERY_MEM]) >>
  `static ==> EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
     (mk_raw_function "__deploy" entry_blocks ::
      MAP2 (\d seg. mk_internal_function (FST d) seg (FST (SND d))
                      (SND (SND d))) (internal_fn_descriptors ctor_internal_fns)
           segs)`
    by (strip_tac >> irule entry_unit_no_dalloca_mode >>
        qexists_tac `static` >>
        qpat_x_assum `EVERY (\bb. EVERY (\i. _ \/ _) bb.bb_instructions) entry_blocks`
          mp_tac >> asm_simp_tac bool_ss [EVERY_MEM]) >>
  qpat_x_assum `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  qpat_x_assum `all_blocks st1 = _`
    (assume_tac o REWRITE_RULE[all_blocks_def]) >>
  gs[run_deploy_lowering_def, extract_context_with_internals_def] >>
  strip_tac >> gvs[] >>
  conj_tac
  >- (irule deploy_unit_reservation_shape >> qexists_tac `[]` >>
      irule ordered_entry_unit_source_ok_mode >> simp[deploy_label_names] >>
      rpt conj_tac >> gs[] >>
      qexists_tac `static` >> simp[] >> Cases_on `static` >> simp[] >>
      drule lowering_context_fn_ptr_ok >>
      simp[install_immutable_reservation_def, mk_venom_context_def]) >>
  simp[install_immutable_reservation_def, mk_venom_context_def, EVERY_MAP] >>
  conj_tac
  >- (simp[fn_insts_def, mk_raw_function_def, EVERY_MEM,
           MEM_fn_insts_blocks_iff, PULL_EXISTS, order_abi_encode_blocks_mem] >>
      rpt strip_tac >>
      qpat_x_assum `EVERY (\bb. EVERY (\i. _ \/ _) bb.bb_instructions) entry_blocks`
        (qspec_then `bb` mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) >>
      impl_tac >- simp[] >>
      disch_then (qspec_then `inst` mp_tac o
        SIMP_RULE bool_ss [EVERY_MEM]) >>
      simp[lowered_inst_mode_ok_def, lowered_restore_ok_def] >>
      strip_tac >> fs[is_param_opcode_def]) >>
  qpat_x_assum `static ==> EVERY _ _ /\ EVERY _ _` mp_tac >>
  simp[EVERY_MEM, order_abi_encode_blocks_fn_insts_mem,
       fn_insts_def, mk_raw_function_def, MEM_fn_insts_blocks_iff,
       order_abi_encode_blocks_mem] >> rpt strip_tac >> res_tac
QED

Theorem run_deploy_lowering_source_unit_ok:
  !has_constructor rpolicy runtime_bytecode immutables_len constructor_args
   data_size ctor_internal_fns cenv body is_payable is_nonreentrant nkey
   use_transient unit.
    run_deploy_lowering has_constructor rpolicy runtime_bytecode immutables_len
      constructor_args data_size ctor_internal_fns cenv body is_payable
      is_nonreentrant nkey use_transient "__deploy" = SOME unit /\
    (has_constructor ==>
      cenv_static_ok cenv /\ cenv.ce_return_pc = NONE /\
      ~supported_stmts_expr_exists expr_shape_root body /\
      ~EXISTS stmt_has_extend body) /\
    (~has_constructor ==> ctor_internal_fns = []) /\
    EVERY internal_fn_shape_ok ctor_internal_fns /\
    EVERY (\d. internal_label_ok (FST d))
      (internal_fn_descriptors ctor_internal_fns) /\
    ALL_DISTINCT (MAP FST (internal_fn_descriptors ctor_internal_fns)) ==>
    o1_source_unit_ok unit /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> DALLOCA) (fn_insts fn))
      unit.cu_context.ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  drule_all (SIMP_RULE bool_ss
    [cenv_static_mode_ok_static, internal_fn_shape_mode_ok_static,
     expr_shape_root_mode_static]
    (Q.INST [`static` |-> `T`] run_deploy_lowering_source_unit_ok_mode)) >>
  simp[]
QED
