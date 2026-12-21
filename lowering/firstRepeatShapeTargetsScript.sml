Theory firstRepeatShapeTargets
Ancestors
  firstRepeatTargetScope loweringPackageInsts loweringShapeDefs
  loweringCallBudgetHistory runtimePeakMemoryCode
  stackPlanTypes unitShapeDefs
  vyperCompiler compileEnv venomInst list rich_list option

Triviality package_internal_blocks_cover:
  !descs blocks prefix funcs.
    package_internal_blocks descs blocks = SOME (prefix,funcs) ==>
    !bb. MEM bb blocks <=>
      MEM bb prefix \/ ?func. MEM func funcs /\ MEM bb func.fn_blocks
Proof
  Induct >- simp[package_internal_blocks_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[package_internal_blocks_def, AllCaseEqs()] >>
  strip_tac >> gvs[mk_internal_function_metadata] >>
  drule split_blocks_at_partition >> strip_tac >>
  first_x_assum drule >> simp[MEM_APPEND] >> metis_tac[mk_internal_function_metadata]
QED

Triviality extracted_context_covers_blocks:
  extract_context_with_internals entry internals st = SOME (ctx,data) ==>
  !bb. MEM bb (all_blocks st) <=>
       ?func. MEM func ctx.ctx_functions /\ MEM bb func.fn_blocks
Proof
  simp[extract_context_with_internals_def, GSYM all_blocks_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  drule package_internal_blocks_cover >>
  simp[mk_venom_context_def, MEM_MAP, RIGHT_AND_OVER_OR, EXISTS_OR_THM,
       mk_raw_function_def, order_abi_encode_blocks_mem, PULL_EXISTS]
QED

Theorem every_extracted_context_state_insts:
  extract_context_with_internals entry internals st = SOME (ctx,data) /\
  EVERY (\func. EVERY P (fn_insts func)) ctx.ctx_functions ==>
  EVERY P (state_insts st)
Proof
  strip_tac >> drule extracted_context_covers_blocks >>
  simp[EVERY_MEM, state_insts_def, MEM_FLAT, MEM_MAP] >>
  fs[EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]
QED

Theorem extracted_source_unit_full_targets:
  extract_context_with_internals entry internals st = SOME (unit.cu_context,data) /\
  o1_source_unit_ok unit /\ cs_extends b st /\
  peak_target_emit_step allowed a b ==>
  peak_emit_step allowed a b
Proof
  strip_tac >>
  `EVERY inst_shape_ok (state_insts st)` by
    (irule every_extracted_context_state_insts >> fs[o1_source_unit_ok_def,
       unit_shape_ok_def, EVERY_MEM, fn_shape_ok_def] >> metis_tac[]) >>
  irule peak_emit_step_of_full_target_coverage >> simp[] >>
  fs[peak_target_emit_step_def] >>
  imp_res_tac state_insts_cs_extends >>
  fs[EVERY_MEM] >> metis_tac[inst_shape_ok_full_targets, MEM_APPEND]
QED
