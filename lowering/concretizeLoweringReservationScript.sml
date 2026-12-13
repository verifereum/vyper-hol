Theory concretizeLoweringReservation
Ancestors vyperCompiler staticLayoutDefs venomCompilerTypes words list arithmetic

Theorem run_lowering_reserved_end:
  run_lowering selectors external_fns internal_fns fallback_fn rpolicy
    bucket_count fn_metadata_bytes dense_buckets entry_info entry_label =
      SOME unit /\
  ctx.ctx_global_reserved = unit.cu_context.ctx_global_reserved ==>
  global_reserved_end ctx.ctx_global_reserved 0 = SOME 0
Proof
  strip_tac >> drule run_lowering_global_reserved >>
  simp[global_reserved_end_def]
QED

Theorem run_deploy_lowering_reserved_end:
  run_deploy_lowering has_constructor rpolicy runtime_bc immutables_len
    constructor_args data_size ctor_internal_fns cenv stmts is_payable
    is_nonreentrant nkey use_transient entry_label = SOME unit /\
  ctx.ctx_global_reserved = unit.cu_context.ctx_global_reserved ==>
  global_reserved_end ctx.ctx_global_reserved 0 = SOME immutables_len
Proof
  strip_tac >> drule run_deploy_lowering_static_headroom >> strip_tac >>
  `(2 ** 254 : num) < dimword (:256)` by
    (simp[dimword_def, fcpLib.INDEX_CONV ``dimindex (:256)``] >> EVAL_TAC) >>
  `immutables_len < dimword (:256)` by decide_tac >>
  drule run_deploy_lowering_global_reserved >>
  Cases_on `immutables_len = 0` >>
  fs[global_reserved_end_def, reserved_interval_wf_def, MAX_DEF]
QED
