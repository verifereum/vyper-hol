Theory functionInlinerStaticShadowCarry
Ancestors
  o2StaticStageLift o2FunctionInlinerContract functionInlinerScopedGuard functionInlinerContract
  functionInlinerDefs o1PassContract venomState lowerDloadDefs words
  unitMemInv[qualified,ignore_grammar]

Theorem function_inliner_static_shadow_carry:
  !s D C threshold.
  o1_run_state_ok s /\ dead_wf D /\
  inliner_stage_inv_at ShapeO2 D C s /\ inliner_scoped_input_guard C /\
  inlined_allocas_fit s (function_inliner_ctx threshold C) /\
  inlined_dallocas_fit s (function_inliner_ctx threshold C) /\
  inliner_input_memory_ok C s /\
  unitMemInv$mem_inv (\ctx fn inst t.
    t.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
    (ctx_has_dalloca ctx ==> w2n t.vs_fmp < 2 ** 254))
    (function_inliner_ctx threshold C) s ==>
  static_shadow_carry C s (function_inliner_ctx threshold C) s
Proof
  cheat
QED
