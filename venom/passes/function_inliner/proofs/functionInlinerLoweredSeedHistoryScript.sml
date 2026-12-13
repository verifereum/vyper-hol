Theory functionInlinerLoweredSeedHistory
Ancestors
  runtimeDynamicPeakMemory vyperCompiler compileUnit
  vyperLoweringCorrect deployUnitProducers linkedRawUnitShape
  loweringCallBudgetHistory dretDesugarDefs
  venomInst venomState list arithmetic words

Theorem inl_lowered_units_no_dret:
  (lower_vyper_runtime_unit source_tops rpolicy = SOME unit \/
   lower_vyper_deploy_unit source_tops rpolicy runtime_bc = SOME unit \/
   lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit \/
   lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bc = SOME unit) ==>
  EVERY no_dret unit.cu_context.ctx_functions
Proof
  strip_tac >>
  `lowering_context_ok unit.cu_context` by
    metis_tac[lower_vyper_runtime_unit_context_entry,
              lower_vyper_deploy_unit_context_ok,
              lower_vyper_runtime_unit_raw_shape_mods,
              lower_vyper_deploy_unit_raw_shape_mods] >>
  simp[EVERY_MEM, no_dret_def] >> metis_tac[raw_context_no_dret]
QED

Theorem inl_lowered_completed_history_room:
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  root.bp_stack = [] /\
  root.bp_state.vs_fmp = root.bp_state.vs_initial_fmp /\
  w2n root.bp_state.vs_initial_fmp + (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254 /\
  LENGTH root.bp_state.vs_call_ctx.cc_calldata < 2 ** 64 /\
  LENGTH root.bp_state.vs_outcomes < 2 ** 64 /\
  lower_history_pairs h pair /\
  (!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==> pair a < LENGTH h) /\
  (!a. a < LENGTH h /\ lower_event_allocates (EL a h) /\
      lower_event_consumes (EL (pair a) h) ==>
    ?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post) /\
  MEM root.bp_fn ctx.ctx_functions /\ lowering_context_ok ctx ==>
  w2n q.bp_state.vs_fmp < 2 ** 254
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `w2n root.bp_state.vs_initial_fmp < 2 ** 254` by (fs[] >> decide_tac) >>
  `!fn i. MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) ==> i.inst_opcode <> DRET` by
    metis_tac[raw_context_no_dret] >>
  mp_tac lower_budget_path_completed_peak >> asm_rewrite_tac[] >>
  strip_tac >> irule LESS_EQ_LESS_TRANS >>
  qexists_tac `w2n root.bp_state.vs_initial_fmp + 2 ** 64 * 2 ** 64` >>
  asm_rewrite_tac[] >>
  irule LESS_EQ_LESS_TRANS >>
  qexists_tac `w2n root.bp_state.vs_initial_fmp + (2 ** 64 * 2 ** 64 + 2 ** 128)` >>
  asm_rewrite_tac[] >> simp[]
QED
