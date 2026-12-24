Theory o2InlinerSeedMarginTrial
Ancestors
  arithmetic words venomState venomLayout staticLayoutDefs o1PassContract
  vyperCompiler lowerDloadDefs o2CompileEntry functionInlinerContract

Theorem o2_inliner_scoped_initial_fmp_margin:
  global_reserved_end unit.cu_context.ctx_global_reserved 0 = SOME reserved /\
  budget = reserved + unit_alloca_budget unit.cu_context +
    32 * ctx_dload_count unit.cu_context /\
  budget + 2 ** 128 < 2 ** 254 /\
  seed + 2 ** 128 < 2 ** 254 /\
  o2_fmp_room_check o2_dynamic_fmp_reserve
    (unit_alloca_budget (reachable_ctx C)) C /\
  global_reserved_end C.ctx_global_reserved 0 = SOME output_reserved /\
  output_budget = output_reserved + unit_alloca_budget (reachable_ctx C) +
    32 * ctx_dload_count C /\
  raw_variant (n2w (MAX seed (MAX budget output_budget))) vs entry ==>
  w2n vs.vs_initial_fmp + 2 ** 64 * 2 ** 64 < 2 ** 254
Proof
  strip_tac >>
  `output_budget + 2 ** 128 < 2 ** 254` by
    (fs[o2_fmp_room_check_def, o2_dynamic_fmp_reserve_def] >> decide_tac) >>
  `MAX seed (MAX budget output_budget) + 2 ** 128 < 2 ** 254` by
    (Cases_on `budget <= output_budget` >>
     Cases_on `seed <= budget` >> Cases_on `seed <= output_budget` >>
     fs[MAX_DEF] >> decide_tac) >>
  `MAX seed (MAX budget output_budget) < dimword (:256)` by
    (fs[dimword_def, dimindex_256] >> decide_tac) >>
  `vs.vs_initial_fmp = n2w (MAX seed (MAX budget output_budget))` by
    fs[raw_variant_def, gas_variant_def, venom_state_component_equality] >>
  gvs[w2n_n2w, LESS_MOD]
QED
