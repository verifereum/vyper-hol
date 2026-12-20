Theory midRu45Scope
Ancestors
  o2MiddleStretchDefs ctxLookupAgree ctxLookupAgreeHelpers o1PassContract
  o1LowerDloadStackFunctions o1ScheduleDecompHelpers venomFnScheduleRunner fcgDefs fcgAnalysisProps venomInst venomWf
  gasEvents contextCodegenRel list pair

Theorem stretch_scope_agree:
  lookup_function g (stretch_ctx C form p g).ctx_functions = SOME (form p g) /\
  lookup_function g (stretch_ctx C form q g).ctx_functions = SOME (form q g) /\
  callee_first names (MAP (form 56) (ctx_fn_names C)) ==>
  ctx_agree (\h. list_precedes h g names)
    (stretch_ctx C form p g) (stretch_ctx C form q g)
Proof
  strip_tac >>
  `(form p g).fn_name = g /\ (form q g).fn_name = g` by metis_tac[lookup_function_selected_name] >>
  simp[ctx_agree_def] >> rpt strip_tac >>
  `h <> g` by metis_tac[ld_list_precedes_irrefl]
  >- (simp[stretch_ctx_def,ctx_with_fn_def] >> metis_tac[replace_fn_lookup_other]) >>
  `lookup_function h (all_at C form 56).ctx_functions = SOME fn` by
    (fs[stretch_ctx_def,ctx_with_fn_def] >> metis_tac[replace_fn_lookup_other]) >>
  `fn.fn_name = h /\ MEM fn (MAP (form 56) (ctx_fn_names C))` by
    (drule lookup_function_MEM >> imp_res_tac lookup_function_selected_name >>
     fs[all_at_def,ctx_fn_names_def,MAP_MAP_o,combinTheory.o_DEF]) >>
  simp[fn_calls_within_def,EVERY_MEM,inst_calls_within_def] >> rpt strip_tac >>
  `MEM h' (fn_invoke_targets fn)` by
    (simp[fn_invoke_targets_def,fcg_scan_function_def] >> metis_tac[ld_invoke_target_member]) >>
  metis_tac[callee_first_def,ld_list_precedes_trans]
QED

Theorem gas_events_closed_scope:
  (!fuel C owner i s. !R.
    (i.inst_opcode = GAS ==> R owner) /\ inst_calls_within R i /\ ctx_agree R C C ==>
    EVERY (\e. R (FST e)) (gas_events_step fuel C owner i s)) /\
  (!fuel C owner bb s. !R.
    R owner /\ EVERY (inst_calls_within R) bb.bb_instructions /\ ctx_agree R C C ==>
    EVERY (\e. R (FST e)) (gas_events_block fuel C owner bb s)) /\
  (!fuel C fn s. !R.
    R fn.fn_name /\ fn_calls_within R fn /\ ctx_agree R C C ==>
    EVERY (\e. R (FST e)) (gas_events_blocks fuel C fn s))
Proof
  ho_match_mp_tac gas_events_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "run"
QED

Resume gas_events_closed_scope[step]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `i.inst_opcode = GAS` >> simp[gas_events_step_def] >>
  Cases_on `i.inst_opcode = INVOKE` >> simp[] >>
  Cases_on `decode_invoke i` >> simp[] >> PairCases_on `x` >> simp[] >>
  Cases_on `lookup_function x0 C.ctx_functions` >> simp[] >>
  Cases_on `eval_operands x1 s` >> simp[] >>
  rename1 `lookup_function x0 C.ctx_functions = SOME callee` >>
  Cases_on `setup_callee callee x' s` >> simp[] >>
  `R x0` by fs[inst_calls_within_def] >>
  `R callee.fn_name /\ fn_calls_within R callee` by
    metis_tac[lookup_function_selected_name,ctx_agree_def] >>
  metis_tac[]
QED

Resume gas_events_closed_scope[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  once_rewrite_tac[gas_events_block_def] >>
  Cases_on `get_instruction bb s.vs_inst_idx` >> simp[] >>
  `inst_calls_within R x` by metis_tac[EVERY_get_instruction] >>
  conj_tac >- metis_tac[] >>
  Cases_on `step_inst fuel C x s` >> simp[] >> Cases_on `is_terminator x.inst_opcode` >> simp[] >> metis_tac[]
QED

Resume gas_events_closed_scope[run]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  once_rewrite_tac[gas_events_blocks_def] >> Cases_on `fuel` >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  `EVERY (inst_calls_within R) x.bb_instructions` by metis_tac[fn_calls_within_def,EVERY_fn_lookup_block] >>
  Cases_on `eval_phis s x.bb_instructions` >> simp[] >>
  Cases_on `run_block_non_phis n C x (v with vs_inst_idx := phi_prefix_length x.bb_instructions)` >> simp[] >> rename1 `run_block_non_phis _ _ _ _ = OK u` >> Cases_on `u.vs_halted` >> simp[] >> metis_tac[]
QED
Finalise gas_events_closed_scope
