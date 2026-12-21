Theory o2FmpLoweringContext
Ancestors
  fmpStageRel fmpStageOpBase fmpStageOpBaseActual fmpRestoreCheck
  o2FmpLoweringHandoffDefs o2FmpLoweringHandoffProps o2PassContract
  o1PassContract venomFnScheduleRunner venomInst venomInstProps venomState
  ptrDiscipline finite_map words irSupply list
  o2FmpSplice frameContinuationReplay contextCodegenRel codegenRel

Definition fmp_stage_o2_walk_def:
  fmp_stage_o2_walk rpolicy name observed sp out X X' <=>
    X'.ctx_entry = X.ctx_entry /\
    ?fn.
      lookup_function name X.ctx_functions = SOME fn /\
      lookup_function name X'.ctx_functions = SOME out.fpo_function /\
      fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fn out /\
      fmp_lowering_view X' fn observed
End

Definition fmp_stage_o2_ctx_def:
  fmp_stage_o2_ctx rpolicy name observed sp out =
    fmp_stage_context (o1_ctx_shape_at ShapeO2)
      (fmp_stage_o2_walk rpolicy name observed sp out)
      (\D X X' vs. fmp_stage_input D X vs)
End

Theorem fmp_stage_o2_actual_witness:
  fmp_stage_o2_ctx rpolicy name observed sp out D X X' vs vs' fmp eom /\
  lookup_function name X.ctx_functions = SOME fn ==>
  fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn /\
  observed.cu_context.ctx_entry = X.ctx_entry /\
  lookup_function name X'.ctx_functions = SOME out.fpo_function /\
  fmp_lowering_view X' fn observed /\
  (?infos. fmp_stage_lowered infos observed.cu_context
      (FST (fresh_ir_var sp)) fn out.fpo_function)
Proof
  strip_tac >>
  fs[fmp_stage_o2_ctx_def, fmp_stage_context_def, fmp_stage_o2_walk_def] >>
  `MEM fn X.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `fn.fn_fmp_signature = NONE /\ pre_fmp_syntax_ok fn` by
    (fs[fmp_stage_input_def, o1_static_inv_def, fmp_free_ctx_def, EVERY_MEM] >>
     metis_tac[]) >>
  `observed.cu_context.ctx_entry = X.ctx_entry` by fs[fmp_lowering_view_def] >>
  drule_all fmp_actual_step_witness_at >> metis_tac[]
QED

Theorem fmp_stretch_access_ceiling:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
       (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\
  ~decode_stop G tn fn s /\
  (stk = [] ==> !seed. floor = SOME seed ==>
    ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= seed) /\
  (stk <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp floor) ==>
  access_ok (fmp_memory_ceiling eom floor) G fn inst s
Proof
  strip_tac >>
  `o1_static_inv D X (fmp_src_root vs' fmp gf) /\ max_live_eom X = SOME eom` by
    (fs[fmp_stretch_root_def, fmp_stage_input_def] >> metis_tac[]) >>
  `stk1 = [] <=> stk = []` by (Cases_on `stk` >> Cases_on `stk1` >> fs[stack_gas_variant_def]) >>
  `stk1 <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk1 s.vs_fmp floor` by
    (Cases_on `stk` >> Cases_on `stk1` >> fs[] >>
     metis_tac[fmp_stack_gas_variant_floor]) >>
  mp_tac (Q.INST [`C` |-> `X`, `vs` |-> `fmp_src_root vs' fmp gf`,
                  `stk` |-> `stk1`, `s` |-> `s with vs_gas_readings := zs0`]
    fmp_static_frame_access_ceiling) >>
  impl_tac >-
    (simp[] >> rpt strip_tac >> Cases_on `stk1 = []` >>
     fs[fmp_stretch_floor_def] >> metis_tac[arithmeticTheory.NOT_LESS_EQUAL]) >>
  simp[decode_stop_gas_readings, access_ok_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def,
       contextCodegenRelTheory.memory_range_of_operands_def,
       contextCodegenRelTheory.dret_memory_read_ranges_def,
       codegenRelTheory.fixed_source_write_range_def,
       codegenRelTheory.sized_source_write_range_def, contextCodegenRelTheory.in_revert_forward_def]
QED
