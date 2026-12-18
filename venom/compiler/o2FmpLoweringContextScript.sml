Theory o2FmpLoweringContext
Ancestors
  fmpStageRel fmpStageOpBase fmpStageOpBaseActual fmpRestoreCheck
  o2FmpLoweringHandoffDefs o2FmpLoweringHandoffProps o2PassContract
  o1PassContract venomFnScheduleRunner venomInst venomInstProps venomState
  ptrDiscipline finite_map words irSupply list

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

Theorem fmp_stage_o2_ctx_from_root:
  fmp_stretch_root D X X' vs' fmp eom /\
  lookup_function name X.ctx_functions = SOME fn /\
  lookup_function name X'.ctx_functions = SOME out.fpo_function /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fn out /\
  fmp_lowering_view X' fn observed ==>
  fmp_stage_o2_ctx rpolicy name observed sp out D X X'
    (fmp_src_root vs' fmp vs'.vs_gas_readings) vs' fmp eom
Proof
  strip_tac >> fs[fmp_stretch_root_def] >>
  qpat_assum `!gs. fmp_stage_input _ _ _`
    (qspec_then `vs'.vs_gas_readings` assume_tac) >>
  simp[fmp_stage_o2_ctx_def, fmp_stage_context_def, fmp_stage_o2_walk_def,
       fmp_src_root_def] >>
  conj_tac >- simp[venom_state_component_equality] >>
  fs[fmp_src_root_def]
QED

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
  fmp_stretch_root D X X' vs' fmp eom /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  ~decode_stop G tn fn s /\
  (stk = [] ==> !seed. floor = SOME seed ==>
    ?ending. FLOOKUP fn.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= seed) /\
  (stk <> [] ==> fmp_stretch_floor sm (w2n fmp) lo eom stk s.vs_fmp floor) ==>
  access_ok (fmp_memory_ceiling eom floor) G fn inst s
Proof
  strip_tac >>
  `o1_static_inv D X (fmp_src_root vs' fmp gs) /\ max_live_eom X = SOME eom` by
    (fs[fmp_stretch_root_def, fmp_stage_input_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`C` |-> `X`, `vs` |-> `fmp_src_root vs' fmp gs`]
    fmp_static_frame_access_ceiling) >>
  impl_tac >-
    (simp[] >> rpt strip_tac >> Cases_on `stk = []` >>
     fs[fmp_stretch_floor_def] >> metis_tac[arithmeticTheory.NOT_LESS_EQUAL]) >>
  simp[]
QED
