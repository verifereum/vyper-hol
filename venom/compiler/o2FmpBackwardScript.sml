Theory o2FmpBackward
Ancestors
  o2FmpLoweringHandoffDefs o2PassContract o1PassContract o2UnitShapeDefs
  fmpStageCoverBack ptrDiscipline ptrSafeRun unitTransformDefs
  venomInst venomState finite_map list

Theorem fmp_stretch_src_defined:
  fmp_stretch_root D X X' vs' fmp eom /\
  frame_reachable (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands ==>
  IS_SOME (lookup_var v s)
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 X /\ (fmp_src_root vs' fmp gs).vs_vars = FEMPTY /\
    ~(fmp_src_root vs' fmp gs).vs_halted /\
    fmp_stage_input D X (fmp_src_root vs' fmp gs)` by
    fs[fmp_stretch_root_def, o1_initial_state_ok_def, fmp_src_root_def] >>
  drule frame_reachable_functions_member >> strip_tac >>
  `fn_defs_reach_uses fn` by fs[fmp_stage_input_def, EVERY_MEM] >>
  irule fmp_frame_src_defined >> metis_tac[]
QED
