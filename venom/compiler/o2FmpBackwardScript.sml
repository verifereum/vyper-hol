Theory o2FmpBackward
Ancestors
  o2FmpLoweringHandoffDefs o2PassContract o1PassContract o2UnitShapeDefs
  o2FmpBlockEntry fmpStageCoverBack fmpStageCoverBackKeptOps fmpStageCoverBackParam
  fmpStageTermSimJump fmpStageRunnerFacts simplifyCfgSimTools
  fmpStageFocus fmpStageRel fmpRestoreEraseProps fmpRestoreCheck
  ptrDiscipline ptrSafeRun contextActiveInstProps contextCodegenRel unitTransformDefs
  passSimulationDefs venomExecSemantics venomWf words
  venomInst venomState finite_map list

Theorem fmp_stretch_source_context[local]:
  fmp_stretch_root D X X' vs' fmp eom gr /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s ==>
  o1_ctx_shape_at ShapeO2 X /\ (fmp_src_root vs' fmp gs).vs_vars = FEMPTY /\
  ~(fmp_src_root vs' fmp gs).vs_halted /\ fn_defs_reach_uses fn /\ fn_phis_cover_preds fn
Proof
  strip_tac >>
  `o1_ctx_shape_at ShapeO2 X /\ (fmp_src_root vs' fmp gs).vs_vars = FEMPTY /\
    ~(fmp_src_root vs' fmp gs).vs_halted /\
    fmp_stage_input D X (fmp_src_root vs' fmp gr)` by
    fs[fmp_stretch_root_def, o1_initial_state_ok_def, fmp_src_root_def] >>
  drule frame_reachable_functions_member >> strip_tac >>
  fs[fmp_stage_input_def, EVERY_MEM]
QED

Theorem fmp_stretch_src_defined:
  fmp_stretch_root D X X' vs' fmp eom gr /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands ==>
  IS_SOME (lookup_var v s)
Proof
  strip_tac >>
  drule_all fmp_stretch_source_context >> strip_tac >>
  irule fmp_frame_src_defined >> metis_tac[]
QED

Theorem fmp_stretch_back_kept_nonparam:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable F (fmp_src_root vs' fmp gf) X stk1 PG G tn
       fn inst (s with vs_gas_readings := zs0)) /\
  active_inst fn inst s /\ ~s.vs_halted /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI; PARAM; SETFMP] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo restored fn fn' PG G tn s t fl /\
  terminates (step_inst k' X' inst t) ==>
  terminates (step_inst k X inst s)
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inst.inst_opcode <> PHI` by fs[MEM] >>
  `!v. MEM (Var v) inst.inst_operands ==> IS_SOME (lookup_var v s)` by
    (rpt strip_tac >> drule_all fmp_stretch_src_defined >> simp[]) >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  `s.vs_labels = t.vs_labels /\ ~t.vs_halted` by fs[fmp_frame_rel_at_def] >>
  Cases_on `inst.inst_opcode = DJMP`
  >- ((Q.SUBGOAL_THEN `MEM inst.inst_opcode [JMP; JNZ; DJMP]` assume_tac >- simp[]) >>
      `!op x. MEM op inst.inst_operands /\ eval_operand op s = SOME x ==>
              eval_operand op t = SOME x` by
        (rpt strip_tac >> drule_all fmp_stretch_jump_operands >> simp[]) >>
      `!op x. MEM op inst.inst_operands /\ eval_operand op t = SOME x ==>
              eval_operand op s = SOME x` by
        (rpt strip_tac >>
         `IS_SOME (eval_operand op s)` by metis_tac[kept_operand_defined, optionTheory.IS_SOME_DEF] >>
         Cases_on `eval_operand op s` >> fs[] >>
         metis_tac[optionTheory.SOME_11]) >>
      mp_tac (Q.INST [`s` |-> `t`, `t` |-> `s`, `C` |-> `X'`, `C'` |-> `X`,
        `k` |-> `k'`, `r` |-> `step_inst k' X' inst t`] jump_success_transport) >>
      (impl_tac >- simp[]) >>
      disch_then (qx_choose_then `lbl` strip_assume_tac) >> simp[terminates_def]) >>
  drule frame_reachable_functions_member >> strip_tac >>
  `fn_inst_wf fn` by
    (fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
     res_tac >> gvs[o1_fn_shape_at_def]) >>
  `fmp_stage_input D X (fmp_src_root vs' fmp gf)` by fs[fmp_stretch_root_def] >>
  `pre_fmp_syntax_ok fn` by fs[fmp_stage_input_def, o1_static_inv_def, fmp_free_ctx_def, EVERY_MEM] >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `inst_wf inst` by metis_tac[active_inst_wf] >>
  `pre_fmp_opcode inst.inst_opcode` by
    (drule_all pre_fmp_syntax_ok_opcode >> fs[MEM]) >>
  irule fmp_frame_back_kept_nonparam_point >> fs[MEM] >>
  qexistsl_tac [`X'`, `k'`, `t`] >> simp[]
QED

Theorem fmp_stretch_back_param:
  fmp_stretch_entry D X vr vs' fmp eom sm elo stk PG0 G0 tn0 p fl fn fn' ei se te /\
  s.vs_params = se.vs_params /\ active_inst fn inst s /\ inst.inst_opcode = PARAM /\
  fmp_stage_lowered infos ctx runner fn fn' ==>
  terminates (step_inst k X inst s)
Proof
  strip_tac >>
  `LENGTH (fn_user_param_insts fn) <= LENGTH s.vs_params` by fs[fmp_stretch_entry_def] >>
  irule fmp_frame_back_param >> metis_tac[active_inst_mem_fn_insts]
QED

Theorem fmp_stretch_back_fmp_ops:
  fmp_stretch_root D X X' vs' fmp eom gr /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  active_inst fn inst s /\ MEM inst.inst_opcode [DALLOCA; RETPC_PARAM] ==>
  terminates (step_inst k X inst s)
Proof
  strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `fn_inst_wf fn /\ fn_shape_ok_at ShapeO2 fn` by
    (fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
     res_tac >> gvs[o1_fn_shape_at_def]) >>
  `inst_wf inst` by metis_tac[active_inst_wf] >>
  `inst_shape_ok_at ShapeO2 inst` by
    (fs[fn_shape_ok_at_def, EVERY_MEM] >> metis_tac[active_inst_mem_fn_insts]) >>
  irule (Q.INST [`shape` |-> `ShapeO2`] fmp_ops_step_terminates_at) >>
  simp[] >> rpt strip_tac >> `inst.inst_opcode <> PHI` by fs[MEM] >>
  drule_all fmp_stretch_src_defined >> simp[]
QED

Theorem fmp_stretch_back_block_entry:
  fmp_stretch_root D X X' vs' fmp eom gr /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn fn bi sb /\
  active_inst fn bi sb /\ MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst k X bi sb = OK (jump_to lbl sb) /\
  MEM lbl (MAP (\bb. bb.bb_label) fn.fn_blocks) ==>
  ?s1 inst. enters_block fn (jump_to lbl sb) s1 /\ active_inst fn inst s1
Proof
  strip_tac >>
  drule_all fmp_stretch_source_context >> strip_tac >>
  drule_all fmp_frame_src_entry >> strip_tac >>
  drule_all fmp_frame_back_block_entry >> simp[]
QED

Theorem fmp_stretch_back_setfmp:
  fmp_stretch_root D X X' vs' fmp eom gr /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  active_inst fn inst s /\ inst.inst_opcode = SETFMP ==>
  terminates (step_inst k X inst s)
Proof
  strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `fmp_stage_input D X (fmp_src_root vs' fmp gr)` by fs[fmp_stretch_root_def] >>
  `pre_fmp_syntax_ok fn` by fs[fmp_stage_input_def, o1_static_inv_def, fmp_free_ctx_def, EVERY_MEM] >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `inst.inst_opcode <> PHI` by simp[] >>
  `!v. MEM (Var v) inst.inst_operands ==> IS_SOME (lookup_var v s)` by
    (rpt strip_tac >> drule_all fmp_stretch_src_defined >> simp[]) >>
  drule_all fmp_frame_back_setfmp >> simp[]
QED

Theorem fmp_stretch_invoke_not_entry:
  fmp_stretch_root D X X' vs' fmp eom gr /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  active_inst fn inst s /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,ops) /\
  lookup_function nm X.ctx_functions = SOME callee ==>
  X.ctx_entry <> SOME nm
Proof
  strip_tac >>
  `fmp_stage_input D X (fmp_src_root vs' fmp gr)` by fs[fmp_stretch_root_def] >>
  fs[fmp_stage_input_def] >> drule_all fmp_invoke_not_entry >> simp[]
QED

Theorem fmp_stretch_back_forward:
  fmp_stretch_root D X X' vs' fmp eom gr /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx j ==>
  ?reason u. exec_block k X bb s = Abort reason u
Proof
  strip_tac >> drule_all fmp_stretch_source_context >> strip_tac >>
  drule_all fmp_frame_forward_abort >> simp[]
QED
