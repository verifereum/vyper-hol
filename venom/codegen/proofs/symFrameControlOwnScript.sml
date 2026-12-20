(* Unconditional control interfaces at relocated offsets and fixed own code. *)
Theory symFrameControlOwn
Ancestors
  symControlPrefixOwn symControlScratchOwn symControlReorderOwn
  symControlReplayOwn symControlJumpOwn symControlTerminalOwn
  symControlForwardPrepareOwn symControlForwardCopyExecutionOwn
  symControlForwardRunOwn symControlForwardContinuationOwn
  asmSymModeOwn asmSymBridge codegenSymRel codegenSymOwnRel
  frameRel contextCodegenRel unitShapeDefs stackPlanGen stackPlanTypes
  planExec asmSem asmSymSem venomExecSemantics venomState venomInst dfgDefs
  codegenSymO2Mode codegenSymO2Rel o2UnitShapeDefs codeJumpMap asmSymTable
  asmSymTableProps symInstPrefixOwn

Theorem sym_selected_prefix_frame_sim_marked_own_at:
  !allow_own lo own opc operands nl ps iops prepared dfg selected rops
    arranged spillbase fn r cp p env ret srest labs0 ctx cs ss initial_fmp.
  code_jump_map_ok p lo o2pc /\
  opc <> INVOKE /\
  (!op. MEM op operands /\ is_var_operand op ==>
    MEM op ps.ps_stack \/ op IN FDOM ps.ps_spilled) /\
  emit_input_plan opc operands nl ps = (iops,prepared) /\
  reorder_plan dfg selected prepared = (rops,arranged) /\
  PERM operands selected /\ LENGTH operands <= 16 /\
  LENGTH operands <= LENGTH prepared.ps_stack /\
  spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled /\
  plan_slots_bounded spillbase ps /\ residual_budget_wf_marked spillbase [] ps /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) operands /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) (iops ++ rops) /\
  dfg = dfg_build_function fn /\ ssa_form fn /\ fn_shape_ok_at sh fn /\
  MEM r cp.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  r.sr_spill_base <= ps.ps_alloc.sa_spill_base /\
  arranged.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  sym_frame_inv_own_at sh lo p env own ctx cp fn ret srest labs0 ps cs ss /\
  asm_static_wf_tbl p /\
  asm_block_at p cs.as_pc (execute_plan initial_fmp (iops ++ rops)) ==>
  ?cs' ss'.
    asm_steps lo (o2pc) p
      (LENGTH (execute_plan initial_fmp (iops ++ rops))) cs = AsmOK cs' /\
    sym_steps_mode_at sh allow_own p env own
      (LENGTH (execute_plan initial_fmp (iops ++ rops))) ss = SymOK ss' /\
    sym_frame_inv_own_at sh lo p env own ctx cp fn ret srest labs0 arranged cs' ss' /\
    cs'.as_pc = cs.as_pc + LENGTH (execute_plan initial_fmp (iops ++ rops))
Proof
  rpt gen_tac >> strip_tac >> fs[sym_frame_inv_own_at_def] >>
  `!n cs ss ss'. asm_sym_rel_own_at sh lo p env own cs ss /\
    sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo (o2pc) p n cs = AsmOK cs' /\
      asm_sym_rel_own_at sh lo p env own cs' ss'` by
    metis_tac[asm_sym_steps_mode_sim_at] >>
  drule_all (SRULE [asm_sym_rel_core_own_at]
    (Q.INST [`code_ok` |-> `\code. asm_data_env_lo_ok lo p env own /\ code = own /\
               (sh = ShapeO2 ==> sym_table_lo_ok lo p env)`,
             `dfg` |-> `dfg_build_function fn`]
      (SPEC_ALL sym_selected_prefix_frame_sim_marked_mode_conditional_at))) >>
  strip_tac >> qexistsl [`cs'`, `ss'`] >> simp[]
QED

Theorem sym_code_label_dest_reloc_at:
  code_jump_map_ok p lo o2pc /\
  MEM (AsmLabel l) p /\ FLOOKUP lo l = SOME off /\
  FLOOKUP (o2pc) off = SOME pc ==>
  sym_jump_dest p (Lab l 0) = SOME pc
Proof
  strip_tac >>
  `?i. INDEX_OF (AsmLabel l) p = SOME i` by
    metis_tac[listTheory.INDEX_OF_eq_NONE, optionTheory.option_CASES] >>
  fs[listTheory.INDEX_OF_eq_SOME, code_jump_map_ok_def, sym_jump_dest_def] >>
  first_x_assum drule_all >> gvs[]
QED

Theorem sym_jnz_frame_sim_deep_own_at:
  !allow_own own fuel cplan base.
  code_jump_map_ok p lo o2pc /\
  inst.inst_opcode = JNZ /\
  inst.inst_operands = [cond_op; Label if_nz; Label if_z] /\
  ~is_label_operand cond_op /\ inst.inst_outputs = [] /\
  MEM r cplan.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  r.sr_spill_base <= ps'.ps_alloc.sa_spill_base /\
  ps'.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  generated_plan_state_wf_marked base ps /\
  1 <= LENGTH (SND (emit_input_plan JNZ [cond_op] next_liveness ps)).ps_stack /\
  (is_var_operand cond_op ==> IS_SOME (stack_get_depth cond_op ps.ps_stack) \/
    IS_SOME (FLOOKUP ps.ps_spilled cond_op)) /\
  eval_operand cond_op vs = operand_val (frame_view fn ra vs) lo cond_op /\
  (!at. (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled) /\ operand_equiv dfg cond_op at ==>
    operand_val (frame_view fn ra vs) lo cond_op = operand_val (frame_view fn ra vs) lo at) /\
  cond_op <> dead_stack_marker /\
  (!at. operand_equiv dfg cond_op at ==> at <> dead_stack_marker) /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  FLOOKUP lo if_nz = SOME off_nz /\ off_nz < dimword(:256) /\
  FLOOKUP (o2pc) off_nz = SOME pc_nz /\
  FLOOKUP lo if_z = SOME off_z /\ off_z < dimword(:256) /\
  FLOOKUP (o2pc) off_z = SOME pc_z /\
  fn_frame_inv ctx cplan lo fn ra rest mem0 ps vs cs /\
  generate_inst_plan liveness dfg cfg fn inst next_liveness is_halting
    next_is_term bb_label ps = SOME (ops, ps') /\
  asm_block_at p cs.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  dfg = dfg_build_function fn /\ MEM fn ctx.ctx_functions /\ fn_shape_ok_at sh fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\
  asm_static_wf_tbl p /\ codegen_ready_fn fn /\ MEM inst (fn_insts fn) /\
  MEM (AsmLabel if_nz) p /\ MEM (AsmLabel if_z) p /\
  sym_frame_inv_own_at sh lo p env own ctx cplan fn ret srest labs0 ps cs ss ==>
  !vs'. step_inst fuel ctx inst vs = OK vs' ==>
    ?n cs' ss'.
      0 < n /\ n <= LENGTH p /\
      asm_steps lo (o2pc) p n cs = AsmOK cs' /\
      fn_frame_inv ctx cplan lo fn ra rest mem0 ps' vs' cs' /\
      ((vs' = jump_to if_nz vs /\ cs'.as_pc = pc_nz) \/
       (vs' = jump_to if_z vs /\ cs'.as_pc = pc_z)) /\
      sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' /\
      sym_frame_inv_own_at sh lo p env own ctx cplan fn ret srest labs0 ps' cs' ss'
Proof
  rpt gen_tac >> strip_tac >> fs[sym_frame_inv_own_at_def] >>
  `!n cs ss ss'. asm_sym_rel_own_at sh lo p env own cs ss /\
    sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo (o2pc) p n cs = AsmOK cs' /\
      asm_sym_rel_own_at sh lo p env own cs' ss'` by
    metis_tac[asm_sym_steps_mode_sim_at] >>
  `!l off pc. MEM (AsmLabel l) p /\ FLOOKUP lo l = SOME off /\
    FLOOKUP (o2pc) off = SOME pc ==>
    sym_jump_dest p (Lab l 0) = SOME pc` by
    metis_tac[sym_code_label_dest_reloc_at] >>
  qx_gen_tac `vs'` >> strip_tac >>
  drule_all (SRULE [asm_sym_rel_core_own_at]
    (Q.INST [`code_ok` |-> `\code. asm_data_env_lo_ok lo p env own /\ code = own /\
               (sh = ShapeO2 ==> sym_table_lo_ok lo p env)`,
             `dfg` |-> `dfg_build_function fn`]
      (SPEC_ALL sym_jnz_frame_sim_deep_mode_conditional_at))) >>
  strip_tac >> qexistsl [`n`, `cs'`, `ss'`] >> simp[]
QED

Theorem sym_prefix_ops_frame_sim_own_at:
  !allow_own lo own ops initial_fmp p env cp fn ret srest ps ss ctx labs0 cs r.
  code_jump_map_ok p lo o2pc /\
  prefix_wf lo (LENGTH ps.ps_stack) ops /\
  prefix_spill_wf initial_fmp lo ops ps /\
  EVERY is_prefix_op ops /\
  EVERY (\op. !l d. op <> SOPushOfst l d) ops /\
  (!off b. MEM (SOSpill off) ops /\ in_mem_range off 32 b ==>
    (r.sr_spill_base <= b /\ b < r.sr_spill_end) /\ context_spill_byte cp b) /\
  MEM r cp.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  sym_frame_inv_own_at sh lo p env own ctx cp fn ret srest labs0 ps cs ss /\
  asm_static_wf_tbl p /\ asm_block_at p cs.as_pc (execute_plan initial_fmp ops) ==>
  ?cs' ss'.
    asm_steps lo (o2pc) p
      (LENGTH (execute_plan initial_fmp ops)) cs = AsmOK cs' /\
    sym_steps_mode_at sh allow_own p env own
      (LENGTH (execute_plan initial_fmp ops)) ss = SymOK ss' /\
    sym_frame_inv_own_at sh lo p env own ctx cp fn ret srest labs0
      (apply_prefix_ops initial_fmp lo ops ps) cs' ss' /\
    cs'.as_pc = cs.as_pc + LENGTH (execute_plan initial_fmp ops)
Proof
  rpt gen_tac >> strip_tac >> fs[sym_frame_inv_own_at_def] >>
  `!n cs ss ss'. asm_sym_rel_own_at sh lo p env own cs ss /\
    sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo (o2pc) p n cs = AsmOK cs' /\
      asm_sym_rel_own_at sh lo p env own cs' ss'` by
    metis_tac[asm_sym_steps_mode_sim_at] >>
  drule_all (SRULE [asm_sym_rel_core_own_at]
    (Q.INST [`code_ok` |-> `\code. asm_data_env_lo_ok lo p env own /\ code = own /\
               (sh = ShapeO2 ==> sym_table_lo_ok lo p env)`]
      (SPEC_ALL sym_prefix_ops_frame_sim_mode_conditional_at))) >>
  strip_tac >> qexistsl [`cs'`, `ss'`] >> simp[]
QED

Theorem sym_spill_free_prefix_frame_sim_own_at:
  !allow_own lo own ops initial_fmp p env cp fn ret srest ps ss ctx labs0 cs.
  code_jump_map_ok p lo o2pc /\
  prefix_wf lo (LENGTH ps.ps_stack) ops /\
  prefix_spill_wf initial_fmp lo ops ps /\
  EVERY is_prefix_op ops /\
  EVERY (\op. !l d. op <> SOPushOfst l d) ops /\
  (!off. ~MEM (SOSpill off) ops) /\
  sym_frame_inv_own_at sh lo p env own ctx cp fn ret srest labs0 ps cs ss /\
  asm_static_wf_tbl p /\ asm_block_at p cs.as_pc (execute_plan initial_fmp ops) ==>
  ?cs' ss'.
    asm_steps lo (o2pc) p
      (LENGTH (execute_plan initial_fmp ops)) cs = AsmOK cs' /\
    sym_steps_mode_at sh allow_own p env own
      (LENGTH (execute_plan initial_fmp ops)) ss = SymOK ss' /\
    sym_frame_inv_own_at sh lo p env own ctx cp fn ret srest labs0
      (apply_prefix_ops initial_fmp lo ops ps) cs' ss' /\
    cs'.as_pc = cs.as_pc + LENGTH (execute_plan initial_fmp ops) /\
    (!b. FLOOKUP ss'.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b)
Proof
  rpt gen_tac >> strip_tac >> fs[sym_frame_inv_own_at_def] >>
  `!n cs ss ss'. asm_sym_rel_own_at sh lo p env own cs ss /\
    sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo (o2pc) p n cs = AsmOK cs' /\
      asm_sym_rel_own_at sh lo p env own cs' ss'` by
    metis_tac[asm_sym_steps_mode_sim_at] >>
  drule_all (SRULE [asm_sym_rel_core_own_at]
    (Q.INST [`code_ok` |-> `\code. asm_data_env_lo_ok lo p env own /\ code = own /\
               (sh = ShapeO2 ==> sym_table_lo_ok lo p env)`]
      (SPEC_ALL sym_spill_free_prefix_frame_sim_mode_conditional_at))) >>
  strip_tac >> qexistsl [`cs'`, `ss'`] >> simp[]
QED

Theorem sym_do_swap_shallow_frame_sim_own_at:
  !allow_own lo own cp d ps ops ps' initial_fmp p env fn ret srest ss ctx labs0 cs r.
  code_jump_map_ok p lo o2pc /\
  do_swap d ps = (ops,ps') /\ d <= 16 /\ d < LENGTH ps.ps_stack /\
  MEM r cp.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  sym_frame_inv_own_at sh lo p env own ctx cp fn ret srest labs0 ps cs ss /\
  asm_static_wf_tbl p /\ asm_block_at p cs.as_pc (execute_plan initial_fmp ops) ==>
  ?cs' ss'.
    asm_steps lo (o2pc) p (LENGTH (execute_plan initial_fmp ops)) cs = AsmOK cs' /\
    sym_steps_mode_at sh allow_own p env own (LENGTH (execute_plan initial_fmp ops)) ss = SymOK ss' /\
    sym_frame_inv_own_at sh lo p env own ctx cp fn ret srest labs0 ps' cs' ss' /\
    cs'.as_pc = cs.as_pc + LENGTH (execute_plan initial_fmp ops)
Proof
  rpt gen_tac >> strip_tac >> fs[sym_frame_inv_own_at_def] >>
  `!n cs ss ss'. asm_sym_rel_own_at sh lo p env own cs ss /\
    sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo (o2pc) p n cs = AsmOK cs' /\
      asm_sym_rel_own_at sh lo p env own cs' ss'` by
    metis_tac[asm_sym_steps_mode_sim_at] >>
  drule (SRULE [asm_sym_rel_core_own_at]
    (Q.INST [`code_ok` |-> `\code. asm_data_env_lo_ok lo p env own /\ code = own /\
               (sh = ShapeO2 ==> sym_table_lo_ok lo p env)`]
      (SPEC_ALL sym_do_swap_shallow_frame_sim_mode_conditional_at))) >>
  disch_then drule_all >> strip_tac >> qexistsl [`cs'`, `ss'`] >> simp[]
QED

Theorem sym_do_swap_pair_frame_sim_own_at:
  !allow_own lo own d f ps ops1 ps1 ops2 ps2 r cplan fn ret srest labs0 ctx cs ss initial_fmp p env.
  code_jump_map_ok p lo o2pc /\
  do_swap d ps = (ops1,ps1) /\ do_swap f ps1 = (ops2,ps2) /\
  d < LENGTH ps.ps_stack /\ f < LENGTH ps.ps_stack /\
  spill_alloc_layout_wf ps.ps_alloc ps.ps_spilled /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) (ops1 ++ ops2) /\
  MEM r cplan.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  r.sr_spill_base <= ps2.ps_alloc.sa_spill_base /\
  ps2.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  sym_frame_inv_own_at sh lo p env own ctx cplan fn ret srest labs0 ps cs ss /\
  asm_static_wf_tbl p /\
  asm_block_at p cs.as_pc (execute_plan initial_fmp (ops1 ++ ops2)) ==>
  ?cs' ss'.
    asm_steps lo (o2pc) p
      (LENGTH (execute_plan initial_fmp (ops1 ++ ops2))) cs = AsmOK cs' /\
    sym_steps_mode_at sh allow_own p env own
      (LENGTH (execute_plan initial_fmp (ops1 ++ ops2))) ss = SymOK ss' /\
    sym_frame_inv_own_at sh lo p env own ctx cplan fn ret srest labs0 ps2 cs' ss' /\
    cs'.as_pc = cs.as_pc + LENGTH (execute_plan initial_fmp (ops1 ++ ops2))
Proof
  rpt gen_tac >> strip_tac >> fs[sym_frame_inv_own_at_def] >>
  `!n cs ss ss'. asm_sym_rel_own_at sh lo p env own cs ss /\
    sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo (o2pc) p n cs = AsmOK cs' /\
      asm_sym_rel_own_at sh lo p env own cs' ss'` by
    metis_tac[asm_sym_steps_mode_sim_at] >>
  mp_tac (SRULE [asm_sym_rel_core_own_at]
    (Q.INST [`code_ok` |-> `\code. asm_data_env_lo_ok lo p env own /\ code = own /\
               (sh = ShapeO2 ==> sym_table_lo_ok lo p env)`]
      (SPEC_ALL sym_do_swap_pair_frame_sim_mode_conditional_at))) >>
  (impl_tac >- (conj_tac
    >- (rpt gen_tac >> strip_tac >>
        drule_at (Pat `asm_block_at _ _ _`)
          (SRULE [sym_frame_inv_own_at_def] sym_do_swap_shallow_frame_sim_own_at) >>
        disch_then drule_all >>
        disch_then (qspec_then `allow_own` strip_assume_tac) >> simp[]) >>
    simp[] >> metis_tac[])) >>
  strip_tac >> qexistsl [`cs'`, `ss'`] >> simp[]
QED

Theorem sym_jmp_prepare_frame_sim_own_at:
  !allow_own lo own base.
  code_jump_map_ok p lo o2pc /\
  generated_plan_state_wf_marked base ps /\
  pending_inventory_wf pending ps /\
  restore_spilled_plan pending ps = (restore_ops,prepared) /\
  reorder_plan dfg pending prepared = (reorder_ops,arranged) /\
  (!off. MEM (SORestore off) restore_ops ==> off < dimword(:256)) /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) reorder_ops /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) pending /\
  dfg = dfg_build_function fn /\ ssa_form fn /\ fn_shape_ok_at sh fn /\
  MEM r cplan.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  r.sr_spill_base <= arranged.ps_alloc.sa_spill_base /\
  arranged.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  sym_frame_inv_own_at sh lo p env own ctx cplan fn ret srest labs0 ps cs ss /\
  asm_static_wf_tbl p /\
  asm_block_at p cs.as_pc (execute_plan initial_fmp (restore_ops ++ reorder_ops)) ==>
  ?cs' ss'.
    asm_steps lo (o2pc) p
      (LENGTH (execute_plan initial_fmp (restore_ops ++ reorder_ops))) cs = AsmOK cs' /\
    sym_steps_mode_at sh allow_own p env own
      (LENGTH (execute_plan initial_fmp (restore_ops ++ reorder_ops))) ss = SymOK ss' /\
    sym_frame_inv_own_at sh lo p env own ctx cplan fn ret srest labs0 arranged cs' ss' /\
    cs'.as_pc = cs.as_pc + LENGTH (execute_plan initial_fmp (restore_ops ++ reorder_ops))
Proof
  rpt gen_tac >> strip_tac >> fs[sym_frame_inv_own_at_def] >>
  `!n cs ss ss'. asm_sym_rel_own_at sh lo p env own cs ss /\
    sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo (o2pc) p n cs = AsmOK cs' /\
      asm_sym_rel_own_at sh lo p env own cs' ss'` by
    metis_tac[asm_sym_steps_mode_sim_at] >>
  mp_tac (SRULE [asm_sym_rel_core_own_at]
    (Q.INST [`code_ok` |-> `\code. asm_data_env_lo_ok lo p env own /\ code = own /\
               (sh = ShapeO2 ==> sym_table_lo_ok lo p env)`,
             `dfg` |-> `dfg_build_function fn`]
      (SPEC_ALL sym_jmp_prepare_frame_sim_mode_conditional_at))) >>
  (impl_tac >- metis_tac[]) >>
  (impl_tac >- (rpt gen_tac >> strip_tac >>
    drule_at (Pat `asm_block_at _ _ _`)
      (SRULE [sym_frame_inv_own_at_def] sym_do_swap_pair_frame_sim_own_at) >>
    disch_then drule_all >>
    disch_then (qspec_then `allow_own` strip_assume_tac) >> simp[])) >>
  simp[] >> disch_then drule_all >> strip_tac >>
  qexistsl [`cs'`, `ss'`] >> simp[]
QED

Theorem sym_jmp_frame_sim_deep_own_at:
  !allow_own own fuel cplan base.
  code_jump_map_ok p lo o2pc /\
  inst.inst_opcode = JMP /\ inst.inst_operands = [Label target] /\ inst.inst_outputs = [] /\
  lookup_block target fn.fn_blocks = SOME target_bb /\
  target_stack = MAP Var (input_vars_from bb_label target_bb.bb_instructions
    (live_vars_at liveness target 0)) /\
  MEM r cplan.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  r.sr_spill_base <= ps'.ps_alloc.sa_spill_base /\
  ps'.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  generated_plan_state_wf_marked base ps /\
  (!off. MEM (SORestore off) (FST (restore_spilled_plan target_stack ps)) ==>
    off < dimword(:256)) /\
  LENGTH target_stack <= LENGTH (SND (restore_spilled_plan target_stack ps)).ps_stack /\
  pending_inventory_wf target_stack ps /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) target_stack /\
  (!op at. MEM op target_stack /\ (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled) /\
    operand_equiv dfg op at ==>
    operand_val (frame_view fn ra vs) lo op = operand_val (frame_view fn ra vs) lo at) /\
  FLOOKUP lo target = SOME off /\ off < dimword(:256) /\
  FLOOKUP (o2pc) off = SOME pc_t /\
  fn_frame_inv ctx cplan lo fn ra rest mem0 ps vs cs /\
  generate_inst_plan liveness dfg cfg fn inst next_liveness is_halting
    next_is_term bb_label ps = SOME (ops, ps') /\
  asm_block_at p cs.as_pc (execute_plan cplan.cp_initial_fmp ops) /\
  dfg = dfg_build_function fn /\ MEM fn ctx.ctx_functions /\ fn_shape_ok_at sh fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\
  asm_static_wf_tbl p /\ codegen_ready_fn fn /\ MEM (AsmLabel target) p /\
  sym_frame_inv_own_at sh lo p env own ctx cplan fn ret srest labs0 ps cs ss ==>
  !vs'. step_inst fuel ctx inst vs = OK vs' ==>
    ?n cs' ss'.
      0 < n /\ n <= LENGTH p /\
      asm_steps lo (o2pc) p n cs = AsmOK cs' /\
      fn_frame_inv ctx cplan lo fn ra rest mem0 ps' vs' cs' /\
      cs'.as_pc = pc_t /\ vs' = jump_to target vs /\
      sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' /\
      sym_frame_inv_own_at sh lo p env own ctx cplan fn ret srest labs0 ps' cs' ss'
Proof
  rpt gen_tac >> strip_tac >> fs[sym_frame_inv_own_at_def] >>
  `!n cs ss ss'. asm_sym_rel_own_at sh lo p env own cs ss /\
    sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo (o2pc) p n cs = AsmOK cs' /\
      asm_sym_rel_own_at sh lo p env own cs' ss'` by
    metis_tac[asm_sym_steps_mode_sim_at] >>
  `!l off pc. MEM (AsmLabel l) p /\ FLOOKUP lo l = SOME off /\
    FLOOKUP (o2pc) off = SOME pc ==>
    sym_jump_dest p (Lab l 0) = SOME pc` by
    metis_tac[sym_code_label_dest_reloc_at] >>
  qx_gen_tac `vs'` >> strip_tac >>
  rename1 `generated_plan_state_wf_marked mark_base ps` >>
  mp_tac (SRULE [asm_sym_rel_core_own_at]
    (Q.INST [`code_ok` |-> `\code. asm_data_env_lo_ok lo p env own /\ code = own /\
               (sh = ShapeO2 ==> sym_table_lo_ok lo p env)`,
             `dfg` |-> `dfg_build_function fn`]
      (Q.SPECL [`fuel`, `cplan`, `mark_base`] sym_jmp_frame_sim_deep_mode_conditional_at))) >>
  (impl_tac >- (conj_tac >- metis_tac[] >> conj_tac
    >- (map_every qx_gen_tac
          [`base0`, `pending0`, `ps0`, `rops`, `prep0`, `reops`, `arr0`, `ac`, `sy`] >>
      strip_tac >>
      `sym_frame_inv_own_at sh lo p env own ctx cplan fn ret srest labs0 ps0 ac sy` by
        simp[sym_frame_inv_own_at_def] >>
      drule_at (Pat `asm_block_at _ _ _`)
        (SRULE [sym_frame_inv_own_at_def]
          (Q.INST [`dfg` |-> `dfg_build_function fn`] (SPEC_ALL sym_jmp_prepare_frame_sim_own_at))) >>
      disch_then drule_all >>
      disch_then (qspec_then `allow_own` strip_assume_tac) >>
      fs[sym_frame_inv_own_at_def] >> metis_tac[]) >>
    gvs[sym_frame_inv_own_at_def] >> metis_tac[])) >>
  disch_then drule_all >> strip_tac >> qexistsl [`n`, `cs'`, `ss'`] >> simp[]
QED
