(* Relocated own-mode read-only preparation and return discharge. *)
Theory symControlRetDischargeOwn
Ancestors symFrameControlOwn symControlRetOwn symControlReplayOwn asmSymModeOwn
  asmSymBridge codegenSymRel codegenSymOwnRel fnFrameDeepRet
  symInstPrefixOwn codeJumpMap codegenSymO2Mode codegenSymO2Rel o2UnitShapeDefs
  asmSymTable[qualified,ignore_grammar] asmSymTableProps fnPlanPlaceRevertPostamble

Theorem sym_read_only_selected_prefix_frame_sim_own_at:
  !sh allow_own lo o2pc own opc inputs nl ps iops ps1 dfg rops ps2 fn ret fmp p env ctx cp srest labs0 cs ss.
  code_jump_map_ok p lo o2pc /\
  emit_input_plan opc inputs nl ps = (iops,ps1) /\
  reorder_plan dfg inputs ps1 = (rops,ps2) /\ opc <> INVOKE /\
  dfg = dfg_build_function fn /\ ssa_form fn /\ fn_shape_ok_at sh fn /\
  (!op1 off1 op2 off2.
    FLOOKUP ps.ps_spilled op1 = SOME off1 /\
    FLOOKUP ps.ps_spilled op2 = SOME off2 /\ op1 <> op2 ==>
    off1 + 32 <= off2 \/ off2 + 32 <= off1) /\
  (!off. ~MEM (SOSpill off) (iops ++ rops)) /\
  (!off. MEM (SORestore off) (iops ++ rops) ==> off < dimword(:256)) /\
  prefix_wf lo (LENGTH ps.ps_stack) (iops ++ rops) /\
  EVERY is_prefix_op (iops ++ rops) /\
  EVERY (\op. !l d. op <> SOPushOfst l d) (iops ++ rops) /\
  sym_frame_inv_own_at sh lo p env own ctx cp fn ret srest labs0 ps cs ss /\
  asmSymTable$asm_static_wf_tbl p /\ asm_block_at p cs.as_pc (execute_plan fmp (iops ++ rops)) ==>
  ?cs' ss'.
    asm_steps lo o2pc p
      (LENGTH (execute_plan fmp (iops ++ rops))) cs = AsmOK cs' /\
    sym_steps_mode_at sh allow_own p env own
      (LENGTH (execute_plan fmp (iops ++ rops))) ss = SymOK ss' /\
    sym_frame_inv_own_at sh lo p env own ctx cp fn ret srest labs0 ps2 cs' ss' /\
    cs'.as_pc = cs.as_pc + LENGTH (execute_plan fmp (iops ++ rops)) /\
    (!b. FLOOKUP ss'.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b)
Proof
  rpt gen_tac >> strip_tac >> fs[sym_frame_inv_own_at_def] >>
  `!n cs ss ss'. asm_sym_rel_own_at sh lo p env own cs ss /\
    sym_steps_mode_at sh allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo o2pc p n cs = AsmOK cs' /\
      asm_sym_rel_own_at sh lo p env own cs' ss'` by
    metis_tac[asm_sym_steps_mode_sim_at] >>
  drule_at (Pat `emit_input_plan`)
    (GEN_ALL (SRULE [asm_sym_rel_core_own_at]
      (Q.INST [`code_ok` |->
        `\code. asm_data_env_lo_ok lo p env own /\ code = own /\
          (sh = ShapeO2 ==> sym_table_lo_ok lo p env)`]
        (SPEC_ALL sym_read_only_selected_prefix_frame_sim_mode_conditional_at)))) >>
  disch_then (drule_at (Pat `reorder_plan`)) >>
  disch_then (drule_at (Pat `asm_sym_rel_own_at`)) >>
  disch_then (drule_at (Pat `sym_kinds_ok_at`)) >> simp[] >>
  disch_then (qspecl_then [`labs0`, `fmp`, `ctx`, `cs`] mp_tac) >>
  gvs[] >> (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qx_choose_then `out` (qx_choose_then `sout` strip_assume_tac)) >>
  qexistsl [`out`, `sout`] >> simp[]
QED

Theorem sym_ret_frame_sim_deep_bounded_own_at:
  !sh allow_own own fuel ctx cp lo o2pc prog liveness dfg cfg fn inst next_liveness
   is_halting next_is_term bb_label base ps vs cs ops final ra rest mem0 pc_ret
   env ret srest labs0 ss.
  code_jump_map_ok prog lo o2pc /\
  inst.inst_opcode = RET /\ MEM inst (fn_insts (reachable_fn fn)) /\
  codegen_ready_fn fn /\ opaque_use_ok fn /\ retpc_shape_ok fn /\ inst_wf inst /\
  generated_plan_state_wf_marked base ps /\ LENGTH (compute_operands inst) <= 16 /\
  LENGTH (compute_operands inst) <=
    LENGTH (SND (emit_input_plan inst.inst_opcode (compute_operands inst) next_liveness ps)).ps_stack /\
  (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
    IS_SOME (stack_get_depth op ps.ps_stack) \/ IS_SOME (FLOOKUP ps.ps_spilled op)) /\
  (!op. MEM op (compute_operands inst) ==>
    eval_operand op (frame_view fn ra vs) = operand_val (frame_view fn ra vs) lo op) /\
  (!op at. MEM op (compute_operands inst) /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at (compute_operands inst)) /\
    operand_equiv dfg op at ==>
    operand_val (frame_view fn ra vs) lo op = operand_val (frame_view fn ra vs) lo at) /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) (compute_operands inst) /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  (!off. MEM (SORestore off) ops ==> off < dimword(:256)) /\
  fn_frame_inv ctx cp lo fn ra rest mem0 ps vs cs /\
  (fn_has_retpc fn ==> FLOOKUP o2pc (w2n ra) = SOME pc_ret) /\
  generate_inst_plan liveness dfg cfg fn inst next_liveness is_halting next_is_term bb_label ps =
    SOME (ops,final) /\ final.ps_stack = [] /\
  asm_block_at prog cs.as_pc (execute_plan cp.cp_initial_fmp ops) /\
  dfg = dfg_build_function fn /\ MEM fn ctx.ctx_functions /\ fn_shape_ok_at sh fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\ asmSymTable$asm_static_wf_tbl prog /\
  sym_frame_inv_own_at sh lo prog env own ctx cp fn ret srest labs0 ps cs ss ==>
  !rv vs'. step_inst fuel ctx inst vs = IntRet rv vs' ==>
    ?n out sout.
      n <= LENGTH prog /\
      asm_steps lo o2pc prog n cs = AsmOK out /\
      out.as_pc = pc_ret /\ out.as_stack = REVERSE rv.iret_values ++ rest /\
      context_memory_rel cp vs'.vs_memory out.as_memory /\
      (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
        read_byte b out.as_memory = read_byte b mem0) /\ shared_state_rel vs' out /\
      sym_steps_mode_at sh allow_own prog env own n ss = SymOK sout /\
      asm_sym_rel_own_at sh lo prog env own out sout /\
      sout.sym_stack = MAP Val (REVERSE rv.iret_values) ++ srest /\
      (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
        FLOOKUP sout.sym_mem_labels b = FLOOKUP labs0 b) /\
      (!b. b IN FDOM sout.sym_mem_labels ==> context_spill_byte cp b)
Proof
  rpt gen_tac >> strip_tac >> fs[sym_frame_inv_own_at_def] >>
  `!n cs ss ss'. asm_sym_rel_own_at sh lo prog env own cs ss /\
    sym_steps_mode_at sh allow_own prog env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo o2pc prog n cs = AsmOK cs' /\
      asm_sym_rel_own_at sh lo prog env own cs' ss'` by
    metis_tac[asm_sym_steps_mode_sim_at] >>
  map_every qx_gen_tac [`rv`, `vs'`] >> strip_tac >>
  drule_at (Pat `generated_plan_state_wf_marked`)
    gen_ret_frame_sim_deep_exact_reloc_at >>
  disch_then (drule_at (Pat `fn_frame_inv`)) >>
  disch_then (drule_at (Pat `generate_inst_plan`)) >> simp[] >>
  disch_then (qspecl_then [`fuel`, `o2pc`, `prog`, `pc_ret`] mp_tac) >>
  disch_then (qspecl_then [`rv`, `vs'`] mp_tac) >> simp[] >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qx_choose_then `concrete` strip_assume_tac) >>
  drule asmSemTheory.asm_block_at_length >> strip_tac >>
  drule_at (Pat `generated_plan_state_wf_marked`)
    (GEN_ALL (SRULE [asm_sym_rel_core_own_at]
      (Q.INST [`code_ok` |->
        `\code. asm_data_env_lo_ok lo prog env own /\ code = own /\
          (sh = ShapeO2 ==> sym_table_lo_ok lo prog env)`]
        (SPEC_ALL sym_ret_frame_sim_deep_exact_mode_conditional_at)))) >>
  disch_then (drule_at (Pat `fn_frame_inv`)) >>
  disch_then (drule_at (Pat `generate_inst_plan`)) >>
  disch_then (drule_at (Pat `asm_sym_rel_own_at`)) >>
  disch_then (drule_at (Pat `sym_kinds_ok_at`)) >> simp[] >>
  disch_then (qspecl_then [`pc_ret`, `labs0`, `fuel`] mp_tac) >>
  disch_then (qspecl_then [`rv`, `vs'`] mp_tac) >> simp[] >>
  (impl_tac >-
    (conj_tac
     >- (rpt gen_tac >> strip_tac >>
         drule_all (SRULE [sym_frame_inv_own_at_def]
           sym_read_only_selected_prefix_frame_sim_own_at) >>
         (simp[])) >>
     asm_rewrite_tac[])) >>
  disch_then (qx_choose_then `sout` strip_assume_tac) >>
  qexistsl [`LENGTH (execute_plan cp'.cp_initial_fmp ops)`, `concrete`, `sout`] >>
  gvs[] >> Cases_on `sh` >>
  fs[asm_sym_rel_own_at_def, asm_sym_rel_own_def] >>
  (conj_tac >- (qexists_tac `m` >> simp[]) >>
   rpt strip_tac >> first_x_assum (drule_then strip_assume_tac) >> simp[])
QED

Theorem sym_ret_frame_sim_deep_own_at:
  !sh allow_own own fuel ctx cp lo o2pc prog liveness dfg cfg fn inst next_liveness
   is_halting next_is_term bb_label base ps vs cs ops final ra rest mem0 pc_ret
   env ret srest labs0 ss.
  code_jump_map_ok prog lo o2pc /\
  inst.inst_opcode = RET /\ MEM inst (fn_insts (reachable_fn fn)) /\
  codegen_ready_fn fn /\ opaque_use_ok fn /\ retpc_shape_ok fn /\ inst_wf inst /\
  generated_plan_state_wf_marked base ps /\ LENGTH (compute_operands inst) <= 16 /\
  LENGTH (compute_operands inst) <=
    LENGTH (SND (emit_input_plan inst.inst_opcode (compute_operands inst) next_liveness ps)).ps_stack /\
  (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
    IS_SOME (stack_get_depth op ps.ps_stack) \/ IS_SOME (FLOOKUP ps.ps_spilled op)) /\
  (!op. MEM op (compute_operands inst) ==>
    eval_operand op (frame_view fn ra vs) = operand_val (frame_view fn ra vs) lo op) /\
  (!op at. MEM op (compute_operands inst) /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at (compute_operands inst)) /\
    operand_equiv dfg op at ==>
    operand_val (frame_view fn ra vs) lo op = operand_val (frame_view fn ra vs) lo at) /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) (compute_operands inst) /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  (!off. MEM (SORestore off) ops ==> off < dimword(:256)) /\
  fn_frame_inv ctx cp lo fn ra rest mem0 ps vs cs /\
  (fn_has_retpc fn ==> FLOOKUP o2pc (w2n ra) = SOME pc_ret) /\
  generate_inst_plan liveness dfg cfg fn inst next_liveness is_halting next_is_term bb_label ps =
    SOME (ops,final) /\ final.ps_stack = [] /\
  asm_block_at prog cs.as_pc (execute_plan cp.cp_initial_fmp ops) /\
  dfg = dfg_build_function fn /\ MEM fn ctx.ctx_functions /\ fn_shape_ok_at sh fn /\
  (if allow_own then label_flow_own_ok_at sh ctx else sh = ShapeO1 /\ label_flow_ok ctx) /\ asmSymTable$asm_static_wf_tbl prog /\
  sym_frame_inv_own_at sh lo prog env own ctx cp fn ret srest labs0 ps cs ss ==>
  !rv vs'. step_inst fuel ctx inst vs = IntRet rv vs' ==>
    ?n out sout.
      asm_steps lo o2pc prog n cs = AsmOK out /\
      out.as_pc = pc_ret /\ out.as_stack = REVERSE rv.iret_values ++ rest /\
      context_memory_rel cp vs'.vs_memory out.as_memory /\
      (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
        read_byte b out.as_memory = read_byte b mem0) /\ shared_state_rel vs' out /\
      sym_steps_mode_at sh allow_own prog env own n ss = SymOK sout /\
      asm_sym_rel_own_at sh lo prog env own out sout /\
      sout.sym_stack = MAP Val (REVERSE rv.iret_values) ++ srest /\
      (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
        FLOOKUP sout.sym_mem_labels b = FLOOKUP labs0 b) /\
      (!b. b IN FDOM sout.sym_mem_labels ==> context_spill_byte cp b)
Proof
  rpt gen_tac >>
  disch_then (assume_tac o MATCH_MP (SPEC_ALL sym_ret_frame_sim_deep_bounded_own_at)) >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (drule_then (qx_choosel_then [`n`, `out`, `sout`]
    (map_every assume_tac o CONJUNCTS))) >>
  qexistsl [`n`, `out`, `sout`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem sym_ret_frame_sim_deep_bounded_own:
  !allow_own own fuel ctx cp lo prog liveness dfg cfg fn inst next_liveness
   is_halting next_is_term bb_label base ps vs cs ops final ra rest mem0 pc_ret
   env ret srest labs0 ss.
  code_labels_agree prog lo /\
  inst.inst_opcode = RET /\ MEM inst (fn_insts (reachable_fn fn)) /\
  codegen_ready_fn fn /\ opaque_use_ok fn /\ retpc_shape_ok fn /\ inst_wf inst /\
  generated_plan_state_wf_marked base ps /\ LENGTH (compute_operands inst) <= 16 /\
  LENGTH (compute_operands inst) <=
    LENGTH (SND (emit_input_plan inst.inst_opcode (compute_operands inst) next_liveness ps)).ps_stack /\
  (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
    IS_SOME (stack_get_depth op ps.ps_stack) \/ IS_SOME (FLOOKUP ps.ps_spilled op)) /\
  (!op. MEM op (compute_operands inst) ==>
    eval_operand op (frame_view fn ra vs) = operand_val (frame_view fn ra vs) lo op) /\
  (!op at. MEM op (compute_operands inst) /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at (compute_operands inst)) /\
    operand_equiv dfg op at ==>
    operand_val (frame_view fn ra vs) lo op = operand_val (frame_view fn ra vs) lo at) /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) (compute_operands inst) /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  (!off. MEM (SORestore off) ops ==> off < dimword(:256)) /\
  fn_frame_inv ctx cp lo fn ra rest mem0 ps vs cs /\
  (fn_has_retpc fn ==> FLOOKUP (build_offset_to_pc prog) (w2n ra) = SOME pc_ret) /\
  generate_inst_plan liveness dfg cfg fn inst next_liveness is_halting next_is_term bb_label ps =
    SOME (ops,final) /\ final.ps_stack = [] /\
  asm_block_at prog cs.as_pc (execute_plan cp.cp_initial_fmp ops) /\
  dfg = dfg_build_function fn /\ MEM fn ctx.ctx_functions /\ fn_shape_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\ asm_static_wf prog /\
  sym_frame_inv_own lo prog env own ctx cp fn ret srest labs0 ps cs ss ==>
  !rv vs'. step_inst fuel ctx inst vs = IntRet rv vs' ==>
    ?n out sout.
      n <= LENGTH prog /\
      asm_steps lo (build_offset_to_pc prog) prog n cs = AsmOK out /\
      out.as_pc = pc_ret /\ out.as_stack = REVERSE rv.iret_values ++ rest /\
      context_memory_rel cp vs'.vs_memory out.as_memory /\
      (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
        read_byte b out.as_memory = read_byte b mem0) /\ shared_state_rel vs' out /\
      sym_steps_mode allow_own prog env own n ss = SymOK sout /\
      asm_sym_rel_own lo prog env own out sout /\
      sout.sym_stack = MAP Val (REVERSE rv.iret_values) ++ srest /\
      (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
        FLOOKUP sout.sym_mem_labels b = FLOOKUP labs0 b) /\
      (!b. b IN FDOM sout.sym_mem_labels ==> context_spill_byte cp b)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `code_jump_map_ok prog lo (build_offset_to_pc prog)` by
    (irule code_jump_map_ok_at_static_wf >> fs[code_labels_agree_def]) >>
  `asmSymTable$asm_static_wf_tbl prog` by (drule asm_static_wf_tbl_of_wf >> simp[]) >>
  rename1 `fn_frame_inv ctx cplan lo _ _ _ _ _ _ _` >>
  rename1 `generated_plan_state_wf_marked sb ps` >>
  qspecl_then [`ShapeO1`, `allow_own`, `own`, `fuel`, `ctx`, `cplan`, `lo`,
    `build_offset_to_pc prog`, `prog`, `liveness`, `dfg`, `cfg`, `fn`, `inst`,
    `next_liveness`, `is_halting`, `next_is_term`, `bb_label`, `sb`, `ps`, `vs`, `cs`,
    `ops`, `final`, `ra`, `rest`, `mem0`, `pc_ret`, `env`, `ret`, `srest`, `labs0`,
    `ss`] mp_tac sym_ret_frame_sim_deep_bounded_own_at >>
  asm_rewrite_tac[GSYM sym_frame_inv_own_o1_def, sym_steps_mode_at_o1, fn_shape_ok_at_o1,
    label_flow_own_ok_at_o1, asm_sym_rel_own_at_o1] >>
  simp[]
QED

Theorem sym_ret_frame_sim_deep_own:
  !allow_own own fuel ctx cp lo prog liveness dfg cfg fn inst next_liveness
   is_halting next_is_term bb_label base ps vs cs ops final ra rest mem0 pc_ret
   env ret srest labs0 ss.
  code_labels_agree prog lo /\
  inst.inst_opcode = RET /\ MEM inst (fn_insts (reachable_fn fn)) /\
  codegen_ready_fn fn /\ opaque_use_ok fn /\ retpc_shape_ok fn /\ inst_wf inst /\
  generated_plan_state_wf_marked base ps /\ LENGTH (compute_operands inst) <= 16 /\
  LENGTH (compute_operands inst) <=
    LENGTH (SND (emit_input_plan inst.inst_opcode (compute_operands inst) next_liveness ps)).ps_stack /\
  (!op. MEM op (compute_operands inst) /\ is_var_operand op ==>
    IS_SOME (stack_get_depth op ps.ps_stack) \/ IS_SOME (FLOOKUP ps.ps_spilled op)) /\
  (!op. MEM op (compute_operands inst) ==>
    eval_operand op (frame_view fn ra vs) = operand_val (frame_view fn ra vs) lo op) /\
  (!op at. MEM op (compute_operands inst) /\
    (MEM at ps.ps_stack \/ at IN FDOM ps.ps_spilled \/ MEM at (compute_operands inst)) /\
    operand_equiv dfg op at ==>
    operand_val (frame_view fn ra vs) lo op = operand_val (frame_view fn ra vs) lo at) /\
  EVERY (\op. op <> dead_stack_marker /\
    !at. operand_equiv dfg op at ==> at <> dead_stack_marker) (compute_operands inst) /\
  EVERY (\s. case s of SOSpill off => off < dimword(:256)
    | SORestore off => off < dimword(:256) | _ => T) ops /\
  (!off. MEM (SORestore off) ops ==> off < dimword(:256)) /\
  fn_frame_inv ctx cp lo fn ra rest mem0 ps vs cs /\
  (fn_has_retpc fn ==> FLOOKUP (build_offset_to_pc prog) (w2n ra) = SOME pc_ret) /\
  generate_inst_plan liveness dfg cfg fn inst next_liveness is_halting next_is_term bb_label ps =
    SOME (ops,final) /\ final.ps_stack = [] /\
  asm_block_at prog cs.as_pc (execute_plan cp.cp_initial_fmp ops) /\
  dfg = dfg_build_function fn /\ MEM fn ctx.ctx_functions /\ fn_shape_ok fn /\
  (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\ asm_static_wf prog /\
  sym_frame_inv_own lo prog env own ctx cp fn ret srest labs0 ps cs ss ==>
  !rv vs'. step_inst fuel ctx inst vs = IntRet rv vs' ==>
    ?n out sout.
      asm_steps lo (build_offset_to_pc prog) prog n cs = AsmOK out /\
      out.as_pc = pc_ret /\ out.as_stack = REVERSE rv.iret_values ++ rest /\
      context_memory_rel cp vs'.vs_memory out.as_memory /\
      (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
        read_byte b out.as_memory = read_byte b mem0) /\ shared_state_rel vs' out /\
      sym_steps_mode allow_own prog env own n ss = SymOK sout /\
      asm_sym_rel_own lo prog env own out sout /\
      sout.sym_stack = MAP Val (REVERSE rv.iret_values) ++ srest /\
      (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
        FLOOKUP sout.sym_mem_labels b = FLOOKUP labs0 b) /\
      (!b. b IN FDOM sout.sym_mem_labels ==> context_spill_byte cp b)
Proof
  rpt gen_tac >>
  disch_then (assume_tac o MATCH_MP (SPEC_ALL sym_ret_frame_sim_deep_bounded_own)) >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (drule_then (qx_choosel_then [`n`, `out`, `sout`]
    (map_every assume_tac o CONJUNCTS))) >>
  qexistsl [`n`, `out`, `sout`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED
