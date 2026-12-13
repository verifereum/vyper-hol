Theory codegenO2ReturnKinds
Ancestors symControlRetOwn fnFrameBoundaryGenRet symFnPrefixOwn venomWf codegenSymO2Mode codegenSymO2Rel o2UnitShapeDefs unitShapeDefs stackPlanTypes stackPlanGen codegenSymRel venomInst list

Theorem ret_operand_not_code_end_mode_o2:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  label_flow_mode_at ShapeO2 allow_own ctx /\
  inst.inst_opcode = RET /\ MEM (Var x) inst.inst_operands ==> (!l z. ~data_ptr_var fn l z x)
Proof
  simp[label_flow_mode_at_def, label_flow_own_ok_at_def] >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`fn`, `inst`] mp_tac) >> simp[] >>
  qexistsl [`x`, `l`, `z`] >> simp[]
QED

Theorem ret_payload_var_kind_mode_o2:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  opaque_use_ok fn /\ label_flow_mode_at ShapeO2 allow_own ctx /\
  inst.inst_opcode = RET /\ inst.inst_operands = front ++ [Var pc] /\
  MEM (Var x) front /\ Var x <> dead_stack_marker /\
  op_kind_ok_at ShapeO2 fn ret (Var x) sv ==> ?w. sv = Val w
Proof
  strip_tac >>
  drule_all_then assume_tac fnFrameBoundaryGenRetTheory.ret_payload_not_retpc >>
  `!l z. ~data_ptr_var fn l z x` by
    (irule ret_operand_not_code_end_mode_o2 >> metis_tac[MEM_APPEND]) >>
  gvs[op_kind_ok_at_def]
QED

Theorem ret_payload_var_kind_mode_levels:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  opaque_use_ok fn /\ label_flow_mode_at lvl allow_own ctx /\
  inst.inst_opcode = RET /\ inst.inst_operands = front ++ [Var pc] /\
  MEM (Var x) front /\ Var x <> dead_stack_marker /\
  op_kind_ok_at lvl fn ret (Var x) sv ==> ?w. sv = Val w
Proof
  Cases_on `lvl`
  >- (simp[] >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] ret_payload_var_kind_mode))
  >> MATCH_ACCEPT_TAC ret_payload_var_kind_mode_o2
QED

Theorem ret_payload_op_kind_mode_o2:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  opaque_use_ok fn /\ label_flow_mode_at ShapeO2 allow_own ctx /\
  label_positions_ok_at ShapeO2 inst /\ inst.inst_opcode = RET /\
  inst.inst_operands = front ++ [Var pc] /\ MEM op front /\
  op <> dead_stack_marker /\ op_kind_ok_at ShapeO2 fn ret op sv ==> ?w. sv = Val w
Proof
  strip_tac >> Cases_on `op`
  >- gvs[op_kind_ok_at_def]
  >- metis_tac[ret_payload_var_kind_mode_o2] >>
  qpat_x_assum `label_positions_ok_at _ _` mp_tac >>
  simp[label_positions_ok_at_def, Once o2_label_positions_ok_def] >>
  simp[label_positions_ok_def, EVERY_APPEND, EVERY_MEM] >>
  metis_tac[is_label_operand_def]
QED

Theorem ret_payload_op_kind_mode_levels:
  MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
  opaque_use_ok fn /\ label_flow_mode_at lvl allow_own ctx /\
  label_positions_ok_at lvl inst /\ inst.inst_opcode = RET /\
  inst.inst_operands = front ++ [Var pc] /\ MEM op front /\
  op <> dead_stack_marker /\ op_kind_ok_at lvl fn ret op sv ==> ?w. sv = Val w
Proof
  Cases_on `lvl`
  >- (simp[] >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] ret_payload_op_kind_mode))
  >> MATCH_ACCEPT_TAC ret_payload_op_kind_mode_o2
QED

Theorem ret_source_op_kinds_mode_o2:
  MEM inst (fn_insts (reachable_fn fn)) /\ codegen_ready_fn fn /\
  opaque_use_ok fn /\ retpc_shape_ok fn /\ inst_wf inst /\
  MEM fn ctx.ctx_functions /\ fn_shape_ok_at ShapeO2 fn /\
  label_flow_mode_at ShapeO2 allow_own ctx /\
  inst.inst_opcode = RET /\
  EVERY (\op. op <> dead_stack_marker) (compute_operands inst) ==>
  ?front x. compute_operands inst = front ++ [Var x] /\ retpc_var fn x /\
    (!op sv. MEM op front /\ op_kind_ok_at ShapeO2 fn ret op sv ==> ?w. sv = Val w)
Proof
  strip_tac >> drule_all_then strip_assume_tac ret_compute_operands_last_retpc >>
  `MEM inst (fn_insts fn)` by (irule reachable_fn_insts_nonphi >> simp[]) >>
  gvs[compute_operands_def, python_stack_operands_def,
      ir_specific_operand_order_def, fn_shape_ok_at_def, EVERY_MEM] >>
  `label_positions_ok_at ShapeO2 inst` by
    metis_tac[inst_shape_ok_at_def, label_positions_ok_at_def] >>
  rpt strip_tac >> `op <> dead_stack_marker` by metis_tac[] >>
  drule_all ret_payload_op_kind_mode_o2 >> simp[]
QED

Theorem ret_source_op_kinds_mode_levels:
  MEM inst (fn_insts (reachable_fn fn)) /\ codegen_ready_fn fn /\
  opaque_use_ok fn /\ retpc_shape_ok fn /\ inst_wf inst /\
  MEM fn ctx.ctx_functions /\ fn_shape_ok_at lvl fn /\
  label_flow_mode_at lvl allow_own ctx /\
  inst.inst_opcode = RET /\
  EVERY (\op. op <> dead_stack_marker) (compute_operands inst) ==>
  ?front x. compute_operands inst = front ++ [Var x] /\ retpc_var fn x /\
    (!op sv. MEM op front /\ op_kind_ok_at lvl fn ret op sv ==> ?w. sv = Val w)
Proof
  Cases_on `lvl`
  >- (simp[] >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] ret_source_op_kinds_mode))
  >> MATCH_ACCEPT_TAC ret_source_op_kinds_mode_o2
QED
