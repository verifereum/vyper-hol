Theory o2UnitShapeDefs
Ancestors
  unitShapeDefs venomInst stackPlanTypes stackPlanGen contextCodegenRel
  venomCompilerTypes fmpRestoreCheck list

Datatype:
  shape_level = ShapeO1 | ShapeO2
End

(* What O2 adds to label_positions_ok: a DJMP's listed targets; OFFSET of a
   data section (the sparse selector) or of code_end (AlgebraicOptimization
   folding LowerDload's ADD), with any delta, since the width of label plus
   delta is checked at assembly; CODECOPY from a data section (the literal
   pool); and LowerDload's ADD in either operand order. *)
Definition o2_label_positions_ok_def:
  o2_label_positions_ok inst <=>
    case (inst.inst_opcode, inst.inst_operands) of
      (DJMP, sel :: ls) =>
        ~is_label_operand sel /\ ls <> [] /\ EVERY is_label_operand ls
    | (DJMP, _) => F
    | (OFFSET, [Lit d; Label l]) => l = "code_end" \/ ~reserved_label l
    | (OFFSET, _) => F
    | (CODECOPY, [dst; Label l; sz]) =>
        (l = "runtime_begin" \/ ~reserved_label l) /\
        ~is_label_operand dst /\ ~is_label_operand sz
    | (ADD, [Label l; op]) => l = "code_end" /\ ~is_label_operand op
    | _ => label_positions_ok inst
End

Definition inst_shape_ok_at_def:
  inst_shape_ok_at ShapeO1 inst = inst_shape_ok inst /\
  inst_shape_ok_at ShapeO2 inst =
    ((is_read0_opcode inst.inst_opcode ==> inst.inst_operands = []) /\
     (inst.inst_opcode = PHI ==>
        2 <= LENGTH (phi_pairs inst.inst_operands) /\
        ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands))) /\
     o2_label_positions_ok inst)
End

Definition fn_shape_ok_at_def:
  fn_shape_ok_at ShapeO1 fn = fn_shape_ok fn /\
  fn_shape_ok_at ShapeO2 fn =
    (fn_entry_label fn = SOME fn.fn_name /\ opaque_use_ok fn /\
     retpc_shape_ok fn /\ EVERY (\bb. ~reserved_label bb.bb_label) fn.fn_blocks /\
     EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn))
End

Definition unit_shape_ok_at_def:
  unit_shape_ok_at ShapeO1 unit = unit_shape_ok unit /\
  unit_shape_ok_at ShapeO2 unit =
    (entry_fn_first unit.cu_context /\
     entry_fn_no_ret (HD unit.cu_context.ctx_functions) /\
     get_params (HD (HD unit.cu_context.ctx_functions).fn_blocks).bb_instructions = [] /\
     EVERY (fn_shape_ok_at ShapeO2) unit.cu_context.ctx_functions)
End

Definition o1_source_unit_ok_at_def:
  o1_source_unit_ok_at ShapeO1 unit = o1_source_unit_ok unit /\
  o1_source_unit_ok_at ShapeO2 unit =
    (unit_shape_ok_at ShapeO2 unit /\
     EVERY (\fn. EVERY (\inst. raw_opcode_ok inst.inst_opcode \/
                             (inst.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn))
                       (fn_insts fn))
           unit.cu_context.ctx_functions /\
     internal_termination_ok unit.cu_context /\
     EVERY first_block_no_preds unit.cu_context.ctx_functions /\
     EVERY (\fn. !inst x. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
                          MEM x inst.inst_outputs ==>
                          ~gas_var fn x /\ ~retpc_var fn x)
           unit.cu_context.ctx_functions)
End

Theorem inst_shape_ok_at_o1[simp]:
  inst_shape_ok_at ShapeO1 = inst_shape_ok
Proof
  simp[FUN_EQ_THM, inst_shape_ok_at_def]
QED

Theorem fn_shape_ok_at_o1[simp]:
  fn_shape_ok_at ShapeO1 = fn_shape_ok
Proof
  simp[FUN_EQ_THM, fn_shape_ok_at_def]
QED

Theorem unit_shape_ok_at_o1[simp]:
  unit_shape_ok_at ShapeO1 = unit_shape_ok
Proof
  simp[FUN_EQ_THM, unit_shape_ok_at_def]
QED

Theorem o1_source_unit_ok_at_o1[simp]:
  o1_source_unit_ok_at ShapeO1 = o1_source_unit_ok
Proof
  simp[FUN_EQ_THM, o1_source_unit_ok_at_def]
QED

Theorem inst_shape_ok_o2_label_positions_ok:
  inst_shape_ok i ==> o2_label_positions_ok i
Proof
  simp[inst_shape_ok_def] >> strip_tac >>
  qpat_x_assum `label_positions_ok i` mp_tac >>
  Cases_on `i.inst_opcode` >> gvs[] >>
  simp[Once o2_label_positions_ok_def] >>
  simp[Once label_positions_ok_def] >>
  rpt (CASE_TAC >> gvs[is_label_operand_def])
QED

Theorem inst_shape_ok_at_regular_opcode:
  ~MEM inst.inst_opcode [DJMP; OFFSET; CODECOPY; ADD] ==>
  (inst_shape_ok_at shape inst <=> inst_shape_ok inst)
Proof
  Cases_on `shape` >> simp[] >>
  Cases_on `inst.inst_opcode` >>
  simp[inst_shape_ok_at_def, inst_shape_ok_def, o2_label_positions_ok_def]
QED

Theorem inst_shape_ok_at_invoke_args:
  inst_shape_ok_at shape inst /\ inst.inst_opcode = INVOKE /\
  inst.inst_operands = Label name :: args ==>
  EVERY (\op. ~is_label_operand op) args
Proof
  strip_tac >> gvs[inst_shape_ok_at_regular_opcode] >>
  fs[inst_shape_ok_def, label_positions_ok_def]
QED

Theorem fn_shape_ok_at_components:
  fn_shape_ok_at shape fn <=>
    fn_entry_label fn = SOME fn.fn_name /\ opaque_use_ok fn /\
    retpc_shape_ok fn /\ EVERY (\bb. ~reserved_label bb.bb_label) fn.fn_blocks /\
    EVERY (inst_shape_ok_at shape) (fn_insts fn)
Proof
  Cases_on `shape` >> simp[fn_shape_ok_at_def, fn_shape_ok_def]
QED

Theorem inst_shape_ok_at_o2_from_o1:
  inst_shape_ok_at ShapeO1 i ==> inst_shape_ok_at ShapeO2 i
Proof
  simp[inst_shape_ok_at_def] >>
  strip_tac >> imp_res_tac inst_shape_ok_o2_label_positions_ok >>
  fs[inst_shape_ok_def]
QED

Theorem inst_shape_ok_at_from_o1:
  inst_shape_ok inst ==> inst_shape_ok_at shape inst
Proof
  Cases_on `shape` >> simp[inst_shape_ok_at_o2_from_o1]
QED

Theorem inst_shape_ok_at_o2_add_code_end:
  ~is_label_operand op ==>
  inst_shape_ok_at ShapeO2 (mk_inst id ADD [Label "code_end"; op] [dst]) /\
  inst_shape_ok_at ShapeO2 (mk_inst id ADD [op; Label "code_end"] [dst])
Proof
  strip_tac >>
  simp[inst_shape_ok_at_def, is_read0_opcode_def, mk_inst_def] >>
  conj_tac >>
  simp[Once o2_label_positions_ok_def] >>
  simp[label_positions_ok_def, is_label_operand_def, operand_case_not_label]
QED
