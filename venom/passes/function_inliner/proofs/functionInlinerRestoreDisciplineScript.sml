Theory functionInlinerRestoreDiscipline
Ancestors
  loweringCallBudgetHistory pointerConfinedDefs pointerConfinedProps
  functionInlinerDefs venomInst list rich_list pred_set

Definition inl_restore_interior_def:
  inl_restore_interior opening a mids closing r =
    if opening = closing then
      TAKE (r - SUC a) (DROP (SUC a) opening.bb_instructions)
    else
      DROP (SUC a) opening.bb_instructions ++
      FLAT (MAP (\bb. bb.bb_instructions) mids) ++
      TAKE r closing.bb_instructions
End

Definition inl_restore_confined_def:
  inl_restore_confined fn opening a mids closing r <=>
    ?v. (EL a opening.bb_instructions).inst_outputs = [v] /\
        !i w. MEM i (fn_insts fn) /\
              w IN pointer_derived_vars fn {v} /\ MEM (Var w) i.inst_operands ==>
              i = EL r closing.bb_instructions \/
              MEM i (inl_restore_interior opening a mids closing r)
End

Definition inl_restore_discipline_def:
  inl_restore_discipline fn <=>
    !closing r. MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
        (EL r closing.bb_instructions).inst_opcode = SETFMP ==>
      ?opening a mids.
        extend_restore_ok fn.fn_blocks opening a mids closing r /\
        inl_restore_confined fn opening a mids closing r
End

Theorem inl_restore_discipline_no_setfmp:
  EVERY (\i. i.inst_opcode <> SETFMP) (fn_insts fn) ==>
  inl_restore_discipline fn
Proof
  simp[EVERY_MEM, inl_restore_discipline_def, unitLabelMapIdentityTheory.fn_insts_MEM] >>
  metis_tac[EL_MEM]
QED

Theorem inl_restore_excludes_external_uses:
  inl_restore_confined fn opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  MEM i (fn_insts fn) /\ i <> EL r closing.bb_instructions /\
  ~MEM i (inl_restore_interior opening a mids closing r) /\
  MEM (Var w) i.inst_operands ==>
  w NOTIN pointer_derived_vars fn {v}
Proof
  rw[inl_restore_confined_def] >>
  CCONTR_TAC >>
  first_x_assum (qspecl_then [`i`, `w`] mp_tac) >>
  gvs[]
QED

Theorem inl_restore_interior_rewrite:
  !insts k.
    EVERY (\i. ~is_param_opcode i.inst_opcode /\
                i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP) insts ==>
    rewrite_inline_insts args outs ret_label insts k = (insts,k)
Proof
  Induct >> simp[rewrite_inline_insts_def, rewrite_inline_inst_def]
QED
