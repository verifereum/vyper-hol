(* The syntactic pointer clause needed at the ConcretizeMemLoc cut. *)
Theory concretizePtrRow
Ancestors
  ptrStaticDiscipline ptrDiscipline venomInst list pred_set finite_map

Definition fn_concretize_ptr_ok_def:
  fn_concretize_ptr_ok P fn <=>
    fn.fn_forced_alloc_positions = FEMPTY /\
    fn_static_o2_ptr_ok P fn /\ phi_ptr_ok P fn /\
    (!inst u w.
       MEM inst (fn_insts fn) /\ MEM inst.inst_opcode [LT; GT; EQ] /\
       inst.inst_operands = [Var u; Var w] ==>
       (u IN fn_pv P fn <=> w IN fn_pv P fn)) /\
    (!inst ops v.
       MEM inst (fn_insts fn) /\ mem_write_ops inst = SOME ops /\
       ops.iao_ofst = Var v ==>
       ~(v IN pointer_derived_vars fn (alloca_roots fn) /\
         v IN pointer_derived_vars fn (ptr_roots P fn DIFF alloca_roots fn)))
End

Theorem fn_ptr_ok_concretize_ptr_ok:
  fn_ptr_ok P fn ==> fn_concretize_ptr_ok P fn
Proof
  strip_tac >>
  `fn_static_o2_ptr_ok P fn` by
    metis_tac[fn_ptr_ok_static, fn_static_ptr_ok_o2] >>
  fs[fn_ptr_ok_def, fn_concretize_ptr_ok_def] >>
  `!inst u w. MEM inst (fn_insts fn) /\
      MEM inst.inst_opcode [LT; GT; EQ] /\
      inst.inst_operands = [Var u; Var w] ==>
      (u IN fn_pv P fn <=> w IN fn_pv P fn)` by
    (rpt gen_tac >> strip_tac >>
     `ptr_use_ok P (fn_pv P fn) inst` by
       (qpat_assum `!i. MEM i (fn_insts fn) ==> _`
          (drule_then strip_assume_tac) >>
        gvs[]) >>
     `~is_pointer_preserving_op inst.inst_opcode` by
       (fs[MEM, pointerConfinedDefsTheory.is_pointer_preserving_op_def]) >>
     qpat_x_assum `ptr_use_ok P (fn_pv P fn) inst` mp_tac >>
     fs[MEM] >>
     simp[ptr_use_ok_def, memLocDefsTheory.mem_read_ops_def,
          memLocDefsTheory.mem_write_ops_def] >>
     metis_tac[]) >>
  fs[MEM] >> conj_tac >> first_assum ACCEPT_TAC
QED

Theorem fn_concretize_ptr_ok_non_setfmp:
  fn_concretize_ptr_ok P fn /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode <> SETFMP ==>
  inst.inst_opcode <> MEMTOP /\ inst.inst_opcode <> DRET /\
  inst.inst_opcode <> GETFMP /\ inst.inst_opcode <> RETFMP /\
  inst.inst_opcode <> FMP_PARAM /\
  ((inst.inst_opcode = ISTORE \/ inst.inst_opcode = ILOAD) ==>
   !v. MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn) /\
  ptr_use_static_o2_ok P (fn_pv P fn) inst
Proof
  simp[fn_concretize_ptr_ok_def, fn_static_o2_ptr_ok_def] >> strip_tac >>
  qpat_x_assum `!i. MEM i (fn_insts fn) ==> _`
    (qspec_then `inst` mp_tac) >> simp[] >> strip_tac >> asm_rewrite_tac[]
QED
