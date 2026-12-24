(* Syntactic pointer discipline shared by the O1 and O2 code rows. *)
Theory o2PtrAddr
Ancestors
  o2PtrRow ptrStaticDiscipline ptrDiscipline pointerConfinedDefs
  fmpRestoreCheck memLocDefs venomInst venomWf list finite_map pred_set

Definition ptr_use_static_o2_ok_def:
  ptr_use_static_o2_ok P pv inst <=>
    (inst.inst_opcode = INVOKE ==>
     ?nm args. decode_invoke inst = SOME (nm,args) /\
               !k v. k < LENGTH args /\ EL k args = Var v /\ v IN pv ==>
                     k IN P nm) /\
    !v. MEM (Var v) inst.inst_operands /\ v IN pv /\
        inst.inst_opcode <> INVOKE /\
        ~is_pointer_preserving_op inst.inst_opcode /\
        ~((inst.inst_opcode = LT \/ inst.inst_opcode = GT \/
           inst.inst_opcode = EQ) /\
          ?u w. inst.inst_operands = [Var u; Var w]) ==>
        ptr_addr_only v inst
End

Definition fn_static_o2_ptr_ok_def:
  fn_static_o2_ptr_ok P fn <=>
    (!inst. MEM inst (fn_insts fn) ==>
            (inst.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn) \/
            inst.inst_opcode <> MEMTOP /\ inst.inst_opcode <> DRET /\
            inst.inst_opcode <> GETFMP /\ inst.inst_opcode <> SETFMP /\
            inst.inst_opcode <> RETFMP /\ inst.inst_opcode <> FMP_PARAM /\
            ((inst.inst_opcode = ISTORE \/ inst.inst_opcode = ILOAD) ==>
             !v. MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn) /\
            ptr_use_static_o2_ok P (fn_pv P fn) inst) /\
    affine_pointer_ops fn (ptr_roots P fn)
End

Theorem ptr_addr_only_single:
  FILTER ($= (Var v)) inst.inst_operands = [Var v] /\
  (mem_write_ops inst = SOME ops \/ mem_read_ops inst = SOME ops) /\
  ops.iao_ofst = Var v ==>
  ptr_addr_only v inst
Proof
  rw[ptr_addr_only_def] >> metis_tac[]
QED

Theorem ptr_use_static_ok_o2:
  ptr_use_static_ok P pv inst ==> ptr_use_static_o2_ok P pv inst
Proof
  rewrite_tac[ptr_use_static_ok_def, ptr_use_static_o2_ok_def] >>
  rpt strip_tac >- metis_tac[] >>
  metis_tac[ptr_addr_only_single]
QED

Theorem fn_static_ptr_ok_o2:
  fn_static_ptr_ok P fn ==> fn_static_o2_ptr_ok P fn
Proof
  rw[fn_static_ptr_ok_def, fn_static_o2_ptr_ok_def,
     ptr_use_static_ok_def, ptr_use_static_o2_ok_def] >>
  first_x_assum (drule_then strip_assume_tac) >> gvs[] >>
  rpt strip_tac >> gvs[] >> metis_tac[ptr_addr_only_single]
QED

Theorem cmp_no_mem_record[local]:
  MEM inst.inst_opcode [LT; GT; EQ] ==>
  mem_write_ops inst = NONE /\ mem_read_ops inst = NONE
Proof
  simp[] >> strip_tac >>
  simp[memLocDefsTheory.mem_write_ops_def, memLocDefsTheory.mem_read_ops_def]
QED

Definition fn_ptr_addr_ok_def:
  fn_ptr_addr_ok P fn <=>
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

Theorem fn_ptr_ok_addr:
  fn_ptr_ok P fn ==> fn_ptr_addr_ok P fn
Proof
  strip_tac >>
  `fn_static_o2_ptr_ok P fn` by metis_tac[fn_ptr_ok_static, fn_static_ptr_ok_o2] >>
  rewrite_tac [fn_ptr_addr_ok_def] >>
  qpat_x_assum `fn_ptr_ok _ _` (strip_assume_tac o REWRITE_RULE [fn_ptr_ok_def]) >>
  asm_rewrite_tac[] >>
  rpt gen_tac >> disch_then strip_assume_tac >>
  drule cmp_no_mem_record >> strip_tac >>
  qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` drule >>
  qpat_x_assum `MEM inst.inst_opcode _` mp_tac >> simp[] >>
  strip_tac >> simp[] >> strip_tac >>
  qpat_x_assum `ptr_use_ok _ _ inst` mp_tac >>
  simp[ptr_use_ok_def, is_pointer_preserving_op_def] >>
  metis_tac[]
QED

Theorem o2_ptr_ok_addr:
  o2_ptr_ok P fn ==> fn_ptr_addr_ok P fn
Proof
  strip_tac >>
  `fn_static_o2_ptr_ok P fn` by
    (fs[o2_ptr_ok_def, fn_static_o2_ptr_ok_def] >> rpt strip_tac >>
     qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` drule >>
     strip_tac >> simp[] >>
     fs[ptr_use_o2_ok_def, ptr_use_static_o2_ok_def] >> metis_tac[]) >>
  rewrite_tac [fn_ptr_addr_ok_def] >>
  qpat_x_assum `o2_ptr_ok _ _` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
  asm_rewrite_tac[] >>
  rpt gen_tac >> disch_then strip_assume_tac >>
  drule cmp_no_mem_record >> strip_tac >>
  qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` drule >>
  qpat_x_assum `MEM inst.inst_opcode _` mp_tac >> simp[] >>
  strip_tac >> simp[] >> strip_tac >>
  qpat_x_assum `ptr_use_o2_ok _ _ inst` mp_tac >>
  simp[ptr_use_o2_ok_def, ptr_addr_only_def, is_pointer_preserving_op_def] >>
  metis_tac[]
QED
