Theory o2DallocaRootIsolationDefs
Ancestors ptrDiscipline pointerConfinedDefs venomExecSemantics
  venomInst list pred_set

Definition dalloca_root_isolated_def:
  dalloca_root_isolated P fn da <=>
    (!rd r v.
       inst_output da = SOME rd /\ r IN ptr_roots P fn /\ r <> rd /\
       v IN pointer_derived_vars fn {rd} ==>
       v NOTIN pointer_derived_vars fn {r}) /\
    (!call_inst nm args k v rd.
       MEM call_inst (fn_insts fn) /\ call_inst.inst_opcode = INVOKE /\
       decode_invoke call_inst = SOME (nm,args) /\ k < LENGTH args /\ k IN P nm /\
       EL k args = Var v /\ inst_output da = SOME rd ==>
       v NOTIN pointer_derived_vars fn {rd})
End

Definition dalloca_roots_isolated_def:
  dalloca_roots_isolated P fn <=>
    !da. MEM da (fn_insts fn) /\ da.inst_opcode = DALLOCA ==>
         dalloca_root_isolated P fn da
End

Definition untracked_copy_dst_isolated_def:
  untracked_copy_dst_isolated P fn <=>
    !inst d src sz r.
      MEM inst (fn_insts fn) /\ inst.inst_opcode = MCOPY /\
      inst.inst_operands = [Var d; src; sz] /\
      ~(?s. src = Var s /\ s IN fn_pv P fn) /\
      r IN ptr_roots P fn /\ d IN pointer_derived_vars fn {r} ==>
      r IN alloca_roots fn /\
      (!u ci. u IN pointer_derived_vars fn {r} /\ MEM ci (fn_insts fn) /\
              ci.inst_opcode = INVOKE ==>
              ~MEM (Var u) ci.inst_operands) /\
      (!u ci d2 s2 z2. u IN pointer_derived_vars fn {r} /\ MEM ci (fn_insts fn) /\
              ci.inst_opcode = MCOPY /\ ci.inst_operands = [d2; s2; z2] ==>
              s2 <> Var u /\
              (d2 = Var u ==> ~(?s. s2 = Var s /\ s IN fn_pv P fn)))
End
