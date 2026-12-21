Theory o2LateRow
Ancestors
  o2PtrRowBase o2DynRootsDefs

Definition bump_roots_def:
  bump_roots fn =
    {out | ?inst rest. MEM inst (fn_insts fn) /\ inst.inst_opcode = BUMP /\
                       inst.inst_outputs = out::rest}
End

Definition o2_roots_def:
  o2_roots P fn = ptr_roots P fn UNION bump_roots fn
End

Definition o2_late_ptr_row_def:
  o2_late_ptr_row C <=>
    ?P. EVERY (\fn. affine_pointer_ops fn (o2_roots P fn) /\
                    non_mem_addr_ok fn (o2_roots P fn) /\
                    non_ptr_store_ok fn (o2_roots P fn)) C.ctx_functions
End
