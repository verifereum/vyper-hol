Theory o2StaticWalkBudget
Ancestors
  vyperCompiler venomInst staticLayoutDefs finite_map list arithmetic

Definition o2_fn_static_charge_def:
  o2_fn_static_charge fn =
    SUM (MAP alloca_size (FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts fn))) +
    32 * LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts fn))
End

Definition o2_static_walk_budget_def:
  o2_static_walk_budget C pending reserved spent charge <=>
    global_reserved_end C.ctx_global_reserved 0 = SOME reserved /\
    reserved <= spent /\
    spent + SUM (MAP o2_fn_static_charge
      (FILTER (\fn. MEM fn.fn_name pending) C.ctx_functions)) <= charge /\
    EVERY (\fn. if MEM fn.fn_name pending then
      fn.fn_eom = NONE /\ fn.fn_forced_alloc_positions = FEMPTY /\
      fn.fn_mems_used = [] /\
      EVERY (\i. i.inst_opcode = ALLOCA ==>
                 ?sz. i.inst_operands = [Lit sz]) (fn_insts fn)
    else
      ?eom. fn.fn_eom = SOME eom /\ eom <= spent /\
            EVERY (\(_,p,sz). p + sz <= eom) fn.fn_mems_used) C.ctx_functions
End
