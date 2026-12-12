Theory fmpRestoreCheck
Ancestors
  venomInst list

Definition pre_fmp_opcode_def:
  pre_fmp_opcode op <=>
    ~MEM op [DRET; GETFMP; SETFMP; RETFMP; INITIAL_FMP; BUMP; FMP_PARAM]
End

Definition pre_fmp_syntax_ok_def:
  pre_fmp_syntax_ok fn <=>
    let insts = fn_insts fn in
    EVERY (\inst. pre_fmp_opcode inst.inst_opcode \/
      (inst.inst_opcode = SETFMP /\ inst.inst_outputs = [] /\
       case inst.inst_operands of
         [Var v] =>
           (case FILTER (\def. MEM v def.inst_outputs) insts of
              [allocation] => allocation.inst_opcode = DALLOCA /\
                              allocation.inst_outputs = [v]
            | _ => F)
       | _ => F)) insts
End
