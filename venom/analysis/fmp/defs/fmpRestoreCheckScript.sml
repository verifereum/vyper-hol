Theory fmpRestoreCheck
Ancestors
  fmpAliasDefs basePtrDefs cfgDefs dominatorDefs livenessDefs venomInst rich_list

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

Definition dalloca_restore_ids_def:
  dalloca_restore_ids fn =
    let insts = fn_insts fn in
    let restores = FILTER (\inst. inst.inst_opcode = SETFMP) insts in
    if restores = [] then [] else
    case fmp_base_analyze insts of
      NONE => []
    | SOME env =>
        let dom = dom_analyze (cfg_analyze fn) fn in
        let live = liveness_analyze fn in
        let points = FLAT (MAP (\bb.
          MAPi (\idx inst. (bb.bb_label, idx, inst)) bb.bb_instructions)
          fn.fn_blocks) in
        let non_restores = FILTER (\inst. inst.inst_opcode <> SETFMP) insts in
        MAP (\(_,_,inst). inst.inst_id)
          (FILTER (\(lbl,idx,inst).
            inst.inst_opcode = SETFMP /\ inst.inst_outputs = [] /\
            case inst.inst_operands of
              [Var v] =>
                (case FILTER (\(_,_,def). MEM v def.inst_outputs) points of
                  [(base_lbl,base_idx,allocation)] =>
                    allocation.inst_opcode = DALLOCA /\
                    allocation.inst_outputs = [v] /\
                    (if base_lbl = lbl then base_idx < idx
                     else dominates dom base_lbl lbl) /\
                    ~EXISTS (\phi_inst. phi_inst.inst_opcode = PHI /\
                      EXISTS (\op. MEM allocation.inst_id
                        (fmp_operand_bases env op)) phi_inst.inst_operands) insts /\
                    ~fmp_allocation_live env non_restores
                      (live_vars_at live lbl (SUC idx)) allocation.inst_id /\
                    EVERY (\(other_lbl,offset,other).
                      MEM other.inst_opcode [DALLOCA; INVOKE; SETFMP] /\
                      other.inst_id <> allocation.inst_id /\
                      other.inst_id <> inst.inst_id ==>
                      ~MEM v (live_vars_at live other_lbl offset)) points
                | _ => F)
            | _ => F) points)
End
