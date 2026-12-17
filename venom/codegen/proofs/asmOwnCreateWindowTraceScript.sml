Theory asmOwnCreateWindowTrace
Ancestors
  asmOwnDecodeReadValue asmSymOwnCode asmSymSem asmIR extCallOracle arithmetic list

Definition asm_own_create_window_trace_def:
  (asm_own_create_window_trace P replace p env own cut 0 s <=> F) /\
  (asm_own_create_window_trace P replace p env own cut (SUC k) s <=>
    s.sym_base.as_pc < LENGTH p /\
    let op_at = EL s.sym_base.as_pc p;
        requests = s.sym_base.as_requests in
      P op_at s.sym_stack /\
      if replace s then
        ?off read_size stk.
          op_at = own_decode_read_opcode read_size /\
          s.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
          (!w. let t = own_decode_read_result off read_size w s in
               t.sym_base.as_requests = requests /\
               asm_own_create_window_trace P replace p env own cut k t)
      else
        case sym_step_own p env own op_at s of
          SymOK t =>
            if MEM op_at [AsmOp "CREATE"; AsmOp "CREATE2"] then
              ?rq. t.sym_base.as_requests = record_request rq requests /\
                   (cut = SOME t \/
                    asm_own_create_window_trace P replace p env own cut k t)
            else t.sym_base.as_requests = requests /\
                 asm_own_create_window_trace P replace p env own cut k t
        | SymRevert t =>
            cut = NONE /\ t.sym_base.as_requests = requests /\ t.sym_base.as_returndata = []
        | SymFault t =>
            cut = NONE /\ t.sym_base.as_requests = requests /\
            MEM op_at [AsmOp "CREATE"; AsmOp "CREATE2"; AsmOp "INVALID"]
        | _ => F)
End
