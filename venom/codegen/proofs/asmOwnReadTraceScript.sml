Theory asmOwnReadTrace
Ancestors
  asmOwnDecodeReadValue asmSpliceOwn asmSymSem asmSem
  list arithmetic

Definition asm_own_read_trace_def:
  (asm_own_read_trace Exit Cond p env own 0 s =
     ?n. Exit p (sym_steps_own p env own n s)) /\
  (asm_own_read_trace Exit Cond p env own (SUC h) s =
     ((?n. Exit p (sym_steps_own p env own n s)) \/
      ?n a off read_size stk.
        sym_steps_own p env own n s = SymOK a /\
        a.sym_base.as_pc < LENGTH p /\
        EL a.sym_base.as_pc p = own_decode_read_opcode read_size /\
        a.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
        Cond a /\
        !w. asm_own_read_trace Exit Cond p env own h
              (own_decode_read_result off read_size w a)))
End
