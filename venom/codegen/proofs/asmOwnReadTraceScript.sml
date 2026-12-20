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

Theorem asm_own_read_trace_prepend:
  sym_steps_own p env own n s = SymOK t /\
  asm_own_read_trace Exit Cond p env own h t ==>
  asm_own_read_trace Exit Cond p env own h s
Proof
  strip_tac >>
  `!m. sym_steps_own p env own (n + m) s = sym_steps_own p env own m t`
    by simp[sym_steps_own_add] >>
  Cases_on `h` >> gvs[asm_own_read_trace_def] >> metis_tac[]
QED

Theorem asm_own_read_trace_mono:
  asm_own_read_trace Exit Cond p env own h s /\ h <= h' ==>
  asm_own_read_trace Exit Cond p env own h' s
Proof
  qid_spec_tac `s` >> qid_spec_tac `h'` >> Induct_on `h`
  >- (Cases_on `h'` >> simp[asm_own_read_trace_def]) >>
  Cases_on `h'` >> simp[asm_own_read_trace_def] >> metis_tac[]
QED
