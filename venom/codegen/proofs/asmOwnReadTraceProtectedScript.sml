Theory asmOwnReadTraceProtected
Ancestors
  asmOwnReadTrace asmOwnProtectedTrace asmSymSem asmSem

Theorem asm_own_protected_trace_read_trace:
  !p env own rq h s.
    asm_own_protected_trace p env own rq h s <=>
    asm_own_read_trace
      (\p r. ?out. r = SymRevert out /\ out.sym_base.as_requests = rq /\
                   out.sym_base.as_returndata = [])
      (\a. a.sym_base.as_requests = rq) p env own h s
Proof
  Induct_on `h` >>
  simp[asm_own_protected_trace_def, asm_own_read_trace_def,
       asm_own_protected_exit_def]
QED
