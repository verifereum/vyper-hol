(* Bounded symbolic own-code traces with explicit user-read branches. *)
Theory asmOwnProtectedTrace
Ancestors
  asmOwnDecodeReadValue asmSpliceOwn asmSymOwnCode asmSymSem asmSem
  list arithmetic words

Definition asm_own_protected_exit_def:
  asm_own_protected_exit p env own rq s <=>
    ?n out. sym_steps_own p env own n s = SymRevert out /\
            out.sym_base.as_requests = rq /\
            out.sym_base.as_returndata = []
End

Definition asm_own_protected_trace_def:
  asm_own_protected_trace p env own rq 0 s =
    (asm_own_protected_exit p env own rq s) /\
  asm_own_protected_trace p env own rq (SUC h) s =
    (asm_own_protected_exit p env own rq s \/
     (?n a off read_size stk.
       sym_steps_own p env own n s = SymOK a /\
       a.sym_base.as_pc < LENGTH p /\
       EL a.sym_base.as_pc p = own_decode_read_opcode read_size /\
       a.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
       a.sym_base.as_requests = rq /\
       (!w. asm_own_protected_trace p env own rq h
               (own_decode_read_result off read_size w a))))
End

Triviality asm_own_steps_prepend:
  sym_steps_own p env own n s = SymOK t /\
  sym_steps_own p env own m t = r ==>
  ?k. sym_steps_own p env own k s = r
Proof
  strip_tac >> qexists `n + m` >> simp[sym_steps_own_add]
QED

Theorem asm_own_protected_trace_prepend:
  sym_steps_own p env own n s = SymOK t /\
  asm_own_protected_trace p env own rq h t ==>
  asm_own_protected_trace p env own rq h s
Proof
  strip_tac >> Cases_on `h`
  >- (gvs[asm_own_protected_trace_def, asm_own_protected_exit_def] >>
      metis_tac[asm_own_steps_prepend])
  >- (gvs[asm_own_protected_trace_def, asm_own_protected_exit_def] >>
      metis_tac[asm_own_steps_prepend])
QED
