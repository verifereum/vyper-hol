(* Bounded symbolic own-code traces with explicit user-read branches. *)
Theory asmOwnProtectedTrace
Ancestors
  asmOwnDecodeReadValue asmSpliceOwn asmSymOwnCode asmSymSem asmSem
  list arithmetic words

Definition asm_own_protected_exit_def:
  asm_own_protected_exit p env own rq s <=>
    ((?n out. sym_steps_own p env own n s = SymRevert out /\
               out.sym_base.as_requests = rq /\
               out.sym_base.as_returndata = []) \/
     (?n a. sym_steps_own p env own n s = SymOK a /\
      a.sym_base.as_pc < LENGTH p /\
      a.sym_base.as_requests = rq /\
      ((EL a.sym_base.as_pc p = AsmOp "MLOAD" /\
        ?off stk. a.sym_stack = Val off :: stk /\
                    2 ** 254 <= w2n off) \/
       (EL a.sym_base.as_pc p = AsmOp "MCOPY" /\
        ?dst src sz stk. a.sym_stack = dst :: Val src :: Val sz :: stk /\
                    sz <> 0w /\ 2 ** 254 <= w2n src))))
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
Theorem asm_own_protected_trace_budget_mono:
  !h h' s. h <= h' /\
    asm_own_protected_trace p env own rq h s ==>
    asm_own_protected_trace p env own rq h' s
Proof
  Induct >- (rpt strip_tac >> Cases_on `h'` >>
             simp[asm_own_protected_trace_def] >> (gvs[asm_own_protected_trace_def])) >>
  rpt gen_tac >> Cases_on `h'` >> simp[] >>
  strip_tac >>
  qpat_x_assum `asm_own_protected_trace _ _ _ _ (SUC _) _` mp_tac >>
  simp[asm_own_protected_trace_def] >> strip_tac >>
  Cases_on `asm_own_protected_exit p env own rq s` >> gvs[] >>
  rename1 `sym_steps_own p env own read_steps s = SymOK read_cursor` >>
  rename1 `read_cursor.sym_stack = MAP Val (own_decode_read_args read_off read_size) ++ read_tail` >>
  qexistsl [`read_steps`, `read_cursor`, `read_off`, `read_size`, `read_tail`] >> simp[]
QED
