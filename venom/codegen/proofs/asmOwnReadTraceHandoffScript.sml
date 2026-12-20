Theory asmOwnReadTraceHandoff
Ancestors
  asmOwnReadTrace asmOwnDecodeReadValue asmSpliceOwn asmSymPc asmSymSem asmSem asmIR list

Theorem asm_own_read_trace_if_handoffs:
  !p q env own R Exit Cond Mark.
    (!n u v. R u v ==>
      (!a. sym_steps_own p env own n u = SymOK a /\
           a.sym_base.as_pc < LENGTH p /\ Mark (EL a.sym_base.as_pc p) ==>
         ?m b. sym_steps_own q env own m v = SymOK b /\
               b.sym_base.as_pc < LENGTH q /\
               EL b.sym_base.as_pc q = EL a.sym_base.as_pc p /\ R a b) /\
      (sym_terminal (sym_steps_own p env own n u) ==>
         ?m. sym_result_rel (sym_steps_own p env own n u)
                            (sym_steps_own q env own m v))) /\
    (!a b. R a b ==> a.sym_base.as_requests = b.sym_base.as_requests) /\
    (!a b off read_size stk.
       R a b /\ a.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
       a.sym_base.as_pc < LENGTH p /\ EL a.sym_base.as_pc p = own_decode_read_opcode read_size /\
       b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = own_decode_read_opcode read_size ==>
       ?rest. b.sym_stack = MAP Val (own_decode_read_args off read_size) ++ rest /\
         !w. R (own_decode_read_result off read_size w a)
               (own_decode_read_result off read_size w b)) /\
    (!read_size. Mark (own_decode_read_opcode read_size)) /\
    (!r. Exit p r ==> sym_terminal r \/ ?a. r = SymOK a) /\
    (!r r'. sym_terminal r /\ sym_result_rel r r' /\ Exit p r ==> Exit q r') /\
    (!a. Exit p (SymOK a) ==>
         a.sym_base.as_pc < LENGTH p /\ Mark (EL a.sym_base.as_pc p)) /\
    (!a b. R a b /\ Exit p (SymOK a) /\ b.sym_base.as_pc < LENGTH q /\
           EL b.sym_base.as_pc q = EL a.sym_base.as_pc p ==> Exit q (SymOK b)) /\
    (!a b. a.sym_base.as_requests = b.sym_base.as_requests /\ Cond a ==> Cond b) ==>
    !h u v. R u v /\ asm_own_read_trace Exit Cond p env own h u ==>
            asm_own_read_trace Exit Cond q env own h v
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `!u v. R u v /\ (?n. Exit p (sym_steps_own p env own n u)) ==>
          ?m. Exit q (sym_steps_own q env own m v)` by suspend "exit" >>
  Induct >- (simp[asm_own_read_trace_def] >> metis_tac[]) >>
  simp[asm_own_read_trace_def] >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac)
  >- (disj1_tac >> metis_tac[]) >>
  suspend "read"
QED

Resume asm_own_read_trace_if_handoffs[exit]:
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `n` assume_tac)) >>
  qpat_assum `!r. Exit p r ==> _` drule >>
  qpat_assum `!i s t. R s t ==> _` (qspecl_then [`n`, `u`, `v`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  disch_then strip_assume_tac
  >- (first_x_assum drule >> strip_tac >> qexists_tac `m` >> metis_tac[]) >>
  `Exit p (SymOK a)` by metis_tac[] >>
  qpat_assum `!a. Exit p (SymOK a) ==> _` drule >> strip_tac >>
  qpat_assum `!a. sym_steps_own p env own n u = SymOK a /\ _ ==> _` drule_all >>
  disch_then (qx_choosel_then [`m`, `b`] strip_assume_tac) >>
  qexists_tac `m` >> asm_rewrite_tac[] >>
  qpat_assum `!a b. R a b /\ Exit p (SymOK a) /\ _ ==> _` irule >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `a` >> asm_rewrite_tac[]
QED

Resume asm_own_read_trace_if_handoffs[read]:
  rename1 `sym_steps_own p env own n u = SymOK a` >>
  rename1 `a.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk` >>
  disj2_tac >>
  qpat_assum `!i s t. R s t ==> _` (qspecl_then [`n`, `u`, `v`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `a` mp_tac o CONJUNCT1) >>
  impl_tac >- metis_tac[] >>
  disch_then (qx_choosel_then [`m`, `b`] strip_assume_tac) >>
  `Cond b /\ EL b.sym_base.as_pc q = own_decode_read_opcode read_size`
    by metis_tac[] >>
  qpat_assum `!s t off read_size stk. _ ==> ?rest. _` drule_all >>
  disch_then (qx_choose_then `rest` strip_assume_tac) >>
  qexistsl_tac [`m`, `b`, `off`, `read_size`, `rest`] >> simp[] >>
  qx_gen_tac `loaded_word` >> first_x_assum irule >>
  qexists_tac `own_decode_read_result off read_size loaded_word a` >> simp[]
QED

Finalise asm_own_read_trace_if_handoffs
