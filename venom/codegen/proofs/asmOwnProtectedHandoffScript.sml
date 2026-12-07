(* Full-state handoffs for the branches of a protected own-code trace. *)
Theory asmOwnProtectedHandoff
Ancestors
  asmOwnProtectedTrace asmOwnDecodeReadValue asmSymOwnCode asmSymSem asmSem
  asmIR list

Theorem asm_own_protected_trace_if_handoffs:
  !p q env own R rq.
    (!n u v. R u v ==>
      (!a. sym_steps_own p env own n u = SymOK a /\
           a.sym_base.as_pc < LENGTH p /\
           (EL a.sym_base.as_pc p = AsmOp "MLOAD" \/
            EL a.sym_base.as_pc p = AsmOp "MCOPY" \/
            EL a.sym_base.as_pc p = AsmOp "SHA3") ==>
         ?m b. sym_steps_own q env own m v = SymOK b /\
               b.sym_base.as_pc < LENGTH q /\
               EL b.sym_base.as_pc q = EL a.sym_base.as_pc p /\ R a b) /\
      (sym_terminal (sym_steps_own p env own n u) ==>
         ?m. sym_result_rel (sym_steps_own p env own n u)
                            (sym_steps_own q env own m v))) /\
    (!a b. R a b ==> a.sym_base.as_requests = b.sym_base.as_requests) /\
    (!a b off stk. R a b /\ a.sym_stack = Val off :: stk ==>
                   ?rest. b.sym_stack = Val off :: rest) /\
    (!a b dst src sz stk. R a b /\ a.sym_stack = dst :: Val src :: Val sz :: stk ==>
                         ?dst' rest. b.sym_stack = dst' :: Val src :: Val sz :: rest) /\
    (!a b off read_size stk.
       R a b /\ a.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
       a.sym_base.as_pc < LENGTH p /\ EL a.sym_base.as_pc p = own_decode_read_opcode read_size /\
       b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = own_decode_read_opcode read_size ==>
       ?rest. b.sym_stack = MAP Val (own_decode_read_args off read_size) ++ rest /\
         !w. R (own_decode_read_result off read_size w a)
               (own_decode_read_result off read_size w b)) ==>
    !h u v. R u v /\ asm_own_protected_trace p env own rq h u ==>
            asm_own_protected_trace q env own rq h v
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `!u v. R u v /\ asm_own_protected_exit p env own rq u ==>
                   asm_own_protected_exit q env own rq v` by suspend "exit" >>
  Induct >- (simp[asm_own_protected_trace_def] >> metis_tac[]) >>
  simp[asm_own_protected_trace_def] >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac)
  >- (disj1_tac >> metis_tac[]) >>
  suspend "read"
QED

Resume asm_own_protected_trace_if_handoffs[exit]:
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  simp[asm_own_protected_exit_def] >>
  disch_then (DISJ_CASES_THEN2
    (qx_choosel_then [`n`, `out`] (CONJUNCTS_THEN assume_tac))
    (qx_choosel_then [`n`, `a`] (map_every assume_tac o CONJUNCTS)))
  >- suspend "revert" >>
  suspend "far"
QED

Resume asm_own_protected_trace_if_handoffs[revert]:
  `sym_terminal (sym_steps_own p env own n u)` by simp[sym_terminal_def] >>
  qpat_assum `!i s t. R s t ==> _` (qspecl_then [`n`, `u`, `v`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> disch_then (mp_tac o CONJUNCT2) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> disch_then (qx_choose_then `m` assume_tac) >>
  disj1_tac >> Cases_on `sym_steps_own q env own m v` >>
  gvs[sym_result_rel_def, sym_obs_def, asm_state_component_equality] >>
  qexists_tac `m` >> simp[]
QED

Resume asm_own_protected_trace_if_handoffs[far]:
  disj2_tac >>
  qpat_assum `!i s t. R s t ==> _` (qspecl_then [`n`, `u`, `v`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `a` mp_tac o CONJUNCT1) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`m`, `b`] strip_assume_tac) >>
  qexistsl_tac [`m`, `b`] >> simp[] >>
  `b.sym_base.as_requests = rq` by metis_tac[] >> simp[] >>
  qpat_x_assum `(_ /\ _) \/ (_ /\ _)` strip_assume_tac
  >- (rename1 `a.sym_stack = Val off :: stk` >> disj1_tac >> simp[] >>
      qpat_assum `!s t off stk. _ ==> ?rest. _` drule_all >>
      disch_then (qx_choose_then `rest` assume_tac) >>
      qexistsl_tac [`off`, `rest`] >> simp[]) >>
  rename1 `a.sym_stack = dst :: Val src :: Val sz :: stk` >> disj2_tac >> simp[] >>
  qpat_assum `!s t dst src sz stk. _ ==> ?dst' rest. _` drule_all >>
  disch_then (qx_choosel_then [`dst'`, `rest`] assume_tac) >>
  qexistsl_tac [`dst'`, `src`, `sz`, `rest`] >> simp[]
QED

Resume asm_own_protected_trace_if_handoffs[read]:
  rename1 `sym_steps_own p env own n u = SymOK a` >>
  rename1 `a.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk` >>
  disj2_tac >>
  qpat_assum `!i s t. R s t ==> _` (qspecl_then [`n`, `u`, `v`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `a` mp_tac o CONJUNCT1) >>
  impl_tac >- metis_tac[own_decode_read_opcode_cases] >>
  disch_then (qx_choosel_then [`m`, `b`] strip_assume_tac) >>
  `b.sym_base.as_requests = rq /\ EL b.sym_base.as_pc q = own_decode_read_opcode read_size`
    by metis_tac[] >>
  qpat_assum `!s t off read_size stk. _ ==> ?rest. _` drule_all >>
  disch_then (qx_choose_then `rest` strip_assume_tac) >>
  qexistsl_tac [`m`, `b`, `off`, `read_size`, `rest`] >> simp[] >>
  qx_gen_tac `loaded_word` >> first_x_assum irule >>
  qexists_tac `own_decode_read_result off read_size loaded_word a` >> simp[]
QED

Finalise asm_own_protected_trace_if_handoffs
