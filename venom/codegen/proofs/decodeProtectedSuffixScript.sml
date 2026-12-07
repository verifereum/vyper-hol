(* Compose the local codegen steps over a straight failing block suffix. *)
Theory decodeProtectedSuffix
Ancestors
  asmOwnProtectedTrace asmOwnDecodeReadValue asmSpliceOwn asmSymSem asmSem
  decodeAbortDefs venomState venomInst list arithmetic

Theorem decode_protected_suffix_if_steps:
  (!suffix s ss. Frame suffix s ss /\ decode_abort_run suffix s /\
      s.vs_requests = rq ==>
      asm_own_protected_exit p env own rq ss \/
      (?tail t ts n. LENGTH tail < LENGTH suffix /\
        sym_steps_own p env own n ss = SymOK ts /\
        Frame tail t ts /\ t.vs_requests = rq /\ decode_abort_run tail t) \/
      (?tail n smid off read_size stk. LENGTH tail < LENGTH suffix /\
        sym_steps_own p env own n ss = SymOK smid /\
        smid.sym_base.as_pc < LENGTH p /\
        EL smid.sym_base.as_pc p = own_decode_read_opcode read_size /\
        smid.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
        smid.sym_base.as_requests = rq /\
        !w. ?t ts m.
          sym_steps_own p env own m (own_decode_read_result off read_size w smid) = SymOK ts /\
          Frame tail t ts /\ t.vs_requests = rq /\ decode_abort_run tail t)) ==>
  !suffix s ss. Frame suffix s ss /\ decode_abort_run suffix s /\ s.vs_requests = rq ==>
    asm_own_protected_trace p env own rq (LENGTH suffix) ss
Proof
  disch_then (mk_asm "step") >>
  `!k suffix s ss. k = LENGTH suffix /\ Frame suffix s ss /\ decode_abort_run suffix s /\
                   s.vs_requests = rq ==> asm_own_protected_trace p env own rq k ss`
    suffices_by metis_tac[] >>
  completeInduct_on `k` >> rpt gen_tac >> strip_tac >>
  asm "step" (qspecl_then [`suffix`, `s`, `ss`] mp_tac) >>
  simp[] >> disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
  >- (Cases_on `LENGTH suffix` >> simp[asm_own_protected_trace_def])
  >- (`asm_own_protected_trace p env own rq (LENGTH tail) ts` by metis_tac[] >>
      irule asm_own_protected_trace_prepend >>
      qexistsl_tac [`n`, `ts`] >> simp[] >>
      irule asm_own_protected_trace_budget_mono >>
      qexists_tac `LENGTH tail` >> simp[] >> decide_tac) >>
  `!w. asm_own_protected_trace p env own rq (LENGTH tail)
       (own_decode_read_result off read_size w smid)` by
    (gen_tac >> qpat_assum `!w. ?t ts m. _` (qspec_then `w` strip_assume_tac) >>
     `asm_own_protected_trace p env own rq (LENGTH tail) ts` by metis_tac[] >>
     irule asm_own_protected_trace_prepend >> qexistsl_tac [`m`, `ts`] >> simp[]) >>
  `asm_own_protected_trace p env own rq (SUC (LENGTH tail)) ss` by
    (simp[asm_own_protected_trace_def] >> disj2_tac >>
     qexistsl_tac [`n`, `smid`, `off`, `read_size`, `stk`] >> simp[]) >>
  irule asm_own_protected_trace_budget_mono >>
  qexists_tac `SUC (LENGTH tail)` >> simp[] >> decide_tac
QED
