Theory asmOwnProtectedWithin
Ancestors
  asmOwnDecodeReadValue asmRefinesWithin asmSymOwnCode asmSymSemWithin
  asmSpliceOwn asmSymSem asmSem list arithmetic

Definition sym_protected_within_def:
  sym_protected_within P p env own 0 k s =
    sym_run_within_for (sym_step_own p env own) P (\i. F) p k s /\
  sym_protected_within P p env own (SUC h) k s =
    (sym_run_within_for (sym_step_own p env own) P (\i. F) p k s \/
     ?n a off read_size stk.
       n < k /\
       sym_steps_own p env own n s = SymOK a /\
       (!j t. j < n /\ sym_steps_own p env own j s = SymOK t ==>
         t.sym_base.as_pc < LENGTH p /\
         P (EL t.sym_base.as_pc p) t.sym_stack) /\
       a.sym_base.as_pc < LENGTH p /\
       EL a.sym_base.as_pc p = own_decode_read_opcode read_size /\
       a.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
       P (EL a.sym_base.as_pc p) a.sym_stack /\
       (!w. sym_protected_within P p env own h (k - (n + 1))
              (own_decode_read_result off read_size w a)))
End

Theorem sym_protected_within_done:
  sym_run_within_for (sym_step_own p env own) P (\i. F) p k s ==>
  sym_protected_within P p env own h k s
Proof
  Cases_on `h` >> simp[sym_protected_within_def]
QED

Theorem sym_protected_within_read:
  n < k /\ sym_steps_own p env own n s = SymOK a /\
  (!j t. j < n /\ sym_steps_own p env own j s = SymOK t ==>
    t.sym_base.as_pc < LENGTH p /\
    P (EL t.sym_base.as_pc p) t.sym_stack) /\
  a.sym_base.as_pc < LENGTH p /\
  EL a.sym_base.as_pc p = own_decode_read_opcode read_size /\
  a.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk /\
  P (EL a.sym_base.as_pc p) a.sym_stack /\
  (!w. sym_protected_within P p env own h (k - (n + 1))
         (own_decode_read_result off read_size w a)) ==>
  sym_protected_within P p env own (SUC h) k s
Proof
  simp[sym_protected_within_def] >> metis_tac[]
QED

Theorem sym_protected_within_mono:
  !h k k' s.
    sym_protected_within P p env own h k s /\ k <= k' ==>
    sym_protected_within P p env own h k' s
Proof
  Induct >- (simp[sym_protected_within_def] >> metis_tac[sym_run_within_for_mono]) >>
  rpt gen_tac >> simp[sym_protected_within_def] >> strip_tac
  >- metis_tac[sym_run_within_for_mono] >>
  rename1 `sym_steps_own p env own n s = SymOK a` >>
  rename1 `a.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk` >>
  disj2_tac >> qexistsl_tac [`n`,`a`,`off`,`read_size`,`stk`] >>
  `n < k' /\ k - (n + 1) <= k' - (n + 1)` by decide_tac >>
  simp[] >> conj_tac >- first_assum ACCEPT_TAC >> metis_tac[]
QED

Theorem sym_run_within_own_prepend[local]:
  !n s.
    sym_steps_own p env own n s = SymOK t /\
    (!j m. j < n /\ sym_steps_own p env own j s = SymOK m ==>
      m.sym_base.as_pc < LENGTH p /\
      P (EL m.sym_base.as_pc p) m.sym_stack) /\
    sym_run_within_for (sym_step_own p env own) P (\i. F) p k t ==>
    sym_run_within_for (sym_step_own p env own) P (\i. F) p (n + k) s
Proof
  Induct >- simp[sym_steps_own_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!j m. _ ==> _`
    (qspecl_then [`0`,`s`] mp_tac) >>
  simp[sym_steps_own_def] >> strip_tac >>
  qpat_x_assum `sym_steps_own p env own (SUC n) s = SymOK t` mp_tac >>
  simp[Once sym_steps_own_def] >>
  Cases_on `sym_step_own p env own (EL s.sym_base.as_pc p) s` >> simp[] >>
  disch_tac >>
  `k + SUC n = SUC (n + k)` by decide_tac >>
  pop_assum (pure_once_rewrite_tac o single) >>
  pure_once_rewrite_tac[CONJUNCT2 sym_run_within_for_def] >>
  simp[] >>
  rename1 `sym_step_own p env own _ s = SymOK next` >>
  qpat_assum `!u. _ ==> sym_run_within_for _ _ _ _ (n + k) u`
    (qspec_then `next` mp_tac) >>
  simp[] >>
  impl_tac >-
    (rpt strip_tac >>
     qpat_assum `!j m. _ ==> _` (qspecl_then [`SUC j`,`m`] mp_tac) >>
     simp[Once sym_steps_own_def]) >>
  simp[]
QED

Theorem sym_protected_within_prepend:
  sym_steps_own p env own n s = SymOK t /\
  (!j m. j < n /\ sym_steps_own p env own j s = SymOK m ==>
    m.sym_base.as_pc < LENGTH p /\
    P (EL m.sym_base.as_pc p) m.sym_stack) /\
  sym_protected_within P p env own h k t ==>
  sym_protected_within P p env own h (n + k) s
Proof
  Cases_on `h` >> simp[sym_protected_within_def] >> strip_tac
  >- (drule_all sym_run_within_own_prepend >> simp[])
  >- (drule_all sym_run_within_own_prepend >> simp[]) >>
  rename1 `sym_steps_own p env own m t = SymOK a` >>
  rename1 `a.sym_stack = MAP Val (own_decode_read_args off read_size) ++ stk` >>
  disj2_tac >> qexistsl_tac [`n + m`,`a`,`off`,`read_size`,`stk`] >>
  `n + k - (n + m + 1) = k - (m + 1) /\ n + m < n + k` by decide_tac >>
  `sym_steps_own p env own (n + m) s = SymOK a` by simp[sym_steps_own_add] >>
  simp[] >>
  qx_genl_tac [`j`,`cursor`] >> strip_tac >>
  Cases_on `j < n`
  >- metis_tac[] >>
  `j = n + (j - n) /\ j - n < m` by decide_tac >>
  `sym_steps_own p env own (j - n) t = SymOK cursor` by
    (qpat_assum `sym_steps_own p env own j s = SymOK cursor` mp_tac >>
     qpat_assum `j = n + _` (pure_once_rewrite_tac o single) >>
     simp[sym_steps_own_add]) >>
  metis_tac[]
QED
