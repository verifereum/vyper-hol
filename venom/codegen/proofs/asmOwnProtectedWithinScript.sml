Theory asmOwnProtectedWithin
Ancestors
  asmOwnDecodeReadValue asmRefinesWithin asmSymOwnCode asmSymSemWithin
  asmSpliceOwn asmSpliceWithin asmSymSem asmSem list arithmetic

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
  rpt strip_tac >>
  mp_tac (Q.INST [`stepf` |-> `sym_step_own p env own`,
    `runf` |-> `sym_steps_own p env own`, `p` |-> `p`, `Q` |-> `\i. F`]
    (INST_TYPE [alpha |-> ``:asm_inst``] sym_prefix_all_append_within)) >>
  impl_tac >- simp[sym_steps_own_def] >>
  disch_then (qspecl_then [`n`, `s`, `t`, `k`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem sym_prefix_all_own_join:
  sym_steps_own p env own j u = SymOK a /\
  sym_prefix_all (sym_steps_own p env own) P Q p j u /\ sym_prefix_all (sym_steps_own p env own) P Q p n a ==>
  sym_prefix_all (sym_steps_own p env own) P Q p (j + n) u
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `m < j` >- (first_x_assum drule_all >> simp[]) >>
  `m = j + (m - j) /\ m - j < n` by decide_tac >>
  `sym_steps_own p env own (m - j) a = SymOK t` by
    (qpat_x_assum `sym_steps_own _ _ _ m u = _` mp_tac >>
     qpat_assum `m = j + _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[sym_steps_own_add]) >>
  metis_tac[]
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
  ONCE_REWRITE_TAC [ADD_COMM] >>
  mp_tac (Q.INST [`Q` |-> `\(i:asm_inst). F`, `j` |-> `n`,
    `n` |-> `m`, `u` |-> `s`, `a` |-> `t`] sym_prefix_all_own_join) >>
  simp[ADD_COMM] >> metis_tac[]
QED
