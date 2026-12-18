Theory asmOwnReadTraceClosure
Ancestors
  asmOwnProtectedWindow asmOptMergeJumpdests asmOwnSpliceStep
  asmOptOwnPruneUnreachable asmSymPcOwn asmSymPc asmSpliceOwn asmSymSem asmSem asmIR
  staticAbortProtectedActualPrefix asmSymOwnCode asmWf arithmetic rich_list list words

Triviality own_create_step:
  sym_step_own p env own (AsmOp "CREATE") s = sym_step_concrete "CREATE" s /\
  sym_step_own p env own (AsmOp "CREATE2") s = sym_step_concrete "CREATE2" s
Proof
  simp[sym_step_own_eq, sym_step_def, sym_step_op_def, dup_table_def, swap_table_def]
QED

Triviality own_create_step_pc:
  MEM inst [AsmOp "CREATE"; AsmOp "CREATE2"] /\
  sym_step_own p env own inst a = SymOK a' ==>
  ?b'. sym_step_own q env own inst (sym_with_pc pc a) = SymOK b' /\
       b'.sym_base.as_requests = a'.sym_base.as_requests
Proof
  strip_tac >>
  `inst <> AsmOp "JUMP" /\ inst <> AsmOp "JUMPI"` by fs[] >>
  drule_all sym_step_own_move_ok >>
  disch_then (qspec_then `pc` assume_tac) >>
  qexists_tac `sym_with_pc (pc + 1) a'` >>
  gvs[own_create_step, sym_with_pc_def]
QED

Triviality own_create_step_rename:
  rn_rel x y a b /\ MEM inst [AsmOp "CREATE"; AsmOp "CREATE2"] ==>
  res_rel x y (sym_step_own p env own inst a) (sym_step_own q env own inst b)
Proof
  rw[] >> fs[own_create_step, concrete_rel]
QED

Theorem asm_own_read_trace_window_closed:
  !p q.
    (!r.
    (((?out. r = SymRevert out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?out. r = SymFault out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?c c' v off stk. r = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
        MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
        c.sym_stack = Val v :: Val off :: Val SZ :: stk /\
        LENGTH c.sym_base.as_requests = LENGTH RQ /\
        c.sym_base.as_gas_readings = RD /\
        sym_steps_own p env own 1 c = SymOK c' /\
        c'.sym_base.as_requests = RQ ++ [rq])) \/
     (?g. r = SymOK g /\ g.sym_base.as_pc < LENGTH p /\
        EL g.sym_base.as_pc p = AsmOp "GAS" /\ g.sym_base.as_gas_readings = [])) ==>
    sym_terminal r \/ ?a. r = SymOK a) /\
    (!r r'. sym_terminal r /\ sym_result_rel r r' /\
    (((?out. r = SymRevert out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?out. r = SymFault out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?c c' v off stk. r = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
        MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
        c.sym_stack = Val v :: Val off :: Val SZ :: stk /\
        LENGTH c.sym_base.as_requests = LENGTH RQ /\
        c.sym_base.as_gas_readings = RD /\
        sym_steps_own p env own 1 c = SymOK c' /\
        c'.sym_base.as_requests = RQ ++ [rq])) \/
     (?g. r = SymOK g /\ g.sym_base.as_pc < LENGTH p /\
        EL g.sym_base.as_pc p = AsmOp "GAS" /\ g.sym_base.as_gas_readings = [])) ==>
    (((?out. r' = SymRevert out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?out. r' = SymFault out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?c c' v off stk. r' = SymOK c /\ c.sym_base.as_pc < LENGTH q /\
        MEM (EL c.sym_base.as_pc q) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
        c.sym_stack = Val v :: Val off :: Val SZ :: stk /\
        LENGTH c.sym_base.as_requests = LENGTH RQ /\
        c.sym_base.as_gas_readings = RD /\
        sym_steps_own q env own 1 c = SymOK c' /\
        c'.sym_base.as_requests = RQ ++ [rq])) \/
     (?g. r' = SymOK g /\ g.sym_base.as_pc < LENGTH q /\
        EL g.sym_base.as_pc q = AsmOp "GAS" /\ g.sym_base.as_gas_readings = []))) /\
    (!a.
    (((?out. SymOK a = SymRevert out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?out. SymOK a = SymFault out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?c c' v off stk. SymOK a = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
        MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
        c.sym_stack = Val v :: Val off :: Val SZ :: stk /\
        LENGTH c.sym_base.as_requests = LENGTH RQ /\
        c.sym_base.as_gas_readings = RD /\
        sym_steps_own p env own 1 c = SymOK c' /\
        c'.sym_base.as_requests = RQ ++ [rq])) \/
     (?g. SymOK a = SymOK g /\ g.sym_base.as_pc < LENGTH p /\
        EL g.sym_base.as_pc p = AsmOp "GAS" /\ g.sym_base.as_gas_readings = [])) ==>
    a.sym_base.as_pc < LENGTH p /\ asm_own_protected_mark (EL a.sym_base.as_pc p)) /\
    (!a b. b = sym_with_pc b.sym_base.as_pc a /\
      (((?out. SymOK a = SymRevert out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?out. SymOK a = SymFault out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?c c' v off stk. SymOK a = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
        MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
        c.sym_stack = Val v :: Val off :: Val SZ :: stk /\
        LENGTH c.sym_base.as_requests = LENGTH RQ /\
        c.sym_base.as_gas_readings = RD /\
        sym_steps_own p env own 1 c = SymOK c' /\
        c'.sym_base.as_requests = RQ ++ [rq])) \/
     (?g. SymOK a = SymOK g /\ g.sym_base.as_pc < LENGTH p /\
        EL g.sym_base.as_pc p = AsmOp "GAS" /\ g.sym_base.as_gas_readings = [])) /\
      b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p ==>
      (((?out. SymOK b = SymRevert out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?out. SymOK b = SymFault out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?c c' v off stk. SymOK b = SymOK c /\ c.sym_base.as_pc < LENGTH q /\
        MEM (EL c.sym_base.as_pc q) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
        c.sym_stack = Val v :: Val off :: Val SZ :: stk /\
        LENGTH c.sym_base.as_requests = LENGTH RQ /\
        c.sym_base.as_gas_readings = RD /\
        sym_steps_own q env own 1 c = SymOK c' /\
        c'.sym_base.as_requests = RQ ++ [rq])) \/
     (?g. SymOK b = SymOK g /\ g.sym_base.as_pc < LENGTH q /\
        EL g.sym_base.as_pc q = AsmOp "GAS" /\ g.sym_base.as_gas_readings = []))) /\
    (!x y a b. rn_rel x y a b /\
      (((?out. SymOK a = SymRevert out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?out. SymOK a = SymFault out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?c c' v off stk. SymOK a = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
        MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
        c.sym_stack = Val v :: Val off :: Val SZ :: stk /\
        LENGTH c.sym_base.as_requests = LENGTH RQ /\
        c.sym_base.as_gas_readings = RD /\
        sym_steps_own p env own 1 c = SymOK c' /\
        c'.sym_base.as_requests = RQ ++ [rq])) \/
     (?g. SymOK a = SymOK g /\ g.sym_base.as_pc < LENGTH p /\
        EL g.sym_base.as_pc p = AsmOp "GAS" /\ g.sym_base.as_gas_readings = [])) /\
      b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p ==>
      (((?out. SymOK b = SymRevert out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?out. SymOK b = SymFault out /\ isPREFIX out.sym_base.as_requests RQ) \/
     (?c c' v off stk. SymOK b = SymOK c /\ c.sym_base.as_pc < LENGTH q /\
        MEM (EL c.sym_base.as_pc q) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
        c.sym_stack = Val v :: Val off :: Val SZ :: stk /\
        LENGTH c.sym_base.as_requests = LENGTH RQ /\
        c.sym_base.as_gas_readings = RD /\
        sym_steps_own q env own 1 c = SymOK c' /\
        c'.sym_base.as_requests = RQ ++ [rq])) \/
     (?g. SymOK b = SymOK g /\ g.sym_base.as_pc < LENGTH q /\
        EL g.sym_base.as_pc q = AsmOp "GAS" /\ g.sym_base.as_gas_readings = []))) /\
    (!a b. a.sym_base.as_requests = b.sym_base.as_requests /\ T ==> T)
Proof
  rpt gen_tac >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> simp[sym_terminal_def])
  >- (rpt gen_tac >> strip_tac >>
      Cases_on `r'` >>
      gvs[sym_terminal_def, sym_result_rel_def, AllCaseEqs()] >>
      imp_res_tac sym_obs_requests_returndata >> metis_tac[])
  >- (rw[] >> fs[asm_own_protected_mark_def])
  >- suspend "pc"
  >- suspend "rename" >>
  simp[]
QED

Resume asm_own_read_trace_window_closed[pc]:
  rpt gen_tac >>
  reverse (strip_tac >> gvs[sym_steps_own_one, GREATER_EQ, GSYM NOT_LESS])
  >- (qpat_assum `b = sym_with_pc _ a`
        (mp_tac o AP_TERM ``\s:sym_state. s.sym_base.as_gas_readings``) >>
      simp[sym_with_pc_def]) >>
  mp_tac (Q.INST [`inst` |-> `EL a.sym_base.as_pc p`, `a'` |-> `c'`,
    `pc` |-> `b.sym_base.as_pc`] own_create_step_pc) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `b'` strip_assume_tac) >>
  qexistsl_tac [`b'`, `v`, `off`, `stk`] >>
  (conj_tac
  >- (qpat_assum `b = sym_with_pc _ a`
        (mp_tac o AP_TERM ``sym_state_sym_stack``) >> simp[sym_with_pc_def])) >>
  (conj_tac
  >- (qpat_assum `b = sym_with_pc _ a`
        (mp_tac o AP_TERM ``\s:sym_state. s.sym_base.as_requests``) >>
      simp[sym_with_pc_def])) >>
  (conj_tac
  >- (qpat_assum `b = sym_with_pc _ a`
        (mp_tac o AP_TERM ``\s:sym_state. s.sym_base.as_gas_readings``) >>
      simp[sym_with_pc_def])) >>
  qpat_assum `b = sym_with_pc _ a` (fn th => fs[GSYM th]) >>
  qpat_assum `sym_step_own q env own (EL a.sym_base.as_pc p) b = _` mp_tac >>
  qpat_assum `EL a.sym_base.as_pc p = _` (PURE_ONCE_REWRITE_TAC o single) >>
  simp[]
QED

Resume asm_own_read_trace_window_closed[rename]:
  rpt gen_tac >>
  reverse (strip_tac >> gvs[sym_steps_own_one, GREATER_EQ, GSYM NOT_LESS])
  >- fs[rn_rel_def] >>
  mp_tac (Q.INST [`inst` |-> `EL a.sym_base.as_pc p`] own_create_step_rename) >>
  simp[res_rel_def] >> strip_tac >>
  fs[rn_rel_def, sv_rel_val] >>
  metis_tac[]
QED

Finalise asm_own_read_trace_window_closed

Theorem asm_own_read_trace_protected_closed:
  !p q.
    (!r.
    (?out. r = SymRevert out /\ out.sym_base.as_requests = rq /\
           out.sym_base.as_returndata = []) ==>
    sym_terminal r \/ ?a. r = SymOK a) /\
    (!r r'. sym_terminal r /\ sym_result_rel r r' /\
    (?out. r = SymRevert out /\ out.sym_base.as_requests = rq /\
           out.sym_base.as_returndata = []) ==>
    (?out. r' = SymRevert out /\ out.sym_base.as_requests = rq /\
           out.sym_base.as_returndata = [])) /\
    (!a.
    (?out. SymOK a = SymRevert out /\ out.sym_base.as_requests = rq /\
           out.sym_base.as_returndata = []) ==>
    a.sym_base.as_pc < LENGTH p /\ asm_own_protected_mark (EL a.sym_base.as_pc p)) /\
    (!a b. b = sym_with_pc b.sym_base.as_pc a /\
      (?out. SymOK a = SymRevert out /\ out.sym_base.as_requests = rq /\
           out.sym_base.as_returndata = []) /\
      b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p ==>
      (?out. SymOK b = SymRevert out /\ out.sym_base.as_requests = rq /\
           out.sym_base.as_returndata = [])) /\
    (!x y a b. rn_rel x y a b /\
      (?out. SymOK a = SymRevert out /\ out.sym_base.as_requests = rq /\
           out.sym_base.as_returndata = []) /\
      b.sym_base.as_pc < LENGTH q /\ EL b.sym_base.as_pc q = EL a.sym_base.as_pc p ==>
      (?out. SymOK b = SymRevert out /\ out.sym_base.as_requests = rq /\
           out.sym_base.as_returndata = [])) /\
    (!a b. a.sym_base.as_requests = b.sym_base.as_requests /\ a.sym_base.as_requests = rq ==> b.sym_base.as_requests = rq)
Proof
  rw[] >> gvs[sym_terminal_def] >>
  Cases_on `r'` >> gvs[sym_result_rel_def] >>
  imp_res_tac sym_obs_requests_returndata >> metis_tac[]
QED
