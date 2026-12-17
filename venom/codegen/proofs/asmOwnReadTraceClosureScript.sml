Theory asmOwnReadTraceClosure
Ancestors
  asmOwnProtectedWindow asmOptMergeJumpdests asmOwnSpliceStep
  asmOptOwnPruneUnreachable asmSymPcOwn asmSymPc asmSpliceOwn asmSymSem asmSem asmIR
  staticAbortProtectedActualPrefix asmSymOwnCode asmWf arithmetic rich_list list words

fun protected_exit rq = ``\(p:asm_inst list) r. ?out. r = SymRevert out /\
  out.sym_base.as_requests = ^rq /\ out.sym_base.as_returndata = []``;
fun protected_cond rq = ``\a:sym_state. a.sym_base.as_requests = ^rq``;

fun window_exit_sz rq sz = ``\p r.
  (?out. r = SymRevert out /\ isPREFIX out.sym_base.as_requests ^rq) \/
  (?out. r = SymFault out /\ isPREFIX out.sym_base.as_requests ^rq) \/
  (?c c' v off stk. r = SymOK c /\ c.sym_base.as_pc < LENGTH p /\
       MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] /\
       c.sym_stack = Val v :: Val off :: Val ^sz :: stk /\
       LENGTH c.sym_base.as_requests = LENGTH ^rq /\
       sym_steps_own p env own 1 c = SymOK c' /\
       LENGTH ^rq < LENGTH c'.sym_base.as_requests)``;

fun beta_norm t = rhs (concl (Conv.QCONV (DEPTH_CONV BETA_CONV) t));
fun exit_closed Exit R p q = beta_norm ``
  !a b. ^R a b /\ ^Exit ^p (SymOK a) /\ b.sym_base.as_pc < LENGTH ^q /\
        EL b.sym_base.as_pc ^q = EL a.sym_base.as_pc ^p ==> ^Exit ^q (SymOK b)``;

(* Closure of the two predicates between programs p and q, with Mark the
   opcodes at which a hand-off relation is supplied and fours the condition
   four clauses, one per hand-off relation. *)
fun closed_between Exit Cond Mark fours p q = beta_norm (list_mk_conj (
  [``!r. ^Exit ^p r ==> sym_terminal r \/ ?a. r = SymOK a``,
   ``!r r'. sym_terminal r /\ sym_result_rel r r' /\ ^Exit ^p r ==> ^Exit ^q r'``,
   ``!a. ^Exit ^p (SymOK a) ==>
         a.sym_base.as_pc < LENGTH ^p /\ ^Mark (EL a.sym_base.as_pc ^p)``] @ fours @
  [``!a b. a.sym_base.as_requests = b.sym_base.as_requests /\ ^Cond a ==> ^Cond b``]));
val Exit_v = ``Exit:asm_inst list -> sym_result -> bool`` and Cond_v = ``Cond:sym_state -> bool``;

(* The merge-jumpdests and finalizer transports hand off at two relations:
   equal up to the pc (the splices) and the label renaming. The mark is
   asm_own_protected_mark (MLOAD, MCOPY, SHA3, CREATE, CREATE2), a constant
   on the read-trace branch, so a free variable of its type here. *)
val pc_rel = ``\a b. b = sym_with_pc b.sym_base.as_pc a``;
fun closed_all_at Exit Cond =
  let val p = ``p:asm_inst list`` and q = ``q:asm_inst list``
  in ``!p q. ^(closed_between Exit Cond ``asm_own_protected_mark``
         [exit_closed Exit pc_rel p q, ``!x y. ^(exit_closed Exit ``rn_rel x y`` p q)``] p q)`` end;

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
  ^(closed_all_at (window_exit_sz ``RQ:call_request list`` ``SZ:bytes32``) ``\a:sym_state. T``)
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
  rpt gen_tac >> strip_tac >>
  gvs[sym_steps_own_one, GREATER_EQ, GSYM NOT_LESS] >>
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
  qpat_assum `b = sym_with_pc _ a` (fn th => fs[GSYM th]) >>
  qpat_assum `sym_step_own q env own (EL a.sym_base.as_pc p) b = _` mp_tac >>
  qpat_assum `EL a.sym_base.as_pc p = _` (PURE_ONCE_REWRITE_TAC o single) >>
  simp[]
QED

Resume asm_own_read_trace_window_closed[rename]:
  rpt gen_tac >> strip_tac >>
  gvs[sym_steps_own_one, GREATER_EQ, GSYM NOT_LESS] >>
  mp_tac (Q.INST [`inst` |-> `EL a.sym_base.as_pc p`] own_create_step_rename) >>
  simp[res_rel_def] >> strip_tac >>
  fs[rn_rel_def, sv_rel_val] >>
  metis_tac[]
QED

Finalise asm_own_read_trace_window_closed

Theorem asm_own_read_trace_protected_closed:
  ^(closed_all_at (protected_exit ``rq:call_request list``)
                  (protected_cond ``rq:call_request list``))
Proof
  rw[] >> gvs[sym_terminal_def] >>
  Cases_on `r'` >> gvs[sym_result_rel_def] >>
  imp_res_tac sym_obs_requests_returndata >> metis_tac[]
QED
