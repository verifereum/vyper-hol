(* Protected read/exit traces survive merge-jumpdests label renaming. *)
Theory asmOwnProtectedMergeJumpdests
Ancestors
  asmOptOwnReadTrace asmOwnReadTraceProtected asmOwnReadTraceClosure
  asmOwnProtectedTrace asmSymSem asmSem asmWf asmOptimizer asmIR list

Theorem merge_jumpdests_own_protected_trace_wf:
  !p. asm_static_wf p ==>
    asm_static_wf (FST (merge_jumpdests p)) /\
    !env own rq h start.
      asm_own_protected_trace p env own rq h (sym_init start) ==>
      asm_own_protected_trace (FST (merge_jumpdests p)) env own rq h (sym_init start)
Proof
  gen_tac >> strip_tac >>
  mp_tac (Q.SPEC `p` merge_jumpdests_own_read_trace_wf) >>
  asm_rewrite_tac[] >> strip_tac >> simp[] >> rpt gen_tac >>
  qpat_x_assum `!Exit Cond env own h start. _`
    (qspecl_then [`\(p:asm_inst list) r. ?out. r = SymRevert out /\
                      out.sym_base.as_requests = rq /\ out.sym_base.as_returndata = []`,
                  `\a:sym_state. a.sym_base.as_requests = rq`]
      (mp_tac o Q.SPECL [`env`, `own`, `h`, `start`] o BETA_RULE)) >>
  simp_tac bool_ss [GSYM asm_own_protected_trace_read_trace] >>
  strip_tac >> strip_tac >> first_x_assum irule >>
  conj_tac
  >- ACCEPT_TAC asm_own_read_trace_protected_closed >>
  first_assum ACCEPT_TAC
QED
