(* The stack peepholes preserve the bounds of runs reading installed bytes. *)
Theory asmOptWithinPeephole
Ancestors
  asmSpliceWithinOwn asmSpliceOwn asmSplice asmOptOwnPeephole asmOptPeephole
  asmFinalizerPrefixPeephole asmSymSemWithin asmOptimizer asmWf symbolResolve
  list rich_list

Theorem swap_prefix_straight[local]:
  isPREFIX "SWAP" name ==> asm_straight_plain (AsmOp name)
Proof
  strip_tac >> BETA_TAC >> simp[swap_prefix_plain] >>
  conj_tac >> strip_tac >> gvs[] >> EVAL_TAC
QED

Theorem commutative_straight[local]:
  asm_commutative_op (AsmOp name) ==> asm_straight_plain (AsmOp name)
Proof
  strip_tac >> BETA_TAC >> simp[commutative_plain] >>
  conj_tac >> strip_tac >> gvs[asm_commutative_op_def] >> EVAL_TAC
QED

(* Use the exact step counts from the existing own-code window proofs. *)
fun peephole_plain_site pat repl results =
  BETA_TAC >>
  qpat_assum `!pre pat repl post. _ ==> Rel _ _`
    (qspecl_then [`pre`, pat, repl, `rest`] mp_tac) >>
  (impl_tac >-
    (rpt conj_tac
     >- simp[asm_splice_ok_def, is_data_inst_def, asm_label_refs_def,
             asm_inst_size_def, dup2_opcode, DISJ_IMP_THM, FORALL_AND_THM]
     >- simp[] >>
     disch_tac >>
     mp_tac (Q.INST [`pat` |-> pat, `repl` |-> repl, `post` |-> `rest`]
       own_window_straight_prefixes) >>
     (impl_tac >-
       (simp[asm_plain_inst_def, is_data_inst_def,
             swap_prefix_straight, commutative_straight] >>
        rpt gen_tac >> strip_tac >>
        mp_tac (Q.INST [`pfx` |-> `pre`, `sfx` |-> `rest`] results) >> simp[])) >>
     disch_then ACCEPT_TAC)) >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >> disch_then ACCEPT_TAC;

Theorem stack_peephole_opts_plain_for:
  (!p. Rel p p) /\
  (!p q r. Rel p q /\ Rel q r ==> Rel p r) /\
  (!pre pat repl post.
    asm_splice_ok pat repl /\
    (!l. MEM (AsmLabel l) pat ==> ~MEM l (asm_label_refs (pre ++ pat ++ post))) /\
    (asm_static_wf (pre ++ pat ++ post) ==> own_plain_window pre pat repl post) ==>
    Rel (pre ++ pat ++ post) (pre ++ repl ++ post)) ==>
  !p q c. stack_peephole_opts p = SOME (q,c) ==> Rel p q
Proof
  strip_tac >> rpt gen_tac >>
  mp_tac (Q.SPEC `Rel` peephole_walk_relation) >>
  (impl_tac >-
    (rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC
     >- suspend "dup_swap2_swap1"
     >- suspend "dup_swap_pop"
     >- suspend "swap_pop_pop"
     >- suspend "swap_pair"
     >- suspend "swap_comm"
     >- suspend "dup_swap")) >>
  disch_then (qspecl_then [`p`, `[]`, `q`, `c`] mp_tac) >> simp[]
QED

Resume stack_peephole_opts_plain_for[dup_swap2_swap1]:
  rpt gen_tac >>
  peephole_plain_site `[AsmOp "DUP1"; AsmOp "SWAP2"; AsmOp "SWAP1"]`
    `[AsmOp "SWAP1"; AsmOp "DUP2"]` dup1_swap2_swap1_window_results
QED

Resume stack_peephole_opts_plain_for[dup_swap_pop]:
  rpt gen_tac >>
  peephole_plain_site `[AsmOp "DUP1"; AsmOp "SWAP1"; AsmOp "POP"]`
    `[]` dup1_swap1_pop_window_results
QED

Resume stack_peephole_opts_plain_for[swap_pop_pop]:
  rpt gen_tac >>
  peephole_plain_site `[AsmOp "SWAP1"; AsmOp "POP"; AsmOp "POP"]`
    `[AsmOp "POP"; AsmOp "POP"]` swap1_pop_pop_window_results
QED

Resume stack_peephole_opts_plain_for[swap_pair]:
  rpt gen_tac >> strip_tac >>
  peephole_plain_site `[AsmOp name; AsmOp name]` `[]` swap_pair_window_results
QED

Resume stack_peephole_opts_plain_for[swap_comm]:
  rpt gen_tac >> strip_tac >>
  Q.SUBGOAL_THEN `?name. y = AsmOp name` (qx_choose_then `name` SUBST_ALL_TAC)
  >- (Cases_on `y` >> gvs[asm_commutative_op_def]) >>
  peephole_plain_site `[AsmOp "SWAP1"; AsmOp name]` `[AsmOp name]`
    swap1_commutative_window_results
QED

Resume stack_peephole_opts_plain_for[dup_swap]:
  rpt gen_tac >>
  peephole_plain_site `[AsmOp "DUP1"; AsmOp "SWAP1"]` `[AsmOp "DUP1"]`
    dup1_swap1_window_results
QED

Finalise stack_peephole_opts_plain_for

Theorem stack_peephole_opts_within_own:
  stack_peephole_opts p = SOME (q,c) ==> asm_within_own p q
Proof
  mp_tac (BETA_RULE (Q.INST [`Rel` |-> `asm_within_own`] stack_peephole_opts_plain_for)) >>
  (impl_tac >-
    (conj_tac >- MATCH_ACCEPT_TAC (GEN_ALL (BETA_RULE asm_within_own_refl)) >>
     conj_tac >- MATCH_ACCEPT_TAC (GEN_ALL (BETA_RULE asm_within_own_trans)) >>
     MATCH_ACCEPT_TAC (GEN_ALL (BETA_RULE asm_splice_plain_within_own)))) >>
  disch_then (qspecl_then [`p`, `q`, `c`] ACCEPT_TAC)
QED
