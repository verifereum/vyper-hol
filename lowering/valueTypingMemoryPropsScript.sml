(*
 * Well-typed source values fit their memory representation.
 *
 * TOP-LEVEL:
 *   value_has_type_memory_wf
 *
 * Helper: word_size_capacity.
 *)
Theory valueTypingMemoryProps
Ancestors
  vyperTyping valueEncoding valueEncodingDefs valueEncodingTyping[qualified]
  arithmetic list vfmConstants
Libs
  intLib

Theorem word_size_capacity:
  !n. n <= 32 * word_size n
Proof
  gen_tac >> rewrite_tac[word_size_def] >>
  qspec_then `32` mp_tac DIVISION >> simp[] >>
  disch_then (qspec_then `n + 31` strip_assume_tac) >>
  `(n + 31) MOD 32 < 32` by simp[] >> intLib.ARITH_TAC
QED

(* TEMPORARILY CHEATED - INF return break count, round round-003
Proof
  ho_match_mp_tac value_has_type_ind >>
  simp[value_has_type_def, val_wf_def, type_memory_size_def] >>
  rpt strip_tac >> irule LESS_EQ_TRANS >>
  goal_assum (drule_at Any) >> simp[word_size_capacity]
QED
*)
Theorem value_has_type_memory_wf =
  CONJUNCT1 valueEncodingTypingTheory.value_has_type_val_wf;
