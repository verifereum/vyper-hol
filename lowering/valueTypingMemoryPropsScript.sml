(* Word capacity used for memory sizing. *)
Theory valueTypingMemoryProps
Ancestors
  vyperTyping valueEncoding valueEncodingDefs arithmetic list vfmConstants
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
