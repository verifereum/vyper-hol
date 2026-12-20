Theory rangeEvalSubProofs
Ancestors
  integer_word words

Theorem i2w_sub:
  ∀a b. (i2w a : 256 word) - i2w b = i2w (a - b)
Proof
  simp[wordsTheory.WORD_EQ_SUB_RADD, word_i2w_add]
QED
