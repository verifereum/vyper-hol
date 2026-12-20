Theory intWordArith
Ancestors
  integer words integer_word
Libs
  intLib

Theorem word_i2w_neg:
  -(i2w b : 'a word) = i2w (-b)
Proof
  `i2w (-b) + i2w b = 0w : 'a word` by (
    rewrite_tac[integer_wordTheory.word_i2w_add] >>
    `(-b + b : int) = 0` by intLib.COOPER_TAC >>
    pop_assum (fn th => rewrite_tac[th]) >>
    simp[integer_wordTheory.i2w_def]) >>
  fs[wordsTheory.WORD_SUM_ZERO]
QED

Theorem word_i2w_sub:
  i2w a - i2w b = i2w (a - b) : 'a word
Proof
  rewrite_tac[wordsTheory.word_sub_def, integerTheory.int_sub] >>
  rewrite_tac[GSYM integer_wordTheory.word_i2w_add, word_i2w_neg]
QED
