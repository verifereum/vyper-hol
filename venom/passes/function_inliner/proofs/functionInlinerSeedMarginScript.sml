Theory functionInlinerSeedMargin
Ancestors
  arithmetic

Theorem inl_decoder_room_from_seed_margin:
  (seed:num) + (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254 /\
  ncompleted <= 2 ** 64 /\ completed_growth <= ncompleted * 2 ** 64 /\
  pending_extend <= 2 ** 128 /\
  fmp_end <= seed + completed_growth + pending_extend ==>
  fmp_end < 2 ** 254
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `ncompleted * 2 ** 64 <= 2 ** 64 * 2 ** 64` by
    (irule LESS_MONO_MULT2 >> simp[]) >>
  decide_tac
QED
