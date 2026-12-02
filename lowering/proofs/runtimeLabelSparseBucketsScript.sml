Theory runtimeLabelSparseBuckets
Ancestors
  moduleLowering list pair

Theorem sparse_buckets_every_items:
  EVERY P sels ==> EVERY (\b. EVERY P (SND b)) (sparse_buckets sels n)
Proof
  strip_tac >>
  pure_rewrite_tac[sparse_buckets_def, EVERY_MAP, combinTheory.o_DEF] >>
  once_rewrite_tac[EVERY_MEM] >>
  qx_gen_tac `bucket` >> Cases_on `bucket` >> simp[] >>
  strip_tac >> irule EVERY_FILTER_IMP >> simp[]
QED
