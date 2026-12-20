Theory createSourceOrderProps
Ancestors compileVyper list

Theorem create_source_order_in_range:
  EVERY (λi. i < LENGTH xs) kws ⇒
  create_source_order kws xs =
    create_positional kws 0 xs ++ MAP (λi. EL i xs) kws
Proof
  strip_tac >>
  `FILTER (λi. i < LENGTH xs) kws = kws` by simp[FILTER_EQ_ID] >>
  simp[create_source_order_def]
QED

Triviality MEM_create_positional:
  ∀xs kws i x. MEM x (create_positional kws i xs) ⇒ MEM x xs
Proof
  Induct >> simp[create_positional_def] >>
  rw[] >> gvs[] >> metis_tac[]
QED

Theorem MEM_create_source_order:
  MEM x (create_source_order kws xs) ⇒ MEM x xs
Proof
  simp[create_source_order_def, MEM_MAP, MEM_FILTER] >>
  metis_tac[MEM_create_positional, MEM_EL]
QED
