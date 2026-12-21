Theory gasEventPaddingCompose
Ancestors
  gasEventPadding gasOracleReplay list rich_list

Theorem gas_event_pad_compose:
  !es src mid tgt extra.
    gas_event_pad del1 es src mid /\
    gas_event_pad del2 (FILTER (\e. ~del1 e) es ++ extra) mid tgt ==>
    gas_event_pad (\e. del1 e \/ del2 e) es src tgt
Proof
  Induct >> simp[gas_event_pad_def] >> rpt gen_tac >>
  Cases_on `del1 h` >> Cases_on `del2 h` >>
  simp[gas_event_pad_def] >> metis_tac[]
QED

Theorem gas_event_pad_exists:
  !es tgt. ?src. gas_event_pad del es src tgt
Proof
  Induct >- simp[gas_event_pad_def] >>
  rpt gen_tac >> Cases_on `del h` >> simp[gas_event_pad_def]
  >- (first_x_assum (qspec_then `tgt` strip_assume_tac) >>
      qexists_tac `0w::src` >> simp[]) >>
  first_x_assum (qspec_then `DROP 1 tgt` strip_assume_tac) >>
  qexists_tac `HD (gas_prefix 1 tgt)::src` >>
  Cases_on `tgt` >> fs[gas_prefix_def]
QED

Theorem gas_event_pad_factor:
  !es src tgt extra.
    gas_event_pad (\e. del1 e \/ del2 e) es src tgt ==>
    ?mid. gas_event_pad del1 es src mid /\
          gas_event_pad del2 (FILTER (\e. ~del1 e) es ++ extra) mid tgt
Proof
  Induct >- simp[gas_event_pad_def, gas_event_pad_exists] >>
  rpt gen_tac >> Cases_on `del1 h` >> Cases_on `del2 h` >>
  simp[gas_event_pad_def]
  >- (strip_tac >> first_x_assum (drule_then (qspec_then `extra` strip_assume_tac)) >>
      qexists_tac `HD (gas_prefix 1 src)::mid` >>
      Cases_on `src` >> fs[gas_prefix_def]) >>
  strip_tac >>
  first_x_assum (drule_then (qspec_then `extra` strip_assume_tac)) >>
  qexists_tac `HD (gas_prefix 1 src)::mid` >>
  Cases_on `src` >> Cases_on `tgt` >> fs[gas_prefix_def]
QED

Theorem gas_event_pad_normal_compose:
  gas_event_pad del1 es src mid /\
  gas_event_pad del2 (FILTER (\e. ~del1 e) es) mid tgt /\
  DROP (LENGTH es) src = DROP (LENGTH (FILTER (\e. ~del1 e) es)) mid /\
  DROP (LENGTH (FILTER (\e. ~del1 e) es)) mid =
    DROP (LENGTH (FILTER (\e. ~del2 e) (FILTER (\e. ~del1 e) es))) tgt ==>
  gas_event_pad (\e. del1 e \/ del2 e) es src tgt /\
  DROP (LENGTH es) src =
    DROP (LENGTH (FILTER (\e. ~(del1 e \/ del2 e)) es)) tgt
Proof
  strip_tac >> conj_tac
  >- metis_tac[gas_event_pad_compose, APPEND_NIL] >>
  fs[FILTER_FILTER, CONJ_COMM]
QED

Theorem gas_event_pad_abort_stretch:
  gas_event_pad del es src tgt ==>
  ?mid. gas_event_pad (\e. F) es src src /\
        gas_event_pad (\e. F) es src mid /\
        gas_event_pad del (es ++ extra) mid tgt
Proof
  strip_tac >>
  `!es src. gas_event_pad (\e. F) es src src` by
    (Induct >> simp[gas_event_pad_def]) >>
  mp_tac (Q.INST [`del1` |-> `\e. F`, `del2` |-> `del`] gas_event_pad_factor) >>
  simp[] >> metis_tac[]
QED

Theorem gas_event_pad_abort_example:
  x <> y ==>
  gas_event_pad (\e. e = x) [x] [] [7w] /\
  gas_event_pad (\e. F) [x] [] [] /\
  gas_event_pad (\e. F) [x] [] [0w;7w] /\
  gas_event_pad (\e. e = x) [x;y] [0w;7w] [7w] /\
  FILTER (\e. e <> x) [x;y] = [y]
Proof
  simp[gas_event_pad_def, gas_prefix_def] >> EVAL_TAC
QED
