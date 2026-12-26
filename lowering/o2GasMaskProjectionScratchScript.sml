(*
 * Scratch statement: from the stage after the last RemoveUnused back to the
 * source, for one O2 call link.  STATED, NOT PROVED.
 *)
Theory o2GasMaskProjectionScratch
Ancestors
  gasReadingsMaskScratch gasEvents gasEventPadding gasSummary venomExecSemantics venomState
  list rich_list sorting arithmetic gasMaskProjection
  o2GasEventsCausal[qualified] gasEventsFuel[qualified] gasOracleReplay[qualified]
  midRu45Padding[qualified]

(* The gas events, each a function name and an instruction id, of the run of
   fn in X from st with the readings gs. *)
fun events fuel X f st gs lbl = ``
  gas_events_blocks ^fuel ^X ^f
    (^st with <|vs_gas_readings := ^gs; vs_prev_bb := NONE;
                vs_current_bb := ^lbl; vs_inst_idx := 0|>)``;

val src = ``C:venom_context``;
fun source fuel = events fuel src ``fn:ir_function`` ``vs:venom_state``
  ``rs:bytes32 list`` ``lbl:string``;
val fits = ``LIST_REL (\slot v. slot = NONE \/ slot = SOME v)
               (slots:bytes32 option list) raw``;

(* The source readings and target readings the proof picks for one list gobs
   of explicit readings, event by event.  ev fuel rs is the source's events
   on the readings rs, so the next event is read off the readings so far, at
   any fuel that reaches it.  A kept event with a tied slot reads the slot; an
   explicit event without one reads the next of gobs; any other reads 0w.
   Every explicit event uses up one of gobs, every kept event one slot.  The
   target's readings are the kept events' and, past them, the slots'. *)
Definition gas_mask_filling_def:
  gas_mask_filling ev del explicit slots gobs (rs:bytes32 list) 0 =
    (rs, MAP (\slot. case slot of NONE => 0w | SOME v => v) slots) /\
  gas_mask_filling ev del explicit slots gobs rs (SUC k) =
    if ?fuel:num. LENGTH rs < LENGTH (ev fuel rs) then
      let e = EL (LENGTH rs) (ev (@fuel. LENGTH rs < LENGTH (ev fuel rs)) rs);
          tied = (~del e /\ slots <> []);
          v = (if tied /\ HD slots <> NONE then THE (HD slots)
               else if explicit e /\ gobs <> [] then HD gobs else 0w);
          (rs',raw) =
            gas_mask_filling ev del explicit
              (if tied then TL slots else slots)
              (if explicit e then TL gobs else gobs) (rs ++ [v]) k
      in (rs', if tied then v::raw else raw)
    else gas_mask_filling ev del explicit slots gobs (rs ++ [0w]) k
End

val sizes = ``LENGTH (slots:bytes32 option list) = LENGTH (tev:(string # num) list)``;
val kept_events = ``(!rs raw tail k fuel.
     ^fits /\ k <= LENGTH ((markf:bytes32 list -> bool list) rs) /\ k <= LENGTH rs /\
     k <= LENGTH ^(source ``fuel:num``) /\
     gas_event_pad del (TAKE k ^(source ``fuel:num``)) rs (raw ++ tail) ==>
     FILTER (\e. ~del e) (TAKE k ^(source ``fuel:num``)) <<= tev)``;
val marked = ``(!rs. ?fuel.
     MAP explicit (TAKE (MIN (LENGTH ((markf:bytes32 list -> bool list) rs)) (LENGTH rs))
                     ^(source ``fuel:num``)) =
     TAKE (MIN (LENGTH ((markf:bytes32 list -> bool list) rs)) (LENGTH rs)) (markf rs))``;
val one_length = ``(!rs raw k fuel.
     ^fits /\ k <= LENGTH ((markf:bytes32 list -> bool list) rs) /\ k <= LENGTH rs /\
     k <= LENGTH ^(source ``fuel:num``) /\
     gas_event_pad del (TAKE k ^(source ``fuel:num``)) rs raw ==> k <= n)``;
val filled = ``
  gas_mask_filling (\fuel rs. ^(source ``fuel:num``)) del explicit slots gobs
    [] (SUC n) = (rs,raw)``;

Triviality mask_filling_shape:
  !k pre sl gs rs raw.
    gas_mask_filling ev del explicit sl gs pre k = (rs,raw) ==>
    pre <<= rs /\ LENGTH rs = LENGTH pre + k /\
    LIST_REL (\slot w. slot = NONE \/ slot = SOME w) sl raw
Proof
  Induct >> simp[Once gas_mask_filling_def]
  >- (Induct_on `sl` >> simp[] >> Cases_on `h` >> simp[]) >>
  rpt gen_tac >> IF_CASES_TAC >> simp[]
  >- (pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
      last_x_assum drule >> strip_tac >> simp[] >>
      conj_tac >- metis_tac[isPREFIX_TRANS, IS_PREFIX_APPEND1] >>
      Cases_on `sl` >> gvs[] >>
      IF_CASES_TAC >> gvs[] >> Cases_on `h` >> gvs[]) >>
  strip_tac >> last_x_assum drule >> simp[] >>
  metis_tac[isPREFIX_TRANS, IS_PREFIX_APPEND1]
QED

val mask_events = ``\fuel rs. ^(source ``fuel:num``)``;

Triviality mask_filling_next:
  ev = ^mask_events /\ LENGTH pre < LENGTH (ev fuel (pre ++ more)) ==>
  (?f. LENGTH pre < LENGTH (ev f pre)) /\
  EL (LENGTH pre) (ev (@f. LENGTH pre < LENGTH (ev f pre)) pre) =
  EL (LENGTH pre) (ev fuel (pre ++ more))
Proof
  strip_tac >>
  `!f. TAKE (SUC (LENGTH pre)) (ev f (pre ++ more)) =
       TAKE (SUC (LENGTH pre)) (ev f pre)` by
    (gen_tac >>
     mp_tac (Q.INST [`k` |-> `LENGTH (pre:bytes32 list)`, `rs1` |-> `pre ++ more`, `rs2` |-> `pre`,
       `s` |-> `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`]
       o2GasEventsCausalTheory.gas_events_readings_causal) >>
     simp[TAKE_LENGTH_APPEND] >> disch_then (qspec_then `f` ACCEPT_TAC)) >>
  `LENGTH pre < LENGTH (ev fuel pre)` by
    (first_x_assum (qspec_then `fuel` (mp_tac o AP_TERM ``LENGTH : (string # num) list -> num``)) >>
     fs[LENGTH_TAKE_EQ] >> rw[] >> fs[] >> decide_tac) >>
  conj_tac >- metis_tac[] >>
  SELECT_ELIM_TAC >> conj_tac >- metis_tac[] >>
  qx_gen_tac `f` >> strip_tac >>
  `EL (LENGTH pre) (ev fuel (pre ++ more)) = EL (LENGTH pre) (ev fuel pre)` by
    (first_x_assum (qspec_then `fuel` (mp_tac o AP_TERM ``EL (LENGTH (pre:bytes32 list)) : (string # num) list -> string # num``)) >>
     simp[EL_TAKE]) >>
  `!f g. f <= g ==> ?extra. ev g pre = ev f pre ++ extra` by
    (simp[] >> metis_tac[cj 3 gasEventsFuelTheory.gas_events_fuel_extension]) >>
  Cases_on `f <= fuel` >> metis_tac[EL_APPEND1, NOT_LESS_EQUAL, LESS_IMP_LESS_OR_EQ]
QED

Triviality mask_filling_pad_with_tail:
  ev = ^mask_events ==>
  !k pre sl gs rs raw fuel.
    gas_mask_filling ev del explicit sl gs pre k = (rs,raw) ==>
    ?tail. gas_event_pad del (TAKE k (DROP (LENGTH pre) (ev fuel rs)))
      (DROP (LENGTH pre) rs) (raw ++ tail)
Proof
  strip_tac >> Induct >- simp[gas_event_pad_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `DROP (LENGTH pre) (ev fuel rs)` >- simp[gas_event_pad_def] >>
  rename1 `DROP (LENGTH pre) (ev fuel rs) = e::es` >>
  `LENGTH pre < LENGTH (ev fuel rs)` by metis_tac[DROP_EQ_NIL, NOT_LESS, list_distinct] >>
  `(?f. LENGTH pre < LENGTH (ev f pre)) /\
   EL (LENGTH pre) (ev (@f. LENGTH pre < LENGTH (ev f pre)) pre) = e` by
    (`?more. rs = pre ++ more` by metis_tac[mask_filling_shape, IS_PREFIX_APPEND] >>
     `EL (LENGTH pre) (ev fuel rs) = e` by metis_tac[HD_DROP, HD] >>
     qpat_x_assum `rs = pre ++ more` SUBST_ALL_TAC >> mp_tac mask_filling_next >> simp[]) >>
  qpat_x_assum `ev = _` (K ALL_TAC) >>
  SUBGOAL_THEN ``?f. LENGTH pre < LENGTH ((ev:num -> bytes32 list -> (string # num) list) f pre)`` ASSUME_TAC >- metis_tac[] >>
  qpat_x_assum `gas_mask_filling _ _ _ _ _ _ (SUC k) = _` mp_tac >>
  simp[Once gas_mask_filling_def] >> pairarg_tac >> simp[] >> strip_tac >>
  qpat_x_assum `EL _ _ = e` (K ALL_TAC) >> gvs[] >>
  qmatch_asmsub_abbrev_tac `pre ++ [w]` >>
  `DROP (LENGTH (pre ++ [w])) (ev fuel rs) = es` by
    simp[GSYM ADD1, DROP_SUC] >>
  `?rest. DROP (LENGTH pre) rs = w::rest` by
    (drule mask_filling_shape >> simp[IS_PREFIX_APPEND] >>
     metis_tac[APPEND_ASSOC, APPEND, DROP_LENGTH_APPEND]) >>
  last_x_assum drule >> disch_then (qspec_then `fuel` strip_assume_tac) >>
  `DROP (LENGTH (pre ++ [w])) rs = rest` by simp[GSYM ADD1,DROP_SUC] >>
  fs[gas_event_pad_def, ADD1] >>
  Cases_on `del e` >> fs[] >- metis_tac[] >>
  Cases_on `sl` >> fs[]
  >- (`raw' = []` by metis_tac[mask_filling_shape, LIST_REL_NIL] >>
      qexists_tac `w::tail` >> qpat_x_assum `gas_event_pad _ _ _ _` mp_tac >>
      simp[gasOracleReplayTheory.gas_prefix_def]) >>
  qexists_tac `tail` >> qpat_x_assum `gas_event_pad _ _ _ _` mp_tac >>
  simp[gasOracleReplayTheory.gas_prefix_def, Abbr `w`]
QED

Triviality mask_pad_trim:
  !es src raw tail.
    LENGTH (FILTER (\e. ~del e) es) <= LENGTH raw /\
    gas_event_pad del es src (raw ++ tail) ==>
    gas_event_pad del es src raw
Proof
  Induct >> simp[gas_event_pad_def] >> rpt gen_tac >>
  Cases_on `del h` >> simp[gas_event_pad_def]
  >- metis_tac[] >>
  Cases_on `raw` >> simp[gasOracleReplayTheory.gas_prefix_def] >> metis_tac[]
QED

(* The target readings fit the slots, and the pad holds up to the marks. *)
Theorem gas_mask_filling_pad:
  ^sizes /\ ^kept_events /\ ^filled ==>
  LENGTH rs = SUC n /\ ^fits /\
  !k fuel.
    k <= SUC n /\ k <= LENGTH (markf rs) /\
    k <= LENGTH ^(source ``fuel:num``) ==>
    gas_event_pad del (TAKE k ^(source ``fuel:num``)) rs raw
Proof
  strip_tac >> drule mask_filling_shape >> simp[] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `ev = ^mask_events` >>
  `?tail. gas_event_pad del (TAKE (SUC n) (ev fuel rs)) rs (raw ++ tail)` by
    (mp_tac (Q.INST [`ev` |-> `ev`] mask_filling_pad_with_tail) >>
     impl_tac >- simp[Abbr `ev`] >>
     disch_then (qspecl_then [`SUC n`,`[]`,`slots`,`gobs`,`rs`,`raw`,`fuel`] mp_tac) >>
     simp[Abbr `ev`]) >>
  `gas_event_pad del (TAKE k (ev fuel rs)) rs (raw ++ tail)` by
    (irule midRu45PaddingTheory.gas_event_pad_prefix >>
     qexists_tac `TAKE (SUC n) (ev fuel rs)` >> simp[] >>
     simp[IS_PREFIX_APPEND] >> qexists_tac `DROP k (TAKE (SUC n) (ev fuel rs))` >>
     metis_tac[TAKE_DROP,TAKE_TAKE_T]) >>
  `FILTER (\e. ~del e) (TAKE k (ev fuel rs)) <<= tev` by
    (qpat_x_assum `!rs raw tail k fuel. _`
       (qspecl_then [`rs`,`raw`,`tail`,`k`,`fuel`] mp_tac) >>
     fs[Abbr `ev`]) >>
  fs[Abbr `ev`] >> irule mask_pad_trim >>
  metis_tac[IS_PREFIX_LENGTH, LIST_REL_LENGTH]
QED

Triviality mask_filling_take_observed:
  ev = ^mask_events ==>
  !k pre sl gs rs raw rs0 raw0 m j fuel.
    gas_mask_filling ev del explicit sl gs pre k = (rs,raw) /\
    gas_mask_filling ev del explicit sl (TAKE j gs) pre k = (rs0,raw0) /\
    m <= k /\ m <= LENGTH (DROP (LENGTH pre) (ev fuel rs)) /\
    LENGTH (FILTER explicit (TAKE m (DROP (LENGTH pre) (ev fuel rs)))) <= j ==>
    TAKE (LENGTH pre + m) rs0 = TAKE (LENGTH pre + m) rs
Proof
  strip_tac >> Induct
  >- (rpt gen_tac >> strip_tac >>
      `m = 0` by decide_tac >> fs[] >>
      metis_tac[mask_filling_shape, IS_PREFIX_IMP_TAKE]) >>
  rpt gen_tac >> strip_tac >> Cases_on `m`
  >- (simp[] >> metis_tac[mask_filling_shape, IS_PREFIX_IMP_TAKE]) >>
  Cases_on `DROP (LENGTH pre) (ev fuel rs)`
  >- (qpat_x_assum `ev = _` (K ALL_TAC) >> fs[]) >>
  rename1 `DROP (LENGTH pre) (ev fuel rs) = e::es` >>
  `LENGTH pre < LENGTH (ev fuel rs)` by metis_tac[DROP_EQ_NIL, NOT_LESS, list_distinct] >>
  `(?f. LENGTH pre < LENGTH (ev f pre)) /\
   EL (LENGTH pre) (ev (@f. LENGTH pre < LENGTH (ev f pre)) pre) = e` by
    (`?more. rs = pre ++ more` by metis_tac[mask_filling_shape, IS_PREFIX_APPEND] >>
     `EL (LENGTH pre) (ev fuel rs) = e` by metis_tac[HD_DROP, HD] >>
     qpat_x_assum `rs = pre ++ more` SUBST_ALL_TAC >> mp_tac mask_filling_next >> simp[]) >>
  qpat_x_assum `ev = _` (K ALL_TAC) >>
  `explicit e ==> j <> 0` by (strip_tac >> fs[] >> decide_tac) >>
  `explicit e ==> ((TAKE j gs = [] <=> gs = []) /\ HD (TAKE j gs) = HD gs /\
                  TL (TAKE j gs) = TAKE (j - 1) (TL gs))` by
    (strip_tac >> Cases_on `j` >- fs[] >> Cases_on `gs` >> simp[]) >>
  qabbrev_tac `sl' = if ~del e /\ sl <> [] then TL sl else sl` >>
  qabbrev_tac `gs' = if explicit e then TL gs else gs` >>
  qabbrev_tac `j' = if explicit e then j - 1 else j` >>
  qabbrev_tac `w = if (~del e /\ sl <> []) /\ HD sl <> NONE then THE (HD sl)
                   else if explicit e /\ gs <> [] then HD gs else 0w` >>
  `(if explicit e then TL (TAKE j gs) else TAKE j gs) = TAKE j' gs'` by
    (Cases_on `explicit e` >> fs[Abbr `j'`, Abbr `gs'`]) >>
  `(if (~del e /\ sl <> []) /\ HD sl <> NONE then THE (HD sl)
    else if explicit e /\ TAKE j gs <> [] then HD (TAKE j gs) else 0w) = w` by
    (Cases_on `explicit e` >> fs[Abbr `w`]) >>
  SUBGOAL_THEN ``?f. LENGTH pre < LENGTH ((ev:num -> bytes32 list -> (string # num) list) f pre)`` ASSUME_TAC
  >- metis_tac[] >>
  qpat_x_assum `gas_mask_filling _ _ _ _ (TAKE _ _) _ (SUC _) = _` mp_tac >>
  qpat_x_assum `gas_mask_filling _ _ _ _ gs _ (SUC _) = _` mp_tac >>
  simp[Once gas_mask_filling_def] >> pairarg_tac >> simp[] >> strip_tac >>
  simp[Once gas_mask_filling_def] >> pairarg_tac >> simp[] >> strip_tac >>
  qpat_x_assum `EL _ _ = e` (K ALL_TAC) >> gvs[] >>
  qmatch_asmsub_abbrev_tac `pre ++ [reading]` >>
  `DROP (LENGTH (pre ++ [reading])) (ev fuel rs) = es` by simp[GSYM ADD1,DROP_SUC] >>
  rename1 `gas_mask_filling _ _ _ _ gs' _ k = (rs,r1)` >>
  rename1 `gas_mask_filling _ _ _ _ (TAKE _ _) _ k = (rs0,r0)` >>
  last_x_assum (qspecl_then
    [`pre ++ [reading]`,`sl'`,`gs'`,`rs`,`r1`,`rs0`,`r0`,`n`,`j'`,`fuel`] mp_tac) >>
  simp[ADD_CLAUSES, ADD1] >> impl_tac >> simp[] >>
  qpat_x_assum `DROP (LENGTH (pre ++ [reading])) _ = es`
    (mp_tac o AP_TERM ``LENGTH : (string # num) list -> num``) >>
  simp[] >> strip_tac >>
  Cases_on `explicit e` >> fs[Abbr `j'`] >> decide_tac
QED

Theorem mask_filling_take_next:
  ev = ^mask_events /\
  gas_mask_filling ev del explicit slots gobs [] k = (rs,raw) /\
  gas_mask_filling ev del explicit slots (TAKE j gobs) [] k = (rs0,raw0) /\
  i < k /\ i < LENGTH (ev fuel rs) /\
  j = LENGTH (FILTER explicit (TAKE i (ev fuel rs))) ==>
  TAKE (SUC i) (ev fuel rs0) = TAKE (SUC i) (ev fuel rs)
Proof
  strip_tac >>
  `TAKE i rs0 = TAKE i rs` by
    (mp_tac (Q.INST [`ev` |-> `ev`] mask_filling_take_observed) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`k`,`[]`,`slots`,`gobs`,`rs`,`raw`,
                              `rs0`,`raw0`,`i`,`j`,`fuel`] mp_tac) >>
     simp[] >> impl_tac >> gvs[] >> decide_tac) >>
  mp_tac (Q.INST [`k` |-> `i`, `rs1` |-> `rs0`, `rs2` |-> `rs`,
    `s` |-> `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`]
    o2GasEventsCausalTheory.gas_events_readings_causal) >>
  simp[]
QED

Triviality mask_slots_at_rank:
  !j pre gobs kept_values t.
    j < LENGTH gobs /\ mask (pre ++ TAKE j gobs) /\
    t = LENGTH (FILTER I (GENLIST (\q. mask (pre ++ TAKE q gobs)) j)) /\
    t < LENGTH kept_values ==>
    EL j (gas_mask_slots mask pre kept_values gobs) = SOME (EL t kept_values)
Proof
  Induct
  >- (rpt gen_tac >> Cases_on `gobs` >> Cases_on `kept_values` >> simp[gas_mask_slots_def]) >>
  rpt gen_tac >> Cases_on `gobs` >> Cases_on `kept_values` >> simp[] >>
  rename1 `gas_mask_slots mask pre (v::ks) (g::gs)` >>
  qabbrev_tac `prev_count = LENGTH (FILTER I (GENLIST (\q. mask (pre ++ g::TAKE q gs)) j))` >>
  `LENGTH (FILTER I (GENLIST (\q. mask (pre ++ TAKE q (g::gs))) (SUC j))) =
   (if mask pre then SUC prev_count else prev_count)` by
    (PURE_ONCE_REWRITE_TAC [GENLIST_CONS] >>
     Cases_on `mask pre` >> simp[combinTheory.o_DEF,Abbr `prev_count`]) >>
  Cases_on `mask pre` >> simp[Once gas_mask_slots_def] >> strip_tac >>
  qpat_x_assum `!pre gobs kept_values t. _`
    (qspecl_then [`pre ++ [g]`,`gs`,
       `if mask pre then ks else v::ks`,`prev_count`] mp_tac) >>
  `!xs. (pre ++ [g]) ++ xs = pre ++ g::xs` by
    (PURE_REWRITE_TAC [GSYM APPEND_ASSOC,APPEND] >> simp[]) >>
  asm_rewrite_tac[] >> fs[Abbr `prev_count`]
QED

Triviality mask_tied_value_at_rank:
  LENGTH (tev:(string # num) list) = LENGTH slots /\ pos < LENGTH tev /\
  explicit (EL pos tev) /\ IS_SOME (EL pos slots) /\
  kept_values = MAP THE (FILTER IS_SOME
       (MAP SND (FILTER (\(e,sl). explicit e) (ZIP (tev,slots))))) /\
  t = LENGTH (FILTER IS_SOME
       (MAP SND (FILTER (\(e,sl). explicit e) (TAKE pos (ZIP (tev,slots)))))) ==>
  t < LENGTH kept_values /\ EL t kept_values = THE (EL pos slots)
Proof
  strip_tac >>
  `ZIP (tev,slots) = TAKE pos (ZIP (tev,slots)) ++
     (EL pos tev,EL pos slots)::DROP (pos + 1) (ZIP (tev,slots))` by
    (`pos < LENGTH (ZIP (tev,slots))` by simp[] >>
     qpat_assum `pos < LENGTH (ZIP _)` (mp_tac o MATCH_MP DROP_EL_CONS) >>
     simp[EL_ZIP] >> metis_tac[TAKE_DROP,APPEND,APPEND_ASSOC]) >>
  qpat_x_assum `kept_values = _` mp_tac >>
  qpat_assum `ZIP _ = TAKE _ _ ++ _`
    (fn th => CONV_TAC (LAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [th])))) >>
  simp[FILTER_APPEND, MAP_APPEND, EL_APPEND_EQN]
QED

Triviality mask_kept_index:
  i < LENGTH es /\ ~del (EL i es) /\ FILTER (\e. ~del e) es <<= tev /\
  pos = LENGTH (FILTER (\e. ~del e) (TAKE i es)) ==>
  pos < LENGTH tev /\ EL pos tev = EL i es
Proof
  simp[IS_PREFIX_APPEND] >> strip_tac >>
  `es = TAKE i es ++ EL i es :: DROP (i + 1) es` by metis_tac[TAKE_DROP,DROP_EL_CONS,APPEND,APPEND_ASSOC] >>
  qpat_x_assum `tev = _` mp_tac >>
  qpat_assum `es = TAKE _ _ ++ _`
    (fn th => CONV_TAC (LAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [th])))) >>
  strip_tac >> simp[FILTER_APPEND, EL_APPEND_EQN]
QED

Triviality mask_explicit_rank_unique:
  i < LENGTH es /\ h < LENGTH es /\ explicit (EL i es) /\ explicit (EL h es) /\
  LENGTH (FILTER explicit (TAKE i es)) = LENGTH (FILTER explicit (TAKE h es)) ==>
  i = h
Proof
  `!a b. a < b /\ b < LENGTH es /\ explicit (EL a es) ==>
     LENGTH (FILTER explicit (TAKE a es)) < LENGTH (FILTER explicit (TAKE b es))` by
    (rpt strip_tac >>
     `SUC a + (b - SUC a) = b /\ a < LENGTH es` by decide_tac >>
     `TAKE b es = TAKE (SUC a) es ++ TAKE (b - SUC a) (DROP (SUC a) es)` by metis_tac[TAKE_SUM] >>
     qpat_x_assum `TAKE b es = _` SUBST1_TAC >>
     simp[TAKE_SUC_BY_TAKE,SNOC_APPEND,FILTER_APPEND]) >>
  strip_tac >> Cases_on `i = h` >> simp[] >>
  metis_tac[LESS_CASES_IMP,prim_recTheory.LESS_REFL]
QED

Triviality mask_replay_tied_event:
  ev = ^mask_events /\
  gas_mask_filling ev del explicit slots gobs [] k = (rs,raw) /\
  gas_mask_filling ev del explicit slots (TAKE j gobs) [] k = (rs0,raw0) /\
  i < k /\ i < LENGTH (ev fuel rs) /\ explicit (EL i (ev fuel rs)) /\
  j = LENGTH (FILTER explicit (TAKE i (ev fuel rs))) /\
  pos = LENGTH (FILTER (\e. ~del e) (TAKE i (ev fuel rs))) /\
  (~del (EL i (ev fuel rs)) ==> pos < LENGTH slots) ==>
  ((?f h. h < k /\ h < LENGTH (ev f rs0) /\
      LENGTH (FILTER explicit (TAKE h (ev f rs0))) = j /\
      explicit (EL h (ev f rs0)) /\ ~del (EL h (ev f rs0)) /\
      LENGTH (FILTER (\e. ~del e) (TAKE h (ev f rs0))) < LENGTH slots /\
      IS_SOME (EL (LENGTH (FILTER (\e. ~del e) (TAKE h (ev f rs0)))) slots)) <=>
   ~del (EL i (ev fuel rs)) /\ IS_SOME (EL pos slots))
Proof
  strip_tac >>
  `TAKE (SUC i) (ev fuel rs0) = TAKE (SUC i) (ev fuel rs)` by
    (irule mask_filling_take_next >> metis_tac[]) >>
  `i < LENGTH (ev fuel rs0)` by
    (pop_assum (mp_tac o AP_TERM ``LENGTH : (string # num) list -> num``) >>
     fs[LENGTH_TAKE_EQ] >> rw[] >> fs[] >> decide_tac) >>
  `TAKE i (ev fuel rs0) = TAKE i (ev fuel rs) /\
   EL i (ev fuel rs0) = EL i (ev fuel rs)` by
    metis_tac[TAKE_TAKE_T, LESS_EQ_SUC_REFL,EL_TAKE,DECIDE ``i < SUC i``] >>
  `!a b. a <= b ==> ev a rs0 <<= ev b rs0` by
    (simp[IS_PREFIX_APPEND] >> metis_tac[cj 3 gasEventsFuelTheory.gas_events_fuel_extension]) >>
  qpat_x_assum `ev = _` (K ALL_TAC) >>
  eq_tac >| [
    rpt strip_tac >>
    qabbrev_tac `es = ev (MAX fuel f) rs0` >>
    `ev fuel rs0 <<= es /\ ev f rs0 <<= es` by simp[Abbr `es`,MAX_DEF] >>
    `!g q. ev g rs0 <<= es /\ q < LENGTH (ev g rs0) ==>
          q < LENGTH es /\ EL q es = EL q (ev g rs0) /\
          TAKE q es = TAKE q (ev g rs0)` by
       (simp[IS_PREFIX_APPEND] >> rpt strip_tac >> simp[EL_APPEND1,TAKE_APPEND1]) >>
    `i = h` by metis_tac[mask_explicit_rank_unique] >> metis_tac[],
    strip_tac >> map_every qexists_tac [`fuel`,`i`] >> simp[] >> metis_tac[]
  ]
QED

Triviality mask_tied_count:
  LENGTH tev = LENGTH slots /\ FILTER (\e. ~del e) es <<= tev /\
  (!q. q < LENGTH es /\ explicit (EL q es) ==>
    (test (LENGTH (FILTER explicit (TAKE q es))) <=>
     ~del (EL q es) /\
     IS_SOME (EL (LENGTH (FILTER (\e. ~del e) (TAKE q es))) slots))) ==>
  !i. i <= LENGTH es ==>
    LENGTH (FILTER I (GENLIST test (LENGTH (FILTER explicit (TAKE i es))))) =
    LENGTH (FILTER IS_SOME (MAP SND (FILTER (\(e,sl). explicit e)
      (TAKE (LENGTH (FILTER (\e. ~del e) (TAKE i es))) (ZIP (tev,slots))))))
Proof
  strip_tac >> Induct >> simp[] >> strip_tac >>
  `i < LENGTH es` by decide_tac >>
  `TAKE (SUC i) es = SNOC (EL i es) (TAKE i es)` by simp[TAKE_SUC_BY_TAKE] >>
  `i <= LENGTH es` by decide_tac >>
  qabbrev_tac `pos = LENGTH (FILTER (\e. ~del e) (TAKE i es))` >>
  `~del (EL i es) ==> pos < LENGTH tev /\ EL pos tev = EL i es` by
    (simp[Abbr `pos`] >> metis_tac[mask_kept_index]) >>
  Cases_on `del (EL i es)` >> Cases_on `explicit (EL i es)` >> res_tac >>
  fs[FILTER_SNOC,GENLIST,SNOC_APPEND,FILTER_APPEND,combinTheory.I_THM,GSYM ADD1,Abbr `pos`,
     TAKE_SUC_BY_TAKE,EL_ZIP,MAP_APPEND] >> IF_CASES_TAC >> simp[]
QED

Triviality mask_filling_step:
  ev = ^mask_events /\
  gas_mask_filling ev del explicit sl gs pre (SUC k) = (rs,raw) /\
  LENGTH pre < LENGTH (ev fuel rs) /\ e = EL (LENGTH pre) (ev fuel rs) /\
  w = (if ~del e /\ sl <> [] /\ HD sl <> NONE then THE (HD sl)
       else if explicit e /\ gs <> [] then HD gs else 0w) ==>
  ?rest. gas_mask_filling ev del explicit
    (if del e then sl else DROP 1 sl) (if explicit e then TL gs else gs)
    (pre ++ [w]) k = (rs,rest) /\ EL (LENGTH pre) rs = w
Proof
  strip_tac >>
  `(?f. LENGTH pre < LENGTH (ev f pre)) /\
   EL (LENGTH pre) (ev (@f. LENGTH pre < LENGTH (ev f pre)) pre) = e` by
    (`?more. rs = pre ++ more` by metis_tac[mask_filling_shape,IS_PREFIX_APPEND] >>
     mp_tac (Q.INST [`more` |-> `more`] mask_filling_next) >> metis_tac[]) >>
  qpat_x_assum `ev = _` (K ALL_TAC) >>
  SUBGOAL_THEN ``?f. LENGTH pre < LENGTH ((ev:num -> bytes32 list -> (string # num) list) f pre)`` ASSUME_TAC
  >- metis_tac[] >>
  qpat_x_assum `gas_mask_filling _ _ _ _ _ _ (SUC _) = _` mp_tac >>
  simp[Once gas_mask_filling_def] >> pairarg_tac >> simp[] >> strip_tac >>
  qpat_x_assum `EL _ (ev (@f. _) _) = e` (K ALL_TAC) >>
  `(if ~del e /\ sl <> [] then TL sl else sl) = (if del e then sl else DROP 1 sl)` by
    (Cases_on `sl` >> Cases_on `del e` >> simp[]) >>
  gvs[] >> first_assum (strip_assume_tac o MATCH_MP mask_filling_shape) >>
  qpat_x_assum `pre ++ [_] <<= rs` (strip_assume_tac o REWRITE_RULE [IS_PREFIX_APPEND]) >>
  qexists_tac `raw'` >> fs[CONJ_ASSOC] >>
  qpat_assum `rs = _` (fn th => CONV_TAC (LAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [th])))) >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC,APPEND] >> simp[EL_LENGTH_APPEND]
QED

Triviality mask_filling_cut:
  ev = ^mask_events ==>
  !i k pre sl gs rs raw fuel.
    i <= k /\ i <= LENGTH (DROP (LENGTH pre) (ev fuel rs)) /\
    LENGTH (FILTER explicit (TAKE i (DROP (LENGTH pre) (ev fuel rs)))) <= LENGTH gs /\
    gas_mask_filling ev del explicit sl gs pre k = (rs,raw) ==>
    FST (gas_mask_filling ev del explicit
      (DROP (LENGTH (FILTER (\e. ~del e) (TAKE i (DROP (LENGTH pre) (ev fuel rs))))) sl)
      (DROP (LENGTH (FILTER explicit (TAKE i (DROP (LENGTH pre) (ev fuel rs))))) gs)
      (TAKE (LENGTH pre + i) rs) (k-i)) = rs
Proof
  strip_tac >> Induct
  >- (simp[] >> rpt strip_tac >> drule mask_filling_shape >> strip_tac >>
      `TAKE (LENGTH pre) rs = pre` by metis_tac[IS_PREFIX_IMP_TAKE] >> simp[]) >>
  rpt gen_tac >> Cases_on `k` >> simp_tac (srw_ss()) [] >> strip_tac >>
  rename1 `gas_mask_filling _ _ _ _ _ _ (SUC k) = _` >>
  Cases_on `DROP (LENGTH pre) (ev fuel rs)` >- fs[] >>
  rename1 `DROP (LENGTH pre) (ev fuel rs) = e::es` >>
  `LENGTH pre < LENGTH (ev fuel rs) /\ e = EL (LENGTH pre) (ev fuel rs)` by
    metis_tac[DROP_EQ_NIL,NOT_LESS,list_distinct,HD_DROP,HD] >>
  qabbrev_tac `w = if ~del e /\ sl <> [] /\ HD sl <> NONE then THE (HD sl)
                   else if explicit e /\ gs <> [] then HD gs else 0w` >>
  `?rest. gas_mask_filling ev del explicit
      (if del e then sl else DROP 1 sl) (if explicit e then TL gs else gs)
      (pre ++ [w]) k = (rs,rest)` by
    (mp_tac (Q.INST [`w` |-> `w`] mask_filling_step) >>
     fs[Abbr `w`] >> disch_then (qx_choose_then `rest` strip_assume_tac) >> qexists_tac `rest` >> simp[]) >>
  qpat_x_assum `ev = _` (K ALL_TAC) >>
  `DROP (LENGTH (pre ++ [w])) (ev fuel rs) = es` by simp[GSYM ADD1,DROP_SUC] >>
  rename1 `gas_mask_filling _ _ _ _ _ (pre ++ [w]) k = (rs,rest)` >>
  last_x_assum (qspecl_then [`k`,`pre ++ [w]`,`if del e then sl else DROP 1 sl`,
                            `if explicit e then TL gs else gs`,`rs`,`rest`,`fuel`] mp_tac) >>
  qpat_x_assum `e = EL _ _` SUBST_ALL_TAC >>
  Cases_on `del (EL (LENGTH pre) (ev fuel rs))` >>
  Cases_on `explicit (EL (LENGTH pre) (ev fuel rs))` >> Cases_on `gs` >>
  fs[ADD_CLAUSES,ADD1,DROP_DROP_T] >> decide_tac
QED

Triviality mask_explicit_at_rank:
  i < LENGTH marks /\ EL i marks /\ i < LENGTH rs /\
  j = LENGTH (FILTER I (TAKE i marks)) ==>
  EL j (gas_explicit marks rs) = EL i rs
Proof
  `!ms xs. LENGTH (gas_explicit ms xs) = LENGTH (FILTER I ms)` by
    (Induct >> simp[] >> Cases_on `h` >> Cases_on `xs` >> simp[gas_explicit_cons]) >>
  strip_tac >>
  `marks = TAKE i marks ++ T::DROP (i + 1) marks` by
    (`DROP i marks = T::DROP (i + 1) marks` by simp[DROP_EL_CONS] >> metis_tac[TAKE_DROP]) >>
  qpat_assum `marks = _` (fn th => CONV_TAC (LAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [th])))) >>
  simp[gas_explicit_append,EL_APPEND_EQN] >>
  simp[DROP_EL_CONS,gas_explicit_cons]
QED

(* An explicit event i, at its rank j among the explicit ones.  If it is kept
   and its slot holds a value, the mask picks that value out of the fixed list
   of tied values, and it is the explicit reading of rank j.  Otherwise the
   explicit reading of rank j is the given one.  The mask is the one
   gas_mask_filling_explicit's proof picks; marks is markf rs. *)
Triviality gas_mask_tied_rank:
  ev = ^mask_events /\
  (!pre. mask pre <=>
     ?f h es.
       es = ev f (FST (gas_mask_filling ev del explicit slots pre [] (SUC n))) /\
       h < SUC n /\ h < LENGTH es /\
       LENGTH (FILTER explicit (TAKE h es)) = LENGTH pre /\
       explicit (EL h es) /\ ~del (EL h es) /\
       LENGTH (FILTER (\e. ~del e) (TAKE h es)) < LENGTH slots /\
       IS_SOME (EL (LENGTH (FILTER (\e. ~del e) (TAKE h es))) slots)) /\
  LENGTH slots = LENGTH tev /\ LENGTH gobs = SUC n /\
  gas_mask_filling ev del explicit slots gobs [] (SUC n) = (rs,raw) /\
  LENGTH marks <= n /\ LENGTH marks <= LENGTH (ev fuel rs) /\
  MAP explicit (TAKE (LENGTH marks) (ev fuel rs)) = marks /\
  FILTER (\e. ~del e) (TAKE (LENGTH marks) (ev fuel rs)) <<= tev /\
  i < LENGTH marks /\
  explicit (EL i (ev fuel rs)) /\
  j = LENGTH (FILTER explicit (TAKE i (ev fuel rs))) /\
  pos = LENGTH (FILTER (\e. ~del e) (TAKE i (ev fuel rs))) ==>
  if ~del (EL i (ev fuel rs)) /\ IS_SOME (EL pos slots) then
    EL j (gas_mask_slots mask []
            (MAP THE (FILTER IS_SOME
               (MAP SND (FILTER (\(e,slot). explicit e) (ZIP (tev,slots))))))
            gobs) = EL pos slots /\
    EL j (gas_explicit marks rs) = THE (EL pos slots)
  else EL j (gas_explicit marks rs) = EL j gobs
Proof
  strip_tac >>
  qabbrev_tac `es = TAKE (LENGTH marks) (ev fuel rs)` >>
  `LENGTH es = LENGTH marks` by simp[Abbr `es`,LENGTH_TAKE] >>
  `!q. q < LENGTH es ==> EL q es = EL q (ev fuel rs) /\
                         TAKE q es = TAKE q (ev fuel rs)` by
    simp[Abbr `es`,EL_TAKE,TAKE_TAKE_T] >>
  `!q. q < LENGTH es /\ explicit (EL q es) ==>
    (mask (TAKE (LENGTH (FILTER explicit (TAKE q es))) gobs) <=>
     ~del (EL q es) /\ IS_SOME (EL (LENGTH (FILTER (\e. ~del e) (TAKE q es))) slots))` by
    (rpt strip_tac >>
     qabbrev_tac `rank = LENGTH (FILTER explicit (TAKE q es))` >>
     `rank < LENGTH gobs` by
       (mp_tac (Q.ISPECL [`explicit : (string # num) -> bool`,`TAKE q (es:(string # num) list)`] LENGTH_FILTER_LEQ) >>
        simp[Abbr `rank`,LENGTH_TAKE] >> decide_tac) >>
     Cases_on `gas_mask_filling ev del explicit slots (TAKE rank gobs) [] (SUC n)` >>
     rename1 `gas_mask_filling _ _ _ _ (TAKE rank gobs) _ _ = (rs0,raw0)` >>
     `LENGTH (TAKE rank gobs) = rank /\ q < SUC n /\ q < LENGTH (ev fuel rs)` by
       (qpat_x_assum `ev = _` (K ALL_TAC) >> simp[] >> decide_tac) >>
     `~del (EL q es) ==> LENGTH (FILTER (\e. ~del e) (TAKE q es)) < LENGTH slots` by
       metis_tac[mask_kept_index] >>
     qpat_assum `!pre. mask pre <=> _` (qspec_then `TAKE rank gobs` SUBST1_TAC) >>
     mp_tac (Q.INST [`i` |-> `q`,`j` |-> `rank`,`k` |-> `SUC n`,
        `pos` |-> `LENGTH (FILTER (\e. ~del e) (TAKE q (ev fuel rs)))`] mask_replay_tied_event) >>
     impl_tac >- metis_tac[] >>
     qpat_x_assum `ev = _` (K ALL_TAC) >>
     qpat_assum `!q. q < LENGTH es ==> _` (qspec_then `q` mp_tac) >>
     simp[Abbr `rank`] >> disch_then (CONJUNCTS_THEN (assume_tac o SYM)) >> simp[]) >>
  `i < LENGTH es /\ i < SUC n /\ i < LENGTH (ev fuel rs) /\ j < LENGTH gobs` by
    (mp_tac (Q.ISPECL [`explicit : (string # num) -> bool`,`TAKE i ((ev:num -> bytes32 list -> (string # num) list) fuel rs)`] LENGTH_FILTER_LEQ) >>
     qpat_x_assum `ev = _` (K ALL_TAC) >> simp[LENGTH_TAKE] >> decide_tac) >>
  qabbrev_tac `kept_values = MAP THE (FILTER IS_SOME
      (MAP SND (FILTER (\(e,slot). explicit e) (ZIP (tev,slots)))))` >>
  `~del (EL i (ev fuel rs)) /\ IS_SOME (EL pos slots) ==>
    EL j (gas_mask_slots mask [] kept_values gobs) = EL pos slots` by
    (strip_tac >>
     qabbrev_tac `t = LENGTH (FILTER I (GENLIST (\q. mask (TAKE q gobs)) j))` >>
     `pos < LENGTH tev /\ EL pos tev = EL i es /\ mask (TAKE j gobs)` by
       metis_tac[mask_kept_index] >>
     `t = LENGTH (FILTER IS_SOME (MAP SND (FILTER (\(e,sl). explicit e)
         (TAKE pos (ZIP (tev,slots))))))` by
       (`j = LENGTH (FILTER explicit (TAKE i es)) /\
         pos = LENGTH (FILTER (\e. ~del e) (TAKE i es))` by metis_tac[] >>
        qpat_x_assum `j = LENGTH (FILTER _ (TAKE i (ev fuel rs)))` (K ALL_TAC) >>
        qpat_x_assum `pos = LENGTH (FILTER _ (TAKE i (ev fuel rs)))` (K ALL_TAC) >>
        qpat_x_assum `!q. q < LENGTH es ==> _` (K ALL_TAC) >>
        qpat_x_assum `!pre. mask pre <=> _` (K ALL_TAC) >>
        simp[Abbr `t`] >> irule mask_tied_count >> simp[] >> decide_tac) >>
     `t < LENGTH kept_values /\ EL t kept_values = THE (EL pos slots)` by
       (`explicit (EL pos tev)` by metis_tac[] >>
        irule mask_tied_value_at_rank >> conj_tac >- first_assum ACCEPT_TAC >> qexistsl_tac [`explicit`,`tev`] >>
        simp[Abbr `kept_values`,Abbr `t`]) >>
     `EL j (gas_mask_slots mask [] kept_values gobs) = SOME (EL t kept_values)` by
       (irule mask_slots_at_rank >> qpat_x_assum `!pre. mask pre <=> _` (K ALL_TAC) >>
        qpat_x_assum `j = LENGTH _` (K ALL_TAC) >>
        qpat_x_assum `t = LENGTH _` (K ALL_TAC) >> simp[Abbr `t`]) >>
     Cases_on `EL pos slots` >> fs[]) >>
  `EL j (gas_explicit marks rs) = EL i rs` by
    (irule mask_explicit_at_rank >>
     qpat_x_assum `MAP explicit _ = marks` (SUBST1_TAC o SYM) >>
     qpat_assum `gas_mask_filling _ _ _ _ _ _ _ = (rs,raw)` (mp_tac o MATCH_MP mask_filling_shape) >>
     qpat_x_assum `ev = _` (K ALL_TAC) >> simp[EL_MAP,GSYM MAP_TAKE,FILTER_MAP,combinTheory.I_o_ID]) >>
  `LENGTH (TAKE i rs) = i` by
    (drule mask_filling_shape >> simp[LENGTH_TAKE] >> decide_tac) >>
  `FST (gas_mask_filling ev del explicit (DROP pos slots) (DROP j gobs)
    (TAKE i rs) (SUC n - i)) = rs` by
    (mp_tac (Q.INST [`ev` |-> `ev`] mask_filling_cut) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`i`,`SUC n`,`[]`,`slots`,`gobs`,`rs`,`raw`,`fuel`] mp_tac) >>
     qpat_x_assum `ev = _` (K ALL_TAC) >> simp[] >> decide_tac) >>
  `SUC n - i = SUC (n - i)` by decide_tac >>
  Cases_on `gas_mask_filling ev del explicit (DROP pos slots) (DROP j gobs)
    (TAKE i rs) (SUC (n - i))` >>
  rename1 `gas_mask_filling _ _ _ _ _ _ (SUC _) = (rs_cut,raw_cut)` >>
  `rs_cut = rs` by fs[] >>
  qpat_x_assum `rs_cut = rs` SUBST_ALL_TAC >>
  `~del (EL i (ev fuel rs)) ==> pos < LENGTH slots` by metis_tac[mask_kept_index] >>
  mp_tac (Q.INST [`sl` |-> `DROP pos slots`, `gs` |-> `DROP j gobs`, `raw` |-> `raw_cut`,
    `pre` |-> `TAKE i rs`, `k` |-> `n - i`, `e` |-> `EL i (ev fuel rs)`,
    `w` |-> `if ~del (EL i (ev fuel rs)) /\ IS_SOME (EL pos slots)
             then THE (EL pos slots) else EL j gobs`] mask_filling_step) >>
  impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     qpat_x_assum `ev = _` (K ALL_TAC) >> Cases_on `del (EL i (ev fuel rs))` >>
     fs[HD_DROP,DROP_EQ_NIL,optionTheory.IS_SOME_EQ_NOT_NONE]) >>
  qpat_x_assum `ev = _` (K ALL_TAC) >>
  strip_tac >> qpat_x_assum `EL (LENGTH (TAKE i rs)) rs = _` mp_tac >>
  IF_CASES_TAC >> fs[Abbr `kept_values`]
QED

(* The explicit readings are the given ones.  One mask and one list of tied
   values, the slots of tev's explicit events in order, serve every gobs. *)
Theorem gas_mask_filling_explicit:
  ^sizes /\ ^kept_events /\ ^marked /\ ^one_length ==>
  ?mask. !gobs tail rs raw.
    LENGTH gobs = SUC n /\
    LIST_REL (\sl w. sl = NONE \/ sl = SOME w)
      (gas_mask_slots mask []
         (MAP THE (FILTER IS_SOME
            (MAP SND (FILTER (\(e,slot). explicit e) (ZIP (tev,slots))))))
         gobs) gobs /\
    ^filled ==>
    gas_explicit (markf rs) rs <<= gobs ++ tail
Proof
  strip_tac >> qabbrev_tac `ev = ^mask_events` >>
  qabbrev_tac `mask = \pre.
    ?f i. let rs0 = FST (gas_mask_filling ev del explicit slots pre [] (SUC n));
              es = ev f rs0; e = EL i es;
              j = LENGTH (FILTER (\e. ~del e) (TAKE i es))
          in i < SUC n /\ i < LENGTH es /\
             LENGTH (FILTER explicit (TAKE i es)) = LENGTH pre /\
             explicit e /\ ~del e /\ j < LENGTH slots /\ IS_SOME (EL j slots)` >>
  qexists_tac `mask` >>
  rpt gen_tac >> strip_tac >>
  `LENGTH rs = SUC n /\ ^fits /\
   !k fuel. k <= SUC n /\ k <= LENGTH (markf rs) /\ k <= LENGTH (ev fuel rs) ==>
     gas_event_pad del (TAKE k (ev fuel rs)) rs raw` by
    (simp[Abbr `ev`] >>
     mp_tac gas_mask_filling_pad >> fs[] >> metis_tac[]) >>
  qpat_x_assum `!rs. ?fuel. _` (qspec_then `rs` strip_assume_tac) >>
  qabbrev_tac `m = MIN (LENGTH (markf rs)) (LENGTH rs)` >>
  `m <= LENGTH (markf rs) /\ m <= SUC n` by simp[Abbr `m`, MIN_DEF] >>
  `MAP explicit (TAKE m (ev fuel rs)) = TAKE m (markf rs)` by fs[Abbr `ev`] >>
  `m <= LENGTH (ev fuel rs)` by
    (pop_assum (mp_tac o AP_TERM ``LENGTH : bool list -> num``) >>
     simp[LENGTH_TAKE_EQ] >> rw[] >> fs[] >> decide_tac) >>
  `gas_event_pad del (TAKE m (ev fuel rs)) rs raw` by metis_tac[] >>
  `m <= n` by
    (qpat_x_assum `!rs raw k fuel. _` (qspecl_then [`rs`,`raw`,`m`,`fuel`] mp_tac) >>
     fs[Abbr `ev`]) >>
  `m = LENGTH (markf rs)` by (fs[Abbr `m`, MIN_DEF] >> decide_tac) >>
  `FILTER (\e. ~del e) (TAKE m (ev fuel rs)) <<= tev` by
    (qpat_x_assum `!rs raw tail k fuel. _`
       (qspecl_then [`rs`,`raw`,`[]`,`m`,`fuel`] mp_tac) >>
     fs[Abbr `ev`]) >>
  qabbrev_tac `ke = FILTER (\e. ~del e) (TAKE m (ev fuel rs))` >>
  `LENGTH ke <= LENGTH tev /\ ke = TAKE (LENGTH ke) tev` by
    metis_tac[IS_PREFIX_LENGTH, IS_PREFIX_IMP_TAKE] >>
  `ZIP (ke, TAKE (LENGTH ke) slots) <<= ZIP (tev,slots)` by
    (qpat_assum `ke = TAKE _ _` (fn th => PURE_ONCE_REWRITE_TAC[th]) >>
     simp[LENGTH_TAKE, ZIP_TAKE, IS_PREFIX_EQ_TAKE'] >> qexists_tac `LENGTH ke` >> simp[]) >>
  `MAP THE (FILTER IS_SOME (MAP SND
     (FILTER (\(e,slot). explicit e) (ZIP (ke, TAKE (LENGTH ke) slots))))) <<=
   MAP THE (FILTER IS_SOME (MAP SND
     (FILTER (\(e,slot). explicit e) (ZIP (tev, slots)))))` by
    (qpat_x_assum `ZIP _ <<= ZIP _` (mp_tac o REWRITE_RULE[IS_PREFIX_APPEND]) >>
     strip_tac >> simp[FILTER_APPEND, MAP_APPEND]) >>
  qabbrev_tac `obs = gas_explicit (markf rs) rs` >>
  `LENGTH obs <= LENGTH gobs` by
    (simp[Abbr `obs`, gas_explicit_def] >>
     irule LESS_EQ_TRANS >>
     qexists_tac `LENGTH (ZIP (markf rs,gasOracleReplay$gas_prefix (LENGTH (markf rs)) rs))` >>
     simp[LENGTH_FILTER_LEQ] >> decide_tac) >>
  `!j. j < LENGTH obs ==> EL j obs = EL j gobs` suffices_by
    (strip_tac >> simp[IS_PREFIX_EQ_TAKE'] >>
     qexists_tac `LENGTH obs` >>
     simp[LIST_EQ_REWRITE, LENGTH_TAKE, EL_TAKE, EL_APPEND1]) >>
  qx_gen_tac `j` >> strip_tac >>
  `LENGTH (TAKE j gobs) = j` by (simp[] >> decide_tac) >>
  qabbrev_tac `zs = ZIP (markf rs, TAKE m rs)` >>
  `LENGTH zs = m /\ MAP FST zs = MAP explicit (TAKE m (ev fuel rs))` by
    simp[Abbr `zs`, MAP_ZIP, TAKE_LENGTH_ID] >>
  `obs = MAP SND (FILTER FST zs)` by
    simp[Abbr `obs`, Abbr `zs`, gas_explicit_def,
         gasOracleReplayTheory.gas_prefix_def, TAKE_APPEND1] >>
  `!xs j. j < LENGTH (FILTER FST (xs:(bool # bytes32) list)) ==>
    ?i. i < LENGTH xs /\ FST (EL i xs) /\
        j = LENGTH (FILTER FST (TAKE i xs)) /\ EL j (FILTER FST xs) = EL i xs` by
    (Induct >> simp[] >> qx_gen_tac `hd` >> qx_gen_tac `rank` >> Cases_on `FST hd` >> simp[]
     >- (Cases_on `rank` >> simp[] >- (qexists_tac `0` >> simp[]) >>
         strip_tac >> first_x_assum drule >> strip_tac >> qexists_tac `SUC i` >> simp[]) >>
     strip_tac >> first_x_assum drule >> strip_tac >> qexists_tac `SUC i` >> simp[]) >>
  qpat_x_assum `!xs j. _` (qspecl_then [`zs`,`j`] mp_tac) >>
  impl_tac >- fs[] >> strip_tac >>
  `MAP FST (TAKE i zs) = MAP explicit (TAKE i (ev fuel rs))` by
    (`i <= m` by decide_tac >>
     qpat_assum `MAP FST zs = _` (mp_tac o AP_TERM ``TAKE (i:num) : bool list -> bool list``) >>
     simp[GSYM MAP_TAKE, TAKE_TAKE_T]) >>
  `j = LENGTH (FILTER explicit (TAKE i (ev fuel rs)))` by
    (pop_assum (mp_tac o AP_TERM ``\bs:bool list. LENGTH (FILTER I bs)``) >>
     simp[FILTER_MAP, combinTheory.o_DEF, combinTheory.I_DEF]) >>
  `explicit (EL i (ev fuel rs)) /\ EL j obs = EL i rs` by
    (`i < m` by decide_tac >> conj_tac
     >- (qpat_assum `MAP FST zs = _`
           (mp_tac o AP_TERM ``EL (i:num) : bool list -> bool``) >> simp[EL_MAP, EL_TAKE]) >>
     `j < LENGTH (FILTER FST zs)` by fs[] >>
     `EL j obs = SND (EL i zs)` by metis_tac[EL_MAP] >>
     simp[Abbr `zs`, EL_ZIP, EL_TAKE]) >>
  qabbrev_tac `pos = LENGTH (FILTER (\e. ~del e) (TAKE i (ev fuel rs)))` >>
  mp_tac (Q.INST [`marks` |-> `markf rs`] gas_mask_tied_rank) >>
  impl_tac
  >- (simp[Abbr `ev`, Abbr `mask`, Abbr `pos`, LET_THM] >> fs[] >> metis_tac[]) >>
  Cases_on `~del (EL i (ev fuel rs)) /\ IS_SOME (EL pos slots)`
  >- (Cases_on `EL pos slots` >> fs[] >>
      qpat_x_assum `LIST_REL _ (gas_mask_slots _ _ _ _) _`
        (mp_tac o ONCE_REWRITE_RULE [LIST_REL_EL_EQN]) >> strip_tac >>
      first_x_assum (qspec_then `j` mp_tac) >> fs[] >> rpt strip_tac >> gvs[]) >>
  fs[Abbr `obs`]
QED

(* The source reads rs, the target raw.  del says which source events have
   no target event, explicit which are msg.gas; both read the event alone.
   The target's events are one list tev for every filling, so the tied
   values are one list, the slots of tev's explicit events in order.  The
   source event after k readings depends on those readings only
   (gas_events_readings_causal), and mask reads it.  No premise asks about
   an event past the end of rs: the producer gives none there. *)
Theorem gas_mask_projection_prefix:
  LENGTH slots = LENGTH tev /\
  PERM (MAP THE (FILTER IS_SOME slots) ++ unused) readings /\
  (* up to the marks, the kept ones among the source's events are tev's *)
  (!rs raw tail k fuel.
     ^fits /\ k <= LENGTH (markf rs) /\ k <= LENGTH rs /\
     k <= LENGTH ^(source ``fuel:num``) /\
     gas_event_pad del (TAKE k ^(source ``fuel:num``)) rs (raw ++ tail) ==>
     FILTER (\e. ~del e) (TAKE k ^(source ``fuel:num``)) <<= tev) /\
  (* the marks are the explicit sites along the source's events *)
  (!rs. ?fuel.
     MAP explicit (TAKE (MIN (LENGTH (markf rs)) (LENGTH rs))
                     ^(source ``fuel:num``)) =
     TAKE (MIN (LENGTH (markf rs)) (LENGTH rs)) (markf rs)) /\
  (* one length for all fillings *)
  (!rs raw k fuel.
     ^fits /\ k <= LENGTH (markf rs) /\ k <= LENGTH rs /\
     k <= LENGTH ^(source ``fuel:num``) /\
     gas_event_pad del (TAKE k ^(source ``fuel:num``)) rs raw ==> k <= n) /\
  (* the result at every filling *)
  (!rs raw fuel.
     ^fits /\ LENGTH (markf rs) <= LENGTH rs /\
     LENGTH (markf rs) <= LENGTH ^(source ``fuel:num``) /\
     gas_event_pad del (TAKE (LENGTH (markf rs)) ^(source ``fuel:num``)) rs raw ==>
     !suffix. P (gas_explicit (markf rs) rs ++ suffix)) ==>
  gas_readings_mask_rel readings P
Proof
  strip_tac >>
  `?mask. !gobs tail rs raw.
     LENGTH gobs = SUC n /\
     LIST_REL (\sl w. sl = NONE \/ sl = SOME w)
       (gas_mask_slots mask [] (MAP THE (FILTER IS_SOME (MAP SND
           (FILTER (\(e,sl). explicit e) (ZIP (tev,slots)))))) gobs) gobs /\
     ^filled ==> gas_explicit (markf rs) rs <<= gobs ++ tail` by
    (irule gas_mask_filling_explicit >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[gas_readings_mask_rel_def] >>
  qexistsl_tac [`SUC n`,`MAP THE (FILTER IS_SOME (MAP SND
       (FILTER (\(e,sl). explicit e) (ZIP (tev,slots)))))`,
    `MAP THE (FILTER IS_SOME (MAP SND
       (FILTER ($~ o FST) (ZIP (MAP explicit tev,slots))))) ++ unused`,`mask`] >>
  conj_tac
  >- (mp_tac (Q.INST [`marks` |-> `MAP explicit (tev:(string # num) list)`]
          (INST_TYPE [alpha |-> ``:bytes32``] gas_mask_recorded_partition)) >>
      simp[] >>
      `MAP SND (FILTER FST (ZIP (MAP explicit (tev:(string # num) list),slots:bytes32 option list))) =
       MAP SND (FILTER (\(e,sl). explicit e) (ZIP (tev,slots)))` by
         (simp[ZIP_MAP,FILTER_MAP,MAP_MAP_o,combinTheory.o_DEF,ETA_AX] >>
          AP_TERM_TAC >> AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM,pairTheory.FORALL_PROD]) >>
      strip_tac >> rewrite_tac[APPEND_ASSOC] >> irule PERM_TRANS >>
      qexists_tac `MAP THE (FILTER IS_SOME slots) ++ unused` >> simp[PERM_APPEND_IFF] >>
      qpat_assum `MAP SND (FILTER FST _) = _` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
      first_assum ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `gas_mask_filling ^mask_events del explicit slots gobs [] (SUC n)` >>
  rename1 `gas_mask_filling _ _ _ _ _ _ _ = (rs,raw)` >>
  drule_all gas_mask_filling_pad >> strip_tac >>
  qpat_assum `!rs. ?fuel. _` (qspec_then `rs` strip_assume_tac) >>
  qabbrev_tac `m = MIN (LENGTH (markf rs)) (LENGTH rs)` >>
  `m <= LENGTH (markf rs) /\ m <= SUC n` by simp[Abbr `m`,MIN_DEF] >>
  `m <= LENGTH ^(source ``fuel:num``)` by
    (qpat_assum `MAP explicit _ = _` (mp_tac o AP_TERM ``LENGTH : bool list -> num``) >>
     simp[LENGTH_TAKE_EQ] >> rw[] >> fs[] >> decide_tac) >>
  `gas_event_pad del (TAKE m ^(source ``fuel:num``)) rs raw` by metis_tac[] >>
  `m <= n` by metis_tac[] >>
  `m = LENGTH (markf rs)` by (fs[Abbr `m`,MIN_DEF] >> decide_tac) >>
  `gas_explicit (markf rs) rs <<= gobs ++ tail` by metis_tac[] >>
  qpat_x_assum `m = LENGTH (markf rs)` SUBST_ALL_TAC >>
  fs[IS_PREFIX_APPEND] >>
  qpat_x_assum `!rs raw fuel. _ ==> !suffix. _` (qspecl_then [`rs`,`raw`,`fuel`] mp_tac) >>
  simp[]
QED
