(*
 * Scratch examples of gas_readings_mask_rel.
 *)
Theory o2GasMaskExamplesScratch
Ancestors
  gasReadingsMaskScratch list option sorting words
Libs
  fcpLib

Triviality mask_filling:
  !n mask pre kept.
    ?obs. LENGTH obs = n /\
      LIST_REL (\sl w. sl = NONE \/ sl = SOME w) (gas_mask_slots mask pre kept obs) obs
Proof
  Induct >- simp[gas_mask_slots_def] >>
  rpt gen_tac >>
  first_x_assum (qspecl_then [`mask`, `pre ++ [HD kept]`,
    `if mask pre /\ kept <> [] then TL kept else kept`]
    (qx_choose_then `obs` strip_assume_tac)) >>
  qexists_tac `HD kept::obs` >> rw[gas_mask_slots_def] >> gvs[]
QED

Theorem gas_readings_mask_rel_nonvacuous:
  gas_readings_mask_rel readings P ==> ?gobs. P gobs
Proof
  rw[gas_readings_mask_rel_def] >>
  qspecl_then [`n`, `mask`, `[]`, `kept`]
    (qx_choose_then `obs` strip_assume_tac) mask_filling >>
  qexists_tac `obs` >> first_x_assum (qspecl_then [`obs`, `[]`] mp_tac) >> simp[]
QED

(* The reading and the predicate of gas_slot_example_one_unused
   (o2GasSlotFormsScratch), which gas_readings_rel rejects: both branches tie
   the one reading, at different positions. *)
Theorem gas_mask_example_accepted:
  !r. gas_readings_mask_rel [r]
        (\gs. gs <> [] /\
              if 5w <+ HD gs then 2 < LENGTH gs /\ EL 2 gs = r
              else 1 < LENGTH gs /\ EL 1 gs = (r:bytes32))
Proof
  rw[gas_readings_mask_rel_def] >>
  qexistsl_tac [`3`, `[r]`, `[]`,
    `\pre. if 5w <+ HD pre then LENGTH pre = 2 else LENGTH pre = 1`] >>
  simp[LENGTH_EQ_NUM_compute, PULL_EXISTS] >>
  rpt gen_tac >> rename1 `gas_mask_slots _ [] [r] [g;b;c] = _` >>
  Cases_on `5w <+ g` >> rw[gas_mask_slots_def] >> gvs[]
QED

Triviality mask_prefix_extend:
  !p n mask pre kept P.
    (!obs tail. LENGTH obs = n /\
      LIST_REL (\sl w. sl = NONE \/ sl = SOME w) (gas_mask_slots mask pre kept obs) obs ==>
      P (obs ++ tail)) /\
    LIST_REL (\sl w. sl = NONE \/ sl = SOME w) (gas_mask_slots mask pre kept p) p ==>
    ?tail. P (p ++ tail)
Proof
  Induct_on `p` >-
    (rw[] >> metis_tac[mask_filling, APPEND_NIL]) >>
  rpt strip_tac >> rename1 `?tail. P ((g::p) ++ tail)` >> Cases_on `n` >-
    (qexists_tac `[]` >> first_x_assum (qspecl_then [`[]`, `g::p`] mp_tac) >>
     simp[gas_mask_slots_def]) >>
  rename1 `SUC k` >> simp[] >>
  first_x_assum (qspecl_then [`k`, `mask`, `pre ++ [g]`,
      `if mask pre /\ kept <> [] then TL kept else kept`, `\obs. P (g::obs)`]
      (mp_tac o SIMP_RULE (srw_ss()) [APPEND])) >>
  impl_tac >-
    (Cases_on `mask pre /\ kept <> []` >> fs[gas_mask_slots_def] >>
     rpt strip_tac >> first_x_assum (qspecl_then [`g::obs`, `tail`] mp_tac) >>
     gvs[gas_mask_slots_def]) >> simp[]
QED

Triviality mask_forced_pair:
  a <> b /\
  (!p. LIST_REL (\sl w. sl = NONE \/ sl = SOME w) (gas_mask_slots mask pre kept p) p ==>
       ?tail rest. p ++ tail = a::b::rest) ==>
  ?ks. kept = a::b::ks
Proof
  strip_tac >>
  `mask pre /\ kept <> [] /\ HD kept = a` by
    (first_x_assum (qspec_then `[if mask pre /\ kept <> [] then HD kept else b]` mp_tac) >>
     Cases_on `mask pre /\ kept <> []` >> fs[gas_mask_slots_def]) >>
  qpat_x_assum `!p. _` (qspec_then
    `[a; if mask (pre ++ [a]) /\ TL kept <> [] then HD (TL kept) else a]` mp_tac) >>
  Cases_on `mask (pre ++ [a]) /\ TL kept <> []` >> fs[gas_mask_slots_def] >>
  metis_tac[LIST_NOT_NIL]
QED

(* The source reads g, b, c; which of b and c is which reading depends on g. *)
val swapped = ``
  \gobs. ?g b c tail.
    gobs = g::b::c::tail /\
    if 5w <+ g then (b,c) = (x,y) else (b,c) = (y,x:bytes32)``;

Theorem gas_mask_swap_rejected:
  x <> y ==> ~gas_readings_mask_rel [x; y] ^swapped
Proof
  strip_tac >> PURE_REWRITE_TAC[gas_readings_mask_rel_def] >>
  spose_not_then (qx_choosel_then [`n`, `kept`, `unused`, `mask`] strip_assume_tac) >>
  `!p. LIST_REL (\sl w. sl = NONE \/ sl = SOME w) (gas_mask_slots mask [] kept p) p ==>
        ?tail. (^swapped) (p ++ tail)` by
    (rpt strip_tac >> qspecl_then [`p`, `n`, `mask`, `[]`, `kept`, `^swapped`]
       mp_tac mask_prefix_extend >> simp[]) >>
  `!g a b. (if 5w <+ g then (a,b) = (x,y) else (a,b) = (y,x)) /\
      ((mask [] /\ kept <> []) ==> g = HD kept) ==>
      ?rest. (if mask [] /\ kept <> [] then TL kept else kept) = a::b::rest` by
    (rpt gen_tac >> strip_tac >> irule mask_forced_pair >>
     reverse conj_tac >- (Cases_on `5w <+ g` >> gvs[]) >>
     qexistsl_tac [`mask`, `[g]`] >>
     Cases_on `5w <+ g` >> gvs[] >> rpt strip_tac >>
     qpat_x_assum `!p. _ ==> ?tail. _` (qspec_then `g::p` mp_tac) >>
     Cases_on `mask [] /\ kept <> []` >> gvs[gas_mask_slots_def]) >>
  Cases_on `mask [] /\ kept <> []` >-
    (first_x_assum (qspecl_then [`HD kept`,
       `if 5w <+ HD kept then x else y`, `if 5w <+ HD kept then y else x`] mp_tac) >>
     simp[] >> strip_tac >>
     drule PERM_LENGTH >> Cases_on `kept` >> fs[] >> rpt strip_tac >> gvs[]) >>
  first_x_assum (fn th =>
    mp_tac (Q.SPECL [`0w`, `y`, `x`] th) >>
    mp_tac (Q.SPECL [`6w`, `x`, `y`] th)) >>
  simp[word_lo_n2w, dimword_def, INDEX_CONV ``dimindex(:256)``] >>
  rpt strip_tac >> gvs[]
QED

Theorem gas_mask_swap_rejected_9_7:
  ~gas_readings_mask_rel [9w; 7w]
     ^(subst [``x:bytes32`` |-> ``9w:bytes32``, ``y:bytes32`` |-> ``7w:bytes32``]
         swapped)
Proof
  irule gas_mask_swap_rejected >> simp[n2w_11, dimword_def, INDEX_CONV ``dimindex(:256)``]
QED
