(*
 * Scratch statements: the readings relation with prefix-dependent slots and
 * ONE leftover list for all fillings, beside the per-filling form
 * gas_readings_prefix_rel.  Every Theorem here is a statement only, its proof
 * is `cheat`.
 *)
Theory o2GasSlotFormsScratch
Ancestors
  o2GasPrefixSlotsScratch e2eDefs vyperInterpreter vyperState list sorting words

(* gas_readings_prefix_rel with unused chosen before the filling. *)
Definition gas_readings_prefix_one_unused_def:
  gas_readings_prefix_one_unused readings P <=>
    ?n slot unused.
      !gobs tail.
        LENGTH gobs = n /\
        LIST_REL (\sl w. sl = NONE \/ sl = SOME w)
          (gas_slots_along slot gobs) gobs ==>
        PERM (MAP THE (FILTER IS_SOME (gas_slots_along slot gobs)) ++ unused)
          readings /\
        P (gobs ++ tail)
End

(* The witness of gas_readings_rel_prefix, with the fixed form's unused. *)
Theorem gas_readings_rel_one_unused:
  !readings P.
    gas_readings_rel readings P ==> gas_readings_prefix_one_unused readings P
Proof
  cheat
QED

Theorem gas_readings_one_unused_prefix:
  !readings P.
    gas_readings_prefix_one_unused readings P ==>
    gas_readings_prefix_rel readings P
Proof
  PURE_REWRITE_TAC [gas_readings_prefix_rel_def, gas_readings_prefix_one_unused_def] >>
  rpt gen_tac >>
  disch_then (qx_choose_then `n` (qx_choose_then `slot` (qx_choose_then `unused` assume_tac))) >>
  qexistsl_tac [`n`, `slot`] >> metis_tac[]
QED

(* The converse, so the two forms are one relation.  P holds with any tail
   beyond n, so the readings a filling leaves over can be tied at the
   LENGTH readings positions after n.  Every filling of the longer length
   then ties all of readings, and unused = []. *)
Theorem gas_readings_prefix_one_unused_of_prefix:
  !readings P.
    gas_readings_prefix_rel readings P ==>
    gas_readings_prefix_one_unused readings P
Proof
  PURE_REWRITE_TAC [gas_readings_prefix_rel_def, gas_readings_prefix_one_unused_def] >>
  rpt gen_tac >> disch_then (qx_choose_then `n` (qx_choose_then `slot` assume_tac)) >>
  qabbrev_tac `left = \pre. @unused.
    PERM (MAP THE (FILTER IS_SOME (gas_slots_along slot pre)) ++ unused) readings` >>
  qabbrev_tac `extended = \xs. if LENGTH xs < n then slot xs else
    if LENGTH xs - n < LENGTH (left (TAKE n xs)) then
      SOME (EL (LENGTH xs - n) (left (TAKE n xs))) else NONE` >>
  qexistsl_tac [`LENGTH readings + n`, `extended`, `[]`] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `pre = TAKE n gobs` >> qabbrev_tac `post = DROP n gobs` >>
  `LENGTH pre = n` by simp[Abbr `pre`] >>
  `GENLIST (\i. extended (TAKE i gobs)) n = gas_slots_along slot pre` by
    (simp[gas_slots_along_def, GENLIST_FUN_EQ] >> rpt strip_tac >>
     rename1 `i < n` >>
     `LENGTH (TAKE i gobs) = i` by (irule LENGTH_TAKE >> decide_tac) >>
     simp[Abbr `extended`, Abbr `pre`, rich_listTheory.TAKE_TAKE_T]) >>
  qabbrev_tac `extra = GENLIST (\i. if i < LENGTH (left pre) then
    SOME (EL i (left pre)) else NONE) (LENGTH readings)` >>
  `GENLIST (\i. extended (TAKE (i + n) gobs)) (LENGTH readings) = extra` by
    (simp[Abbr `extra`, GENLIST_FUN_EQ] >> rpt strip_tac >>
     rename1 `i < LENGTH readings` >>
     `LENGTH (TAKE (i + n) gobs) = i + n` by (irule LENGTH_TAKE >> decide_tac) >>
     simp[Abbr `extended`, Abbr `pre`, rich_listTheory.TAKE_TAKE_T] >>
     Cases_on `i < LENGTH (left (TAKE n gobs))` >> simp[] >> decide_tac) >>
  `gas_slots_along extended gobs = gas_slots_along slot pre ++ extra` by
    (CONV_TAC (LAND_CONV (REWR_CONV gas_slots_along_def)) >>
     `LENGTH gobs = LENGTH readings + n` by decide_tac >>
     pop_assum (fn th => PURE_REWRITE_TAC [th, GENLIST_APPEND]) >>
     BETA_TAC >> asm_rewrite_tac []) >>
  `gobs = pre ++ post` by simp[Abbr `pre`, Abbr `post`] >>
  `LIST_REL (\sl w. sl = NONE \/ sl = SOME w) (gas_slots_along slot pre) pre` by
    (qpat_assum `gas_slots_along extended gobs = _` (fn eq =>
       qpat_x_assum `LIST_REL _ _ gobs` (mp_tac o REWRITE_RULE [eq])) >>
     qpat_assum `gobs = pre ++ post` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
     simp[LIST_REL_APPEND_EQ, gas_slots_along_def]) >>
  qpat_x_assum `!gobs tail. _` (qspecl_then [`pre`, `post ++ tail`] mp_tac) >> simp[] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  `PERM (MAP THE (FILTER IS_SOME (gas_slots_along slot pre)) ++ left pre) readings` by
    (simp[Abbr `left`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
  `LENGTH (left pre) <= LENGTH readings` by
    (drule PERM_LENGTH >> simp[]) >>
  `extra = MAP SOME (left pre) ++ REPLICATE (LENGTH readings - LENGTH (left pre)) NONE` by
    (simp[Abbr `extra`] >> irule GENLIST_EL >>
     simp[EL_APPEND_EQN, rich_listTheory.LENGTH_REPLICATE] >>
     rpt strip_tac >> IF_CASES_TAC >>
     simp[EL_MAP, rich_listTheory.EL_REPLICATE]) >>
  `FILTER IS_SOME (MAP SOME (left pre)) = MAP SOME (left pre)` by simp[FILTER_EQ_ID, EVERY_MAP] >>
  `FILTER IS_SOME (REPLICATE (LENGTH readings - LENGTH (left pre)) (NONE:'a option)) = []` by
    simp[FILTER_EQ_NIL, rich_listTheory.EVERY_REPLICATE] >>
  fs[FILTER_APPEND_DISTRIB, MAP_MAP_o, combinTheory.o_DEF, APPEND_ASSOC] >> simp[]
QED

(* The per-filling form with no leftover list: every filling's slots tie all
   of readings, each once. *)
Definition gas_readings_prefix_all_tied_def:
  gas_readings_prefix_all_tied readings P <=>
    ?n slot.
      !gobs tail.
        LENGTH gobs = n /\
        LIST_REL (\sl w. sl = NONE \/ sl = SOME w)
          (gas_slots_along slot gobs) gobs ==>
        PERM (MAP THE (FILTER IS_SOME (gas_slots_along slot gobs))) readings /\
        P (gobs ++ tail)
End

(* The one-unused form with unused = []. *)
Theorem gas_readings_prefix_all_tied_one_unused:
  !readings P.
    gas_readings_prefix_all_tied readings P ==>
    gas_readings_prefix_one_unused readings P
Proof
  PURE_REWRITE_TAC [gas_readings_prefix_all_tied_def, gas_readings_prefix_one_unused_def] >>
  rpt gen_tac >> disch_then (qx_choose_then `n` (qx_choose_then `slot` assume_tac)) >>
  qexistsl_tac [`n`, `slot`, `[]`] >> simp[]
QED

(* The leftover readings tied after the n-th position, as in
   gas_readings_prefix_one_unused_of_prefix. *)
Theorem gas_readings_prefix_one_unused_all_tied:
  !readings P.
    gas_readings_prefix_one_unused readings P ==>
    gas_readings_prefix_all_tied readings P
Proof
  PURE_REWRITE_TAC [gas_readings_prefix_one_unused_def, gas_readings_prefix_all_tied_def] >>
  rpt gen_tac >> disch_then (qx_choose_then `n` (qx_choose_then `slot` (qx_choose_then `unused` assume_tac))) >>
  qabbrev_tac `extended = \xs. if LENGTH xs < n then slot xs else SOME (EL (LENGTH xs - n) unused)` >>
  qexistsl_tac [`LENGTH unused + n`, `extended`] >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `pre = TAKE n gobs` >> qabbrev_tac `post = DROP n gobs` >>
  `LENGTH pre = n` by simp[Abbr `pre`] >>
  `gas_slots_along extended gobs = gas_slots_along slot pre ++ MAP SOME unused` by
    (simp[gas_slots_along_def, LIST_EQ_REWRITE, EL_APPEND_EQN] >> rpt strip_tac >>
     rename1 `i < _` >> `LENGTH (TAKE i gobs) = i` by (irule LENGTH_TAKE >> decide_tac) >>
     Cases_on `i < n` >>
     simp[Abbr `extended`, Abbr `pre`, EL_GENLIST, EL_MAP, rich_listTheory.TAKE_TAKE_T]) >>
  `gobs = pre ++ post` by simp[Abbr `pre`, Abbr `post`] >>
  `LIST_REL (\sl w. sl = NONE \/ sl = SOME w) (gas_slots_along slot pre) pre` by
    (qpat_assum `gas_slots_along extended gobs = _` (fn eq =>
       qpat_x_assum `LIST_REL _ _ gobs` (mp_tac o REWRITE_RULE [eq])) >>
     qpat_assum `gobs = pre ++ post` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
     simp[LIST_REL_APPEND_EQ, gas_slots_along_def]) >>
  `FILTER IS_SOME (MAP SOME unused) = MAP SOME unused` by simp[FILTER_EQ_ID, EVERY_MAP] >>
  qpat_x_assum `!gobs tail. _` (qspecl_then [`pre`, `post ++ tail`] mp_tac) >>
  simp[FILTER_APPEND_DISTRIB, MAP_MAP_o, combinTheory.o_DEF, APPEND_ASSOC]
QED

(* gas_slot_example_text's program.  Both branches tie the one reading, so it
   has the one-unused form with unused = [] and no fixed slots. *)
Theorem gas_slot_example_one_unused:
  !r. gas_readings_prefix_one_unused [r]
        (\gs. gs <> [] /\
              if 5w <+ HD gs then 2 < LENGTH gs /\ EL 2 gs = r
              else 1 < LENGTH gs /\ EL 1 gs = (r:bytes32)) /\
      ~gas_readings_rel [r]
        (\gs. gs <> [] /\
              if 5w <+ HD gs then 2 < LENGTH gs /\ EL 2 gs = r
              else 1 < LENGTH gs /\ EL 1 gs = (r:bytes32))
Proof
  cheat
QED

(* The count bound for n.  A position of the relation is a reading of the
   source call, so n has to cover the source's reads at every filling.  One n
   does for a given call: with that many readings no run asks for another.
   The error is the one next_gas_reading raises on an empty list. *)
Theorem call_external_readings_bounded:
  !os am tx. ?n. !gobs.
    n <= LENGTH gobs ==>
    FST (call_external (SOME os) gobs am tx) <>
      INR (Error (RuntimeError "msg.gas: no gas reading"))
Proof
  cheat
QED

(* The same count bound for the constructor run of a deployment. *)
Theorem load_contract_readings_bounded:
  !os am tx mods exps. ?n. !gobs.
    n <= LENGTH gobs ==>
    load_contract (SOME os) gobs am tx mods exps <>
      INR (Error (RuntimeError "msg.gas: no gas reading"))
Proof
  cheat
QED
