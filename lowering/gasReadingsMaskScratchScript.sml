Theory gasReadingsMaskScratch
Ancestors
  e2eDefs list option sorting

Definition gas_mask_slots_def:
  gas_mask_slots mask pre kept [] = [] /\
  gas_mask_slots mask pre kept (g::gs) =
    if mask pre /\ kept <> []
    then SOME (HD kept) :: gas_mask_slots mask (pre ++ [g]) (TL kept) gs
    else NONE :: gas_mask_slots mask (pre ++ [g]) kept gs
End

Definition gas_readings_mask_rel_def:
  gas_readings_mask_rel readings P <=>
    ?n kept unused mask. PERM (kept ++ unused) readings /\
      !gobs tail. LENGTH gobs = n /\
        LIST_REL (\sl w. sl = NONE \/ sl = SOME w) (gas_mask_slots mask [] kept gobs) gobs ==>
        P (gobs ++ tail)
End

Theorem gas_readings_mask_rel_mono:
  !readings P Q.
    gas_readings_mask_rel readings P /\ (!gs. P gs ==> Q gs) ==>
    gas_readings_mask_rel readings Q
Proof
  rw[gas_readings_mask_rel_def] >> metis_tac[]
QED

Triviality gas_mask_slots_from_fixed:
  !slots pre gobs mask.
    LENGTH gobs = LENGTH slots /\
    (!xs. LENGTH xs < LENGTH slots ==>
          (mask (pre ++ xs) <=> IS_SOME (EL (LENGTH xs) slots))) ==>
    gas_mask_slots mask pre (MAP THE (FILTER IS_SOME slots)) gobs = slots
Proof
  Induct_on `slots` >-
    (rpt gen_tac >> Cases_on `gobs` >> simp[gas_mask_slots_def]) >>
  rpt gen_tac >>
  Cases_on `gobs` >- simp[] >>
  rename1 `LENGTH (g::gs) = LENGTH (sl::slots) /\ _ ==> _` >>
  strip_tac >>
  `mask pre <=> IS_SOME sl` by
    (qpat_x_assum `!xs. LENGTH xs < LENGTH (sl::slots) ==> _`
       (qspec_then `[]` mp_tac) >>
     simp[]) >>
  `!xs. LENGTH xs < LENGTH slots ==>
        (mask ((pre ++ [g]) ++ xs) <=> IS_SOME (EL (LENGTH xs) slots))` by
    (gen_tac >> disch_tac >>
     qpat_x_assum `!zs. LENGTH zs < LENGTH (sl::slots) ==> _`
       (qspec_then `g::xs` mp_tac) >>
     PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  `gas_mask_slots mask (pre ++ [g]) (MAP THE (FILTER IS_SOME slots)) gs =
    slots` by
    (qpat_x_assum `!pre gobs mask. _ ==> _ = slots` irule >> fs[]) >>
  Cases_on `sl` >> gvs[gas_mask_slots_def]
QED

Theorem gas_readings_rel_imp_mask:
  gas_readings_rel readings P ==> gas_readings_mask_rel readings P
Proof
  simp[gas_readings_rel_def, gas_readings_mask_rel_def] >>
  disch_then (qx_choosel_then [`slots`, `unused`] strip_assume_tac) >>
  qexistsl_tac [`LENGTH slots`, `MAP THE (FILTER IS_SOME slots)`, `unused`,
                `\xs. IS_SOME (EL (LENGTH xs) slots)`] >>
  simp[] >>
  rpt gen_tac >> strip_tac >>
  `gas_mask_slots (\xs. IS_SOME (EL (LENGTH xs) slots)) []
     (MAP THE (FILTER IS_SOME slots)) gobs = slots` by
    (irule gas_mask_slots_from_fixed >> simp[]) >>
  qpat_x_assum `!gobs tail. LIST_REL _ slots gobs ==> _` irule >>
  gvs[]
QED
