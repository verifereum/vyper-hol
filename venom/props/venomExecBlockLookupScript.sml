Theory venomExecBlockLookup
Ancestors
  venomExecProofs venomInst list passSharedList

Theorem lookup_block_APPEND:
  !lbl bbs1 bbs2.
    lookup_block lbl (bbs1 ++ bbs2) =
    case lookup_block lbl bbs1 of
      SOME bb => SOME bb
    | NONE => lookup_block lbl bbs2
Proof
  Induct_on `bbs1` >>
  simp[lookup_block_def, listTheory.FIND_thm] >>
  rw[] >>
  gvs[GSYM lookup_block_def]
QED

Theorem lookup_block_lupdate_label:
  !b bbs next l. b < LENGTH bbs /\ next.bb_label = (EL b bbs).bb_label ==>
    lookup_block l (LUPDATE next b bbs) =
      if l = next.bb_label then
        case lookup_block l (TAKE b bbs) of
          NONE => SOME next
        | SOME earlier => SOME earlier
      else lookup_block l bbs
Proof
  rpt strip_tac >>
  `lookup_block l (next::DROP (SUC b) bbs) =
     if l = next.bb_label then SOME next else lookup_block l (DROP (SUC b) bbs)` by
    (Cases_on `l = next.bb_label` >> simp[lookup_block_def, listTheory.FIND_thm]) >>
  simp[lupdate_take_drop, lookup_block_APPEND] >>
  Cases_on `l = (EL b bbs).bb_label` >> simp[] >>
  `bbs = TAKE b bbs ++ EL b bbs :: DROP (SUC b) bbs` by
    metis_tac[listTheory.LUPDATE_SAME, lupdate_take_drop] >>
  pop_assum (fn th => CONV_TAC (RAND_CONV (RAND_CONV (REWR_CONV th)))) >>
  `lookup_block l (EL b bbs :: DROP (SUC b) bbs) =
     lookup_block l (DROP (SUC b) bbs)` by simp[lookup_block_def, listTheory.FIND_thm] >>
  simp[lookup_block_APPEND]
QED
