Theory functionInlinerDecodeWindow
Ancestors
  functionInlinerRestoreContract functionInlinerDecodeHeadroom
  extendRestoreGeometry loweringCallBudgetHistory venomInst venomWf
  arithmetic list pred_set

Triviality restore_window_endpoints_outside_mids:
  extend_restore_ok fn.fn_blocks opening a mids closing r ==>
  ~MEM opening mids /\ ~MEM closing mids
Proof
  rw[extend_restore_ok_def, LET_THM] >>
  fs[EVERY_MEM, MEM_MAP, MEM_FLAT] >>
  metis_tac[EL_MEM]
QED

Theorem extend_decode_window_positions:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] ==>
  (extend_decode_window_ok fn opening a mids closing r <=>
   !bb j. j < LENGTH bb.bb_instructions /\
          inl_restore_inside opening a mids closing r bb j /\
          (EL j bb.bb_instructions).inst_opcode = ASSERT ==>
      ?d. d < j /\ inl_restore_inside opening a mids closing r bb d /\
          ~inl_decode_suffix_opcode (EL d bb.bb_instructions) /\
          !p w. d < p /\ p <= j /\ w IN pointer_derived_vars fn {v} ==>
            ~MEM (Var w) (EL p bb.bb_instructions).inst_operands)
Proof
  strip_tac >>
  drule_then strip_assume_tac restore_window_endpoints_outside_mids >>
  `r < LENGTH closing.bb_instructions` by fs[extend_restore_ok_def] >>
  qabbrev_tac `slices =
    if opening = closing then [(opening,SUC a,r)]
    else (opening,SUC a,LENGTH opening.bb_instructions)::
         MAP (\bb. (bb,0,LENGTH bb.bb_instructions)) mids ++ [(closing,0,r)]` >>
  `!bb lo hi. MEM (bb,lo,hi) slices <=>
      if opening = closing then bb = opening /\ lo = SUC a /\ hi = r
      else (bb = opening /\ lo = SUC a /\ hi = LENGTH bb.bb_instructions) \/
           (MEM bb mids /\ lo = 0 /\ hi = LENGTH bb.bb_instructions) \/
           (bb = closing /\ lo = 0 /\ hi = r)` by
    (Cases_on `opening = closing` >>
     simp[Abbr `slices`, MEM_MAP] >> metis_tac[]) >>
  `!bb lo hi lo' hi'. MEM (bb,lo,hi) slices /\ MEM (bb,lo',hi') slices ==>
      lo = lo' /\ hi = hi'` by
    (rpt gen_tac >>
     qpat_assum `!bb lo hi. MEM (bb,lo,hi) slices <=> _` (fn th =>
       REWRITE_TAC[th]) >>
     Cases_on `opening = closing` >> simp[] >> metis_tac[]) >>
  `!bb j. j < LENGTH bb.bb_instructions /\
          inl_restore_inside opening a mids closing r bb j <=>
    ?lo hi. MEM (bb,lo,hi) slices /\ lo <= j /\ j < hi` by
    (rpt gen_tac >>
     qpat_x_assum `!bb lo hi. MEM (bb,lo,hi) slices <=> _` (fn th =>
       REWRITE_TAC[th]) >>
     `!k. SUC a <= k <=> a < k` by decide_tac >>
     Cases_on `opening = closing` >>
     Cases_on `bb = opening` >> Cases_on `bb = closing` >>
     Cases_on `MEM bb mids` >>
     gvs[inl_restore_inside_def] >> decide_tac) >>
  PURE_REWRITE_TAC[extend_decode_window_ok_def, LET_THM] >>
  qpat_x_assum `Abbrev (slices = _)` (fn th =>
    PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  BETA_TAC >> simp[EVERY_MEM, inl_decode_suffix_opcode_def] >>
  eq_tac >> strip_tac
  >- (rpt gen_tac >> strip_tac >>
      `?lo hi. MEM (bb,lo,hi) slices /\ lo <= j /\ j < hi` by metis_tac[] >>
      qpat_assum `!e. MEM e slices ==> _` (qspec_then `(bb,lo,hi)`
        (fn th => qpat_assum `MEM (bb,lo,hi) slices` (fn mem =>
          qspec_then `j` mp_tac (SIMP_RULE bool_ss [pairTheory.UNCURRY] (MP th mem))))) >>
      asm_rewrite_tac[] >> strip_tac >>
      qexists_tac `b` >> asm_rewrite_tac[] >>
      `b < hi` by decide_tac >> metis_tac[]) >>
  gen_tac >> PairCases_on `e` >>
  rename1 `MEM (bb,lo,hi) slices ==> _` >>
  simp_tac bool_ss [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >> rpt strip_tac >>
  `j < LENGTH bb.bb_instructions /\
    inl_restore_inside opening a mids closing r bb j` by metis_tac[] >>
  qpat_x_assum `!bb' j'. j' < LENGTH bb'.bb_instructions /\ _ ==> _`
    (qspecl_then [`bb`,`j`] mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  qexists_tac `d` >> simp[] >>
  `d < LENGTH bb.bb_instructions` by decide_tac >>
  `?ld hd. MEM (bb,ld,hd) slices /\ ld <= d /\ d < hd` by metis_tac[] >>
  `lo = ld` by metis_tac[] >> simp[] >> metis_tac[]
QED

Theorem inl_restore_inside_member:
  extend_restore_ok bbs opening a mids closing r /\
  inl_restore_inside opening a mids closing r bb k ==>
  MEM bb bbs
Proof
  rw[extend_restore_ok_def, LET_THM, inl_restore_inside_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem inl_restore_inside_interval:
  inl_restore_inside opening a mids closing r bb d /\
  inl_restore_inside opening a mids closing r bb k /\ d <= p /\ p <= k ==>
  inl_restore_inside opening a mids closing r bb p
Proof
  simp[inl_restore_inside_def] >> IF_CASES_TAC >> strip_tac >>
  Cases_on `bb = opening` >> Cases_on `bb = closing` >>
  Cases_on `MEM bb mids` >> fs[] >> decide_tac
QED
