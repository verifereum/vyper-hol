Theory functionInlinerDecodeWindow
Ancestors
  functionInlinerRestoreContract functionInlinerDecodeHeadroom
  extendRestoreGeometry loweringCallBudgetHistory venomInst venomWf
  arithmetic list pred_set
  simplifyCfgDefs venomInstIdsProps venomFnInstsProofs rich_list relation pointerConfinedProps

Theorem restore_window_endpoints_outside_mids:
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

Definition inl_decode_window_code_ok_def:
  inl_decode_window_code_ok roots code <=>
    !j. j < LENGTH code /\ (EL j code).inst_opcode = ASSERT ==>
      ?d. d < j /\ ~inl_decode_suffix_opcode (EL d code) /\
        (!p. d <= p /\ p < j ==> ~is_terminator (EL p code).inst_opcode) /\
        !p w. d < p /\ p <= j /\ w IN roots ==>
            ~MEM (Var w) (EL p code).inst_operands
End

Triviality inl_decode_window_append:
  (xs = [] \/ is_terminator (LAST xs).inst_opcode) ==>
  (inl_decode_window_code_ok roots (xs ++ ys) <=>
   inl_decode_window_code_ok roots xs /\ inl_decode_window_code_ok roots ys)
Proof
  Cases_on `xs = []` >> simp[inl_decode_window_code_ok_def] >>
  strip_tac >>
  `PRE (LENGTH xs) < LENGTH xs` by (Cases_on `xs` >> fs[]) >>
  `is_terminator (EL (PRE (LENGTH xs)) xs).inst_opcode` by metis_tac[LAST_EL] >>
  simp[] >> eq_tac
  >- (strip_tac >> conj_tac >> rpt gen_tac >> strip_tac
      >- (qpat_assum `!j. _ ==> _` (qspec_then `j` mp_tac) >>
          impl_tac >- simp[EL_APPEND_EQN] >> strip_tac >>
          `d < LENGTH xs` by decide_tac >>
          qexists_tac `d` >> fs[EL_APPEND_EQN] >>
          rpt strip_tac >> `p < LENGTH xs` by decide_tac >>
          fs[EL_APPEND_EQN] >> metis_tac[]) >>
      qpat_assum `!j. _ ==> _` (qspec_then `LENGTH xs + j` mp_tac) >>
      impl_tac >- (simp[EL_APPEND_EQN] >> decide_tac) >> strip_tac >>
      `LENGTH xs <= d` by
        (spose_not_then assume_tac >>
         `d <= PRE (LENGTH xs) /\ PRE (LENGTH xs) < LENGTH xs + j` by decide_tac >>
         qpat_assum `!p. d <= p /\ _ ==> _` (qspec_then `PRE (LENGTH xs)` mp_tac) >>
         fs[EL_APPEND_EQN]) >>
      qexists_tac `d - LENGTH xs` >>
      `d - LENGTH xs < j` by decide_tac >>
      fs[EL_APPEND_EQN] >> conj_tac >> rpt strip_tac
      >- (qpat_assum `!k. d <= k /\ _ ==> _` (qspec_then `p + LENGTH xs` mp_tac) >>
          impl_tac >- decide_tac >>
          `(p + LENGTH xs) - LENGTH xs = p` by decide_tac >> asm_rewrite_tac[]) >>
      qpat_assum `!k w. d < k /\ _ ==> _`
        (qspecl_then [`p + LENGTH xs`, `w`] mp_tac) >>
      impl_tac >- (asm_rewrite_tac[] >> decide_tac) >>
      `(p + LENGTH xs) - LENGTH xs = p` by decide_tac >> asm_rewrite_tac[]) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `j < LENGTH xs`
  >- (qpat_assum `!j. j < LENGTH xs /\ _ ==> _` (qspec_then `j` mp_tac) >>
      impl_tac >- fs[EL_APPEND_EQN] >> strip_tac >>
      `d < LENGTH xs` by decide_tac >>
      qexists_tac `d` >> fs[EL_APPEND_EQN] >> rpt strip_tac >>
      `p < LENGTH xs` by decide_tac >> fs[EL_APPEND_EQN] >> metis_tac[]) >>
  `LENGTH xs <= j /\ j - LENGTH xs < LENGTH ys` by decide_tac >>
  qpat_assum `!j. j < LENGTH ys /\ _ ==> _` (qspec_then `j - LENGTH xs` mp_tac) >>
  impl_tac >- fs[EL_APPEND_EQN] >> strip_tac >>
  qexists_tac `LENGTH xs + d` >>
  `LENGTH xs + d < j /\ ~(LENGTH xs + d < LENGTH xs) /\
    (LENGTH xs + d) - LENGTH xs = d` by decide_tac >>
  asm_rewrite_tac[EL_APPEND_EQN] >> conj_tac >> rpt strip_tac
  >- (qpat_assum `!k. d <= k /\ _ ==> _` (qspec_then `p - LENGTH xs` mp_tac) >>
      impl_tac >- decide_tac >> `~(p < LENGTH xs)` by decide_tac >> fs[]) >>
  qpat_assum `!k w. d < k /\ _ ==> _` (qspecl_then [`p - LENGTH xs`, `w`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> decide_tac) >>
  `~(p < LENGTH xs)` by decide_tac >> fs[]
QED

Triviality inl_decode_window_flat:
  EVERY bb_well_formed mids ==>
  (inl_decode_window_code_ok roots
     (FLAT (MAP (\bb. bb.bb_instructions) mids) ++ tail) <=>
   EVERY (\bb. inl_decode_window_code_ok roots bb.bb_instructions) mids /\
   inl_decode_window_code_ok roots tail)
Proof
  Induct_on `mids` >> simp[] >> rpt strip_tac >>
  fs[bb_well_formed_def] >>
  PURE_REWRITE_TAC[GSYM APPEND_ASSOC] >> simp[inl_decode_window_append] >> metis_tac[]
QED

Triviality inl_decode_window_block_slice:
  bb_well_formed bb /\ hi <= LENGTH bb.bb_instructions ==>
  (inl_decode_window_code_ok roots (TAKE (hi-lo) (DROP lo bb.bb_instructions)) <=>
   !j. lo <= j /\ j < hi /\ (EL j bb.bb_instructions).inst_opcode = ASSERT ==>
     ?d. lo <= d /\ d < j /\ ~inl_decode_suffix_opcode (EL d bb.bb_instructions) /\
         !p w. d < p /\ p <= j /\ w IN roots ==>
           ~MEM (Var w) (EL p bb.bb_instructions).inst_operands)
Proof
  strip_tac >>
  qabbrev_tac `code = TAKE (hi-lo) (DROP lo bb.bb_instructions)` >>
  `LENGTH code = hi-lo` by
    (simp[Abbr `code`, LENGTH_TAKE_EQ, MIN_DEF] >> decide_tac) >>
  `!p. p < LENGTH code ==> EL p code = EL (lo+p) bb.bb_instructions` by
    (simp[Abbr `code`, EL_TAKE, EL_DROP, ADD_COMM] >>
     rpt strip_tac >> `p < hi-lo` by decide_tac >> simp[EL_TAKE, EL_DROP, ADD_COMM]) >>
  `!p. SUC p < LENGTH bb.bb_instructions ==> ~is_terminator (EL p bb.bb_instructions).inst_opcode` by
    (rpt strip_tac >> fs[bb_well_formed_def] >>
     `p < LENGTH bb.bb_instructions /\ p <> PRE (LENGTH bb.bb_instructions)` by decide_tac >>
     metis_tac[]) >>
  PURE_REWRITE_TAC[inl_decode_window_code_ok_def] >> eq_tac >> strip_tac
  >- (rpt gen_tac >> strip_tac >>
      `j = lo + (j-lo) /\ j-lo < LENGTH code` by decide_tac >>
      `(EL (j-lo) code).inst_opcode = ASSERT` by metis_tac[] >>
      qpat_x_assum `!j. j < LENGTH code /\ _ ==> _`
        (qspec_then `j-lo` mp_tac) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
      qexists_tac `lo+d` >>
      `d < LENGTH code` by decide_tac >>
      rpt conj_tac >- decide_tac >- decide_tac >- metis_tac[] >>
      rpt strip_tac >>
      `p = lo + (p-lo) /\ d < p-lo /\ p-lo <= j-lo /\ p-lo < LENGTH code` by decide_tac >>
      metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `lo <= lo+j /\ lo+j < hi` by decide_tac >>
  `(EL (lo+j) bb.bb_instructions).inst_opcode = ASSERT` by metis_tac[] >>
  qpat_x_assum `!j. lo <= j /\ _ ==> _` (qspec_then `lo+j` mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qexists_tac `d-lo` >>
  `d-lo < j /\ d-lo < LENGTH code /\ lo+(d-lo) = d` by decide_tac >>
  asm_rewrite_tac[] >> conj_tac >- metis_tac[] >>
  conj_tac
  >- (rpt strip_tac >>
      `p < LENGTH code /\ SUC (lo+p) < LENGTH bb.bb_instructions` by decide_tac >>
      metis_tac[]) >>
  rpt strip_tac >>
  `d < lo+p /\ lo+p <= lo+j /\ p < LENGTH code` by decide_tac >>
  metis_tac[]
QED

Triviality inl_decode_window_block_suffix:
  bb_well_formed bb ==>
  (inl_decode_window_code_ok roots (DROP lo bb.bb_instructions) <=>
   !j. lo <= j /\ j < LENGTH bb.bb_instructions /\
       (EL j bb.bb_instructions).inst_opcode = ASSERT ==>
     ?d. lo <= d /\ d < j /\ ~inl_decode_suffix_opcode (EL d bb.bb_instructions) /\
         !p w. d < p /\ p <= j /\ w IN roots ==>
           ~MEM (Var w) (EL p bb.bb_instructions).inst_operands)
Proof
  strip_tac >>
  mp_tac (Q.INST [`hi` |-> `LENGTH bb.bb_instructions`]
    inl_decode_window_block_slice) >> simp[TAKE_LENGTH_ID_rwt]
QED

Triviality inl_decode_window_block_prefix:
  bb_well_formed bb /\ hi <= LENGTH bb.bb_instructions ==>
  (inl_decode_window_code_ok roots (TAKE hi bb.bb_instructions) <=>
   !j. j < hi /\ (EL j bb.bb_instructions).inst_opcode = ASSERT ==>
     ?d. d < j /\ ~inl_decode_suffix_opcode (EL d bb.bb_instructions) /\
         !p w. d < p /\ p <= j /\ w IN roots ==>
           ~MEM (Var w) (EL p bb.bb_instructions).inst_operands)
Proof
  mp_tac (Q.INST [`lo` |-> `0:num`] inl_decode_window_block_slice) >> simp[]
QED

Triviality inl_decode_window_block:
  bb_well_formed bb ==>
  (inl_decode_window_code_ok roots bb.bb_instructions <=>
   !j. j < LENGTH bb.bb_instructions /\ (EL j bb.bb_instructions).inst_opcode = ASSERT ==>
     ?d. d < j /\ ~inl_decode_suffix_opcode (EL d bb.bb_instructions) /\
         !p w. d < p /\ p <= j /\ w IN roots ==>
           ~MEM (Var w) (EL p bb.bb_instructions).inst_operands)
Proof
  mp_tac (Q.INST [`hi` |-> `LENGTH bb.bb_instructions`]
    inl_decode_window_block_prefix) >> simp[]
QED

Triviality inl_decode_terminated_suffix:
  is_terminator (LAST xs).inst_opcode ==>
  DROP n xs = [] \/ is_terminator (LAST (DROP n xs)).inst_opcode
Proof
  strip_tac >> Cases_on `DROP n xs = []` >> asm_rewrite_tac[] >>
  qspecl_then [`n`, `xs`]
    (mp_tac o AP_TERM ``LAST : instruction list -> instruction``) TAKE_DROP >>
  simp[rich_listTheory.LAST_APPEND_NOT_NIL]
QED

Theorem inl_decode_window_interior:
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r ==>
  (extend_decode_window_ok fn opening a mids closing r <=>
   inl_decode_window_code_ok
     (pointer_derived_vars fn {HD (EL a opening.bb_instructions).inst_outputs})
     (inl_restore_interior opening a mids closing r))
Proof
  strip_tac >>
  `?v. (EL a opening.bb_instructions).inst_outputs = [v]` by
    fs[extend_restore_ok_def, LET_THM] >>
  asm_rewrite_tac[HD] >>
  `!bb. MEM bb fn.fn_blocks ==> bb_well_formed bb` by fs[wf_function_def] >>
  `MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
   (!bb. MEM bb mids ==> MEM bb fn.fn_blocks) /\
   r < LENGTH closing.bb_instructions` by fs[extend_restore_ok_def, LET_THM, EVERY_MEM] >>
  `bb_well_formed opening /\ bb_well_formed closing /\ EVERY bb_well_formed mids` by
    (simp[EVERY_MEM] >> metis_tac[]) >>
  PURE_REWRITE_TAC[inl_restore_interior_def, extend_decode_window_ok_def, LET_THM] >>
  `!x. [v] = [x] <=> v = x` by simp[] >>
  Cases_on `opening = closing`
  >- (fs[] >>
      simp[inl_decode_suffix_opcode_def, inl_decode_window_block_slice] >> metis_tac[]) >>
  `!roots tail. inl_decode_window_code_ok roots (DROP (SUC a) opening.bb_instructions ++ tail) <=>
    inl_decode_window_code_ok roots (DROP (SUC a) opening.bb_instructions) /\
    inl_decode_window_code_ok roots tail` by
    (rpt gen_tac >> irule inl_decode_window_append >> irule inl_decode_terminated_suffix >>
     qpat_assum `bb_well_formed opening` (mp_tac o REWRITE_RULE [bb_well_formed_def]) >> simp[]) >>
  asm_rewrite_tac[] >>
  PURE_REWRITE_TAC[GSYM APPEND_ASSOC] >>
  qpat_assum `!roots tail. inl_decode_window_code_ok _ _ <=> _`
    (fn th => PURE_REWRITE_TAC[th]) >>
  `!bb. MEM bb mids ==> bb_well_formed bb` by metis_tac[EVERY_MEM] >>
  simp[EVERY_MAP, EVERY_APPEND] >>
  simp[inl_decode_window_flat, EVERY_MAP, EVERY_APPEND, EVERY_MEM,
    inl_decode_window_block_suffix, inl_decode_window_block_prefix,
    inl_decode_window_block, inl_decode_suffix_opcode_def, GSYM IMP_CONJ_THM] >> metis_tac[]
QED

Theorem inl_decode_window_code_transport:
  LENGTH dst = LENGTH src /\
  (!k. k < LENGTH src ==>
     (EL k dst).inst_opcode = (EL k src).inst_opcode /\
     (inl_decode_suffix_opcode (EL k dst) <=> inl_decode_suffix_opcode (EL k src)) /\
     (!w. w IN dst_roots /\ MEM (Var w) (EL k dst).inst_operands ==>
          ?v. v IN src_roots /\ MEM (Var v) (EL k src).inst_operands)) /\
  inl_decode_window_code_ok src_roots src ==>
  inl_decode_window_code_ok dst_roots dst
Proof
  simp[inl_decode_window_code_ok_def] >> rpt strip_tac >>
  `(EL j src).inst_opcode = ASSERT /\ j < LENGTH src` by metis_tac[] >>
  qpat_x_assum `!j. j < LENGTH src /\ _ ==> _` (qspec_then `j` mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  qexists_tac `d` >> `d < LENGTH src` by decide_tac >>
  asm_rewrite_tac[] >> conj_tac >- metis_tac[] >>
  rpt strip_tac >> `p < LENGTH src` by decide_tac >> metis_tac[]
QED

Triviality distinct_block_instruction_positions:
  !bbs. ALL_DISTINCT (FLAT (MAP (\b. b.bb_instructions) bbs)) ==>
    !bb cb i j. MEM bb bbs /\ MEM cb bbs /\
      i < LENGTH bb.bb_instructions /\ j < LENGTH cb.bb_instructions /\
      EL i bb.bb_instructions = EL j cb.bb_instructions ==> bb = cb /\ i = j
Proof
  Induct >> simp[ALL_DISTINCT_APPEND] >> rpt strip_tac >> gvs[] >>
  fs[MEM_FLAT, MEM_MAP] >> metis_tac[ALL_DISTINCT_EL_IMP, EL_MEM]
QED

Theorem inl_restore_same_position_ids:
  fn_inst_ids_distinct fn /\ MEM bb fn.fn_blocks /\ MEM cb fn.fn_blocks /\
  i < LENGTH bb.bb_instructions /\ j < LENGTH cb.bb_instructions /\
  EL i bb.bb_instructions = EL j cb.bb_instructions ==>
  bb = cb /\ i = j
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_insts fn)` by
    metis_tac[fn_inst_ids_distinct_all_distinct, ALL_DISTINCT_MAP] >>
  fs[fn_insts_def, fn_insts_blocks_flat] >>
  metis_tac[distinct_block_instruction_positions]
QED

Theorem inl_restore_same_position:
  wf_function fn /\ MEM bb fn.fn_blocks /\ MEM cb fn.fn_blocks /\
  i < LENGTH bb.bb_instructions /\ j < LENGTH cb.bb_instructions /\
  EL i bb.bb_instructions = EL j cb.bb_instructions ==>
  bb = cb /\ i = j
Proof
  metis_tac[wf_function_def, inl_restore_same_position_ids]
QED

Theorem inl_restore_interior_as_positions:
  MEM i (inl_restore_interior opening a mids closing r) <=>
  ?bb k. k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i /\
    inl_restore_inside opening a mids closing r bb k
Proof
  `!xs n. MEM i (TAKE n xs) <=>
    ?k. k < LENGTH xs /\ EL k xs = i /\ k < n` by
    (gen_tac >> gen_tac >> simp[Once MEM_EL, LENGTH_TAKE_EQ] >>
     `!k. k < (if n <= LENGTH xs then n else LENGTH xs) <=> k < LENGTH xs /\ k < n` by
       (gen_tac >> IF_CASES_TAC >> decide_tac) >>
     metis_tac[EL_TAKE]) >>
  `!xs lo. MEM i (DROP lo xs) <=>
    ?k. k < LENGTH xs /\ EL k xs = i /\ lo <= k` by
    (simp[MEM_DROP] >> rpt gen_tac >> eq_tac >> rpt strip_tac
     >- (qexists_tac `m + lo` >> simp[]) >>
     qexists_tac `k - lo` >>
     `k - lo + lo = k` by decide_tac >> simp[]) >>
  Cases_on `opening = closing` >>
  simp[inl_restore_interior_def, inl_restore_inside_def, MEM_APPEND, MEM_FLAT,
       MEM_MAP, PULL_EXISTS] >>
  eq_tac >> rpt strip_tac
  >- (`k + SUC a < LENGTH closing.bb_instructions` by decide_tac >>
      qexists_tac `k + SUC a` >>
      fs[EL_DROP] >> decide_tac)
  >- (qexists_tac `k - SUC a` >>
      `k - SUC a + SUC a = k` by decide_tac >> simp[EL_DROP] >> decide_tac)
  >- (qexistsl_tac [`opening`, `k`] >> simp[] >> decide_tac)
  >- metis_tac[MEM_EL]
  >- metis_tac[]
  >- (disj1_tac >> disj1_tac >> qexists_tac `k` >> fs[])
  >- metis_tac[MEM_EL]
  >- metis_tac[]
QED

Theorem inl_restore_interior_position_ids:
  fn_inst_ids_distinct fn /\ MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\b. MEM b fn.fn_blocks) mids /\
  MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions ==>
  (MEM (EL k bb.bb_instructions) (inl_restore_interior opening a mids closing r) <=>
   inl_restore_inside opening a mids closing r bb k)
Proof
  simp[inl_restore_interior_as_positions] >> strip_tac >> eq_tac
  >- (rpt strip_tac >>
      `MEM bb' fn.fn_blocks` by
        (qpat_x_assum `inl_restore_inside _ _ _ _ _ _ _` mp_tac >>
         Cases_on `opening = closing` >> fs[inl_restore_inside_def, EVERY_MEM] >>
         metis_tac[]) >>
      metis_tac[inl_restore_same_position_ids]) >>
  metis_tac[]
QED

Theorem inl_restore_interior_position:
  wf_function fn /\ MEM opening fn.fn_blocks /\ MEM closing fn.fn_blocks /\
  EVERY (\b. MEM b fn.fn_blocks) mids /\
  MEM bb fn.fn_blocks /\ k < LENGTH bb.bb_instructions ==>
  (MEM (EL k bb.bb_instructions) (inl_restore_interior opening a mids closing r) <=>
   inl_restore_inside opening a mids closing r bb k)
Proof
  metis_tac[wf_function_def, inl_restore_interior_position_ids]
QED


Overload extend_window_cursor =
  ``\fn opening a mids closing r (lbl,k).
    ?bb. lookup_block lbl fn.fn_blocks = SOME bb /\
         k < LENGTH bb.bb_instructions /\
         (inl_restore_inside opening a mids closing r bb k \/
          bb = closing /\ k = r)``

Theorem extend_window_cursor_entry:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  ALL_DISTINCT (fn_labels fn) ==>
  ~extend_window_cursor fn opening a mids closing r (closing.bb_label,SUC r) /\
  (!v p q. ~extend_window_cursor fn opening a mids closing r p /\
           extend_window_cursor fn opening a mids closing r q /\
           inl_restore_unwritten_edge fn v p q ==>
           p = (opening.bb_label,a) /\ q = (opening.bb_label,SUC a))
Proof
  strip_tac >>
  drule restore_window_endpoints_outside_mids >> strip_tac >>
  `!bb1 bb2. MEM bb1 fn.fn_blocks /\ MEM bb2 fn.fn_blocks /\
             bb1.bb_label = bb2.bb_label ==> bb1 = bb2` by
    (fs[MEM_EL, fn_labels_def] >> rpt strip_tac >> gvs[] >>
     metis_tac[ALL_DISTINCT_EL_IMP, EL_MAP, LENGTH_MAP]) >>
  conj_tac
  >- (simp[] >> rpt strip_tac >>
      `bb = closing` by
        (fs[extend_restore_ok_def] >> metis_tac[lookup_block_member_label]) >>
      Cases_on `opening = closing` >> gvs[inl_restore_inside_def]) >>
  rpt gen_tac >> PairCases_on `p` >> PairCases_on `q` >>
  simp[inl_restore_unwritten_edge_def, get_instruction_def, AllCaseEqs()] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 (Q.X_CHOOSE_THEN `qb` strip_assume_tac)
      (Q.X_CHOOSE_THEN `pb` strip_assume_tac))) >>
  `MEM pb fn.fn_blocks /\ pb.bb_label = p0 /\
   MEM qb fn.fn_blocks /\ qb.bb_label = q0` by
    metis_tac[lookup_block_member_label] >>
  `~inl_restore_inside opening a mids closing r pb p1 /\
    ~(pb = closing /\ p1 = r)` by metis_tac[] >>
  (Cases_on `is_terminator (EL p1 pb.bb_instructions).inst_opcode`
  >- (gvs[] >>
      Cases_on `opening = closing` >>
      fs[extend_restore_ok_def, LET_THM, EVERY_MEM, MEM_MAP, inl_restore_inside_def] >>
      rpt (qpat_x_assum `_ / _` strip_assume_tac) >>
      gvs[] >>
      (Cases_on `pb = opening` >> gvs[]
       >- (`p1 < a` by
             (Cases_on `p1 = a` >> gvs[is_terminator_def] >> decide_tac) >>
           `MEM (EL p1 opening.bb_instructions) (TAKE a opening.bb_instructions)` by
             (simp[MEM_EL, LENGTH_TAKE] >> qexists_tac `p1` >> simp[EL_TAKE]) >>
           metis_tac[])
       >- metis_tac[EL_MEM])) >>
  `p0 = q0 /\ q1 = SUC p1` by fs[] >>
  `pb = qb` by metis_tac[] >>
  gvs[] >>
  Cases_on `opening = closing` >>
  fs[extend_restore_ok_def, LET_THM, EVERY_MEM, MEM_MAP, inl_restore_inside_def] >>
  rpt (qpat_x_assum `_ / _` strip_assume_tac) >>
  gvs[] >> decide_tac)
QED

(* A repeat visit to any use of the allocation result crosses the same
   DALLOCA again. This part does not require reachability from fn's entry. *)
Theorem extend_window_root_redefined:
  wf_function fn /\ extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [root] /\
  inl_restore_confined fn opening a mids closing r ==>
  inl_restore_redefined_before_use fn closing r {root}
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all extend_window_cursor_entry >> strip_tac >>
  `MEM opening fn.fn_blocks /\ a < LENGTH opening.bb_instructions` by
    fs[extend_restore_ok_def] >>
  `lookup_block opening.bb_label fn.fn_blocks = SOME opening` by
    metis_tac[venomExecProofsTheory.MEM_lookup_block, fn_labels_def] >>
  `!p q. ~extend_window_cursor fn opening a mids closing r p /\
     inl_restore_unwritten_edge fn root p q ==>
     ~extend_window_cursor fn opening a mids closing r q` by
    (rpt strip_tac >>
     qpat_x_assum `!v p q. _ ==> _` (qspecl_then [`root`, `p`, `q`] mp_tac) >>
     asm_rewrite_tac[] >> strip_tac >>
     qpat_x_assum `inl_restore_unwritten_edge _ _ p q` mp_tac >>
     simp[inl_restore_unwritten_edge_def, get_instruction_def]) >>
  `!q. RTC (inl_restore_unwritten_edge fn root) (closing.bb_label,SUC r) q ==>
     ~extend_window_cursor fn opening a mids closing r q` by
    (ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> metis_tac[]) >>
  qpat_x_assum `!p q. _ ==> _` kall_tac >>
  qpat_x_assum `!v p q. _ ==> _` kall_tac >>
  simp_tac (srw_ss()) [inl_restore_redefined_before_use_def] >> rpt strip_tac >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl` by
    metis_tac[lookup_block_member_label] >>
  `root IN pointer_derived_vars fn {root}` by simp[roots_in_pointer_derived_vars] >>
  `MEM inst (fn_insts fn)` by
    (fs[get_instruction_def, AllCaseEqs(), fn_insts_def,
        fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM]) >>
  `inst = EL r closing.bb_instructions \/
   MEM inst (inl_restore_interior opening a mids closing r)` by
    (gvs[inl_restore_confined_def] >> metis_tac[]) >>
  `MEM closing fn.fn_blocks /\ r < LENGTH closing.bb_instructions /\
   EVERY (\b. MEM b fn.fn_blocks) mids` by fs[extend_restore_ok_def] >>
  qpat_x_assum `!q. RTC _ _ q ==> _` (qspec_then `(lbl,k)` mp_tac) >>
  simp[] >> fs[get_instruction_def, AllCaseEqs()] >>
  metis_tac[inl_restore_same_position, inl_restore_interior_position]
QED
