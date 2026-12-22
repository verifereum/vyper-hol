Theory o2AssignElimAnchor
Ancestors
  o2AssignElimWindow assignElimDefs assignElimMap assignElimStructure
  passSharedDefs passSharedProps decodeAbortDefs dftReadWindowProducer
  venomWf venomWfProps venomInst venomState venomFnInstsProofs venomExecProofs
  list rich_list[qualified] relation arithmetic finite_map makeSsaOrderDecodeWindow
  allocaRemapSSA

Theorem ae_dda_root_use[local]:
  (!i. i < LENGTH xs /\ kept i ==>
    pos i < LENGTH ys /\
    (EL (pos i) ys).inst_opcode = (EL i xs).inst_opcode /\
    (EL (pos i) ys).inst_outputs = (EL i xs).inst_outputs /\
    ((EL i xs).inst_opcode <> PHI ==> !w.
      MEM (Var w) (EL (pos i) ys).inst_operands <=>
      ?v. MEM (Var v) (EL i xs).inst_operands /\ root v = Var w)) /\
  (!d v. d < LENGTH xs /\ kept d /\ MEM v (EL d xs).inst_outputs ==>
    root v = Var v) /\
  (!d v a. d < LENGTH xs /\ ~kept d /\ MEM v (EL d xs).inst_outputs /\
    MEM (Var a) (EL d xs).inst_operands ==> root v = root a) /\
  (!i q v. i < LENGTH ys /\ q < LENGTH ys /\
    MEM v (EL i ys).inst_outputs /\ MEM v (EL q ys).inst_outputs ==> i = q) /\
  (!q i v. q < LENGTH ys /\ (EL q ys).inst_opcode <> PHI /\
    MEM (Var v) (EL q ys).inst_operands /\ i < LENGTH ys /\
    MEM v (EL i ys).inst_outputs ==> i < q) ==>
  !j u. RTC (pure_dda_step xs) j u ==>
    j < LENGTH xs /\ kept j /\ (EL j xs).inst_opcode <> PHI ==>
    u < LENGTH xs /\ (EL u xs).inst_opcode <> PHI /\
    !v w. MEM (Var v) (EL u xs).inst_operands /\ root v = Var w ==>
      ?q. q < LENGTH ys /\ (EL q ys).inst_opcode <> PHI /\
        RTC (pure_dda_step ys) (pos j) q /\ MEM (Var w) (EL q ys).inst_operands
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT_RIGHT1 >> conj_tac
  >- (rpt gen_tac >> strip_tac >> simp[] >> rpt strip_tac >> qexists_tac `pos j` >> metis_tac[RTC_REFL]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `pure_dda_step xs _ _` (strip_assume_tac o REWRITE_RULE [pure_dda_step_def]) >>
  rename1 `pure_decode_opcode (EL d xs).inst_opcode` >>
  rename1 `MEM z (EL d xs).inst_outputs` >>
  `d < LENGTH xs /\ (EL d xs).inst_opcode <> PHI` by
    metis_tac[LESS_TRANS, decode_window_opcode_facts] >>
  simp[] >> rpt strip_tac >>
  Cases_on `kept d`
  >- (`root z = Var z` by metis_tac[] >>
      `?q. q < LENGTH ys /\ (EL q ys).inst_opcode <> PHI /\
          RTC (pure_dda_step ys) (pos j) q /\ MEM (Var z) (EL q ys).inst_operands` by
        metis_tac[] >>
      `pos d < LENGTH ys /\ MEM z (EL (pos d) ys).inst_outputs /\
        pure_decode_opcode (EL (pos d) ys).inst_opcode` by metis_tac[] >>
      `pos d < q` by metis_tac[] >>
      `~writes_between ys z (SUC (pos d)) q` by
        (strip_tac >> fs[writes_between_def] >> `i = pos d` by (qpat_assum `!i q v. _ /\ _ /\ MEM v (EL i ys).inst_outputs /\ _ ==> i = q` (qspecl_then [`i`,`pos d`,`z`] mp_tac) >> simp[]) >> decide_tac) >>
      `pure_dda_step ys q (pos d)` by (simp[pure_dda_step_def] >> metis_tac[]) >>
      qexists_tac `pos d` >> simp[] >>
      conj_tac >- metis_tac[RTC_RULES_RIGHT1] >>
      qpat_assum `!i. i < LENGTH xs /\ _ ==> _` (qspec_then `d` mp_tac) >>
      simp[] >> metis_tac[]) >>
  `root z = Var w` by metis_tac[] >>
  metis_tac[]
QED

Theorem ae_anchor_root[local]:
  (!i. i < LENGTH xs /\ kept i ==>
    pos i < LENGTH ys /\
    (EL (pos i) ys).inst_opcode = (EL i xs).inst_opcode /\
    (EL (pos i) ys).inst_outputs = (EL i xs).inst_outputs /\
    ((EL i xs).inst_opcode <> PHI ==> !w.
      MEM (Var w) (EL (pos i) ys).inst_operands <=>
      ?v. MEM (Var v) (EL i xs).inst_operands /\ root v = Var w)) /\
  (!d v. d < LENGTH xs /\ kept d /\ MEM v (EL d xs).inst_outputs ==>
    root v = Var v) /\
  (!d v a. d < LENGTH xs /\ ~kept d /\ MEM v (EL d xs).inst_outputs /\
    MEM (Var a) (EL d xs).inst_operands ==> root v = root a) /\
  (!i q v. i < LENGTH ys /\ q < LENGTH ys /\
    MEM v (EL i ys).inst_outputs /\ MEM v (EL q ys).inst_outputs ==> i = q) /\
  (!q i v. q < LENGTH ys /\ (EL q ys).inst_opcode <> PHI /\
    MEM (Var v) (EL q ys).inst_operands /\ i < LENGTH ys /\
    MEM v (EL i ys).inst_outputs ==> i < q)  /\
  (!i j. i < j /\ i < LENGTH xs /\ kept i ==> pos i < pos j) /\
  (!i. i < LENGTH xs /\ (EL i xs).inst_opcode = ASSERT ==> kept i) /\
  (!d v w. d < LENGTH xs /\ ~kept d /\ MEM v (EL d xs).inst_outputs /\
    root v = Var w ==> ?a. MEM (Var a) (EL d xs).inst_operands /\ root a = Var w) ==>
  !src k p v. anchored_before src k p v ==>
    src = xs /\ k < LENGTH xs /\ kept k /\ (EL k xs).inst_opcode <> PHI ==>
    !w p'. root v = Var w /\
      (!i. i < LENGTH ys /\ MEM w (EL i ys).inst_outputs ==> i < p') ==>
      anchored_before ys (pos k) p' w
Proof
  strip_tac >>
  `!j u. RTC (pure_dda_step xs) j u ==>
    j < LENGTH xs /\ kept j /\ (EL j xs).inst_opcode <> PHI ==>
    u < LENGTH xs /\ (EL u xs).inst_opcode <> PHI /\
    !v w. MEM (Var v) (EL u xs).inst_operands /\ root v = Var w ==>
      ?q. q < LENGTH ys /\ (EL q ys).inst_opcode <> PHI /\
        RTC (pure_dda_step ys) (pos j) q /\ MEM (Var w) (EL q ys).inst_operands` by
    (mp_tac ae_dda_root_use >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  ho_match_mp_tac anchored_before_ind >> conj_tac >>
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  qpat_x_assum `src = xs` SUBST_ALL_TAC >>
  rpt gen_tac >> strip_tac
  >- (`j < LENGTH xs /\ kept j /\ (EL j xs).inst_opcode <> PHI` by
        (`j < LENGTH xs` by decide_tac >> simp[] >>
         Cases_on `j = k` >- simp[] >>
         `(EL j xs).inst_opcode = ASSERT` by metis_tac[] >>
         simp[] >> first_x_assum irule >> simp[]) >>
      `pos j <= pos k /\ (pos j = pos k \/ (EL (pos j) ys).inst_opcode = ASSERT)` by
        (Cases_on `j = k` >- simp[] >>
         `j < k` by decide_tac >>
         `pos j < pos k` by metis_tac[] >>
         `(EL j xs).inst_opcode = ASSERT` by metis_tac[] >>
         simp[] >> metis_tac[]) >>
      `?q. q < LENGTH ys /\ (EL q ys).inst_opcode <> PHI /\
        RTC (pure_dda_step ys) (pos j) q /\ MEM (Var w) (EL q ys).inst_operands` by metis_tac[] >>
      `q <= pos j` by
        (drule pure_dda_reaches_producer >> disch_then (qspec_then `$<` mp_tac) >>
         simp[transitive_def, pure_dda_step_def] >> metis_tac[LESS_TRANS, LESS_IMP_LESS_OR_EQ]) >>
      `!i. i < LENGTH ys /\ MEM w (EL i ys).inst_outputs ==> i < q` by metis_tac[] >>
      `~writes_between ys w (MIN q p') (MAX q p')` by
        (strip_tac >>
         qpat_x_assum `writes_between ys w _ _`
           (strip_assume_tac o REWRITE_RULE [writes_between_def]) >>
         `i < q /\ i < p'` by (conj_tac >> first_x_assum irule >> simp[]) >>
         qpat_x_assum `MIN q p' <= i` mp_tac >> simp[MIN_DEF] >> decide_tac) >>
      irule anchored_before_use >> qexistsl_tac [`pos j`,`q`] >> simp[]) >>
  rename1 `pure_decode_opcode (EL d xs).inst_opcode` >>
  rename1 `!i. i < LENGTH ys /\ MEM w (EL i ys).inst_outputs ==> i < qpos` >>
  `d < k /\ d < LENGTH xs` by (qpat_x_assum `d < MIN k p` mp_tac >> Cases_on `k < p` >> simp[MIN_DEF] >> decide_tac) >>
  Cases_on `kept d`
  >- (`root v = Var v` by metis_tac[] >> `v = w` by metis_tac[operand_11] >> qpat_x_assum `v = w` (SUBST_ALL_TAC o SYM) >>
      `pos d < LENGTH ys /\ MEM v (EL (pos d) ys).inst_outputs /\
       pure_decode_opcode (EL (pos d) ys).inst_opcode` by metis_tac[] >>
      `pos d < pos k /\ pos d < qpos` by metis_tac[] >>
      `~writes_between ys v (SUC (pos d)) qpos` by
        (strip_tac >> fs[writes_between_def] >>
         `i = pos d` by (qpat_assum `!i q v. _ /\ _ /\ MEM v (EL i ys).inst_outputs /\ _ ==> i = q`
           (qspecl_then [`i`,`pos d`,`v`] mp_tac) >> simp[]) >> decide_tac) >>
      irule anchored_before_pure >> qexists_tac `pos d` >> simp[MIN_DEF] >>
      rpt strip_tac >> rename1 `MEM (Var a) (EL (pos d) ys).inst_operands` >>
      `(EL d xs).inst_opcode <> PHI /\ (EL (pos d) ys).inst_opcode <> PHI` by
        metis_tac[decode_window_opcode_facts] >>
      `?b. MEM (Var b) (EL d xs).inst_operands /\ root b = Var a` by metis_tac[] >>
      qpat_assum `!w. MEM (Var w) (EL d xs).inst_operands ==> _`
        (qspec_then `b` mp_tac) >>
      simp[] >> metis_tac[]) >>
  `?a. MEM (Var a) (EL d xs).inst_operands /\ root a = Var w` by metis_tac[] >>
  qpat_assum `!w. MEM (Var w) (EL d xs).inst_operands ==> _`
    (qspec_then `a` mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem ae_window_root_operand[local]:
  read_window_anchored xs k m /\ kept k /\
  (!i. i < LENGTH xs /\ kept i ==>
     pos i < LENGTH ys /\ (EL (pos i) ys).inst_outputs = (EL i xs).inst_outputs) /\
  (!i j. i < j /\ i < LENGTH xs /\ kept i ==> pos i < pos j) /\
  (!d v. d < LENGTH xs /\ kept d /\ MEM v (EL d xs).inst_outputs ==> root v = Var v) /\
  (!d v w. d < LENGTH xs /\ ~kept d /\ MEM v (EL d xs).inst_outputs /\ root v = Var w ==>
    ?a. MEM (Var a) (EL d xs).inst_operands /\ root a = Var w) /\
  (!p v w q. anchored_before xs k p v /\ root v = Var w /\
    (!i. i < LENGTH ys /\ MEM w (EL i ys).inst_outputs ==> i < q) ==>
    anchored_before ys (pos k) q w) ==>
  !p v w q. k < p /\ p <= m /\ MEM (Var v) (EL p xs).inst_operands /\ root v = Var w /\
    (!i. i < LENGTH ys /\ MEM w (EL i ys).inst_outputs ==> i < q) ==>
    (?d. pos k <= d /\ d < q /\ MEM w (EL d ys).inst_outputs) \/
    anchored_before ys (pos k) q w
Proof
  strip_tac >> completeInduct_on `p` >> rpt gen_tac >> strip_tac >>
  qpat_assum `read_window_anchored xs k m`
    (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
  `(?d. k <= d /\ d < p /\ MEM v (EL d xs).inst_outputs) \/ anchored_before xs k p v` by
    metis_tac[] >>
  pop_assum strip_assume_tac >|
  [ALL_TAC, disj2_tac >> metis_tac[]] >>
  `d < LENGTH xs` by decide_tac >>
  Cases_on `kept d`
  >- (`root v = Var v` by metis_tac[] >>
      `v = w` by metis_tac[operand_11] >>
      `pos d < LENGTH ys /\ MEM w (EL (pos d) ys).inst_outputs` by metis_tac[] >>
      `pos k <= pos d` by (Cases_on `k = d` >> simp[] >> `k < d /\ k < LENGTH xs` by decide_tac >>
                            metis_tac[LESS_IMP_LESS_OR_EQ]) >>
      disj1_tac >> qexists_tac `pos d` >> simp[]) >>
  `k < d /\ d <= m` by (Cases_on `k = d` >> fs[] >> decide_tac) >>
  `?a. MEM (Var a) (EL d xs).inst_operands /\ root a = Var w` by metis_tac[] >>
  qpat_assum `!n. n < p ==> _` (qspec_then `d` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`a`,`w`,`q`] mp_tac) >> simp[]
QED

Theorem ae_list_filter[local]:
  !xs. FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) xs) =
    MAP (\i. if i.inst_opcode = PHI then i else subst_operands_map (assign_elim_copies fn) i)
        (FILTER (\i. ~ae_deleted fn i) xs)
Proof
  Induct >> simp[assign_elim_inst_def, ae_deleted_def] >>
  Cases_on `is_forwardable_assign (phi_used_vars fn) h` >> simp[] >>
  Cases_on `h.inst_opcode = PHI` >> simp[]
QED

Theorem ae_kept_output_root[local]:
  ssa_form fn /\ MEM i (fn_insts fn) /\ ~ae_deleted fn i /\ MEM v i.inst_outputs ==>
  subst_op_map (assign_elim_copies fn) (Var v) = Var v
Proof
  strip_tac >>
  `v NOTIN FDOM (assign_elim_copy fn)` by
    (strip_tac >> fs[assign_elim_copy_domain] >>
     `i = i'` by metis_tac[ssa_unique_output, MEM] >>
     gvs[ae_deleted_def]) >>
  simp[subst_op_map_def, FLOOKUP_DEF]
QED

Theorem ae_root_writer_before[local]:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  p < LENGTH bb.bb_instructions /\ d < LENGTH bb.bb_instructions /\
  (EL p bb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL p bb.bb_instructions).inst_operands /\
  subst_op_map (assign_elim_copies fn) (Var v) = Var w /\
  MEM w (EL d bb.bb_instructions).inst_outputs ==> d < p
Proof
  strip_tac >>
  `def_available_at fn bb (SOME (EL p bb.bb_instructions)) v` by
    (irule def_on_all_paths_available >> simp[] >>
     fs[fn_defs_reach_uses_def] >>
     qpat_x_assum `!bb inst. _` (qspecl_then [`bb`,`EL p bb.bb_instructions`] mp_tac) >>
     simp[EL_MEM] >> metis_tac[]) >>
  drule_all assign_elim_subst_available >> strip_tac >>
  `MEM (EL d bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM] >>
  mp_tac (Q.INST [`db` |-> `bb`, `di` |-> `EL d bb.bb_instructions`,
     `v` |-> `w`, `point` |-> `SOME (EL p bb.bb_instructions)`] assign_elim_available_writer) >>
  simp[] >> strip_tac >>
  `?i j. i < j /\ j < LENGTH bb.bb_instructions /\
     EL i bb.bb_instructions = EL d bb.bb_instructions /\
     EL j bb.bb_instructions = EL p bb.bb_instructions` by metis_tac[] >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  `i < LENGTH bb.bb_instructions` by decide_tac >>
  `d = i /\ p = j` by metis_tac[inst_ids_el_eq] >>
  decide_tac
QED

Theorem ae_block_deleted_root[local]:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  MEM i bb.bb_instructions /\ ae_deleted fn i /\ MEM v i.inst_outputs ==>
  ?a. i.inst_operands = [a] /\
      subst_op_map (assign_elim_copies fn) (Var v) =
        subst_op_map (assign_elim_copies fn) a
Proof
  strip_tac >>
  `is_forwardable_assign (phi_used_vars fn) i` by fs[ae_deleted_def] >>
  drule assign_elim_forwardable_shape >> strip_tac >> gvs[] >>
  drule_all ae_copy_root >> simp[subst_op_map_def]
QED

Theorem ae_block_anchored:
  wf_function fn /\ ssa_form fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ fn_reachable fn bb.bb_label /\
  read_window_anchored bb.bb_instructions k m /\
  ys = FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) bb.bb_instructions) /\
  k' = LENGTH (FILTER (\i. ~ae_deleted fn i) (TAKE k bb.bb_instructions)) /\
  m' = LENGTH (FILTER (\i. ~ae_deleted fn i) (TAKE m bb.bb_instructions)) ==>
  read_window_anchored ys k' m'
Proof
  strip_tac >>
  qabbrev_tac `xs = bb.bb_instructions` >>
  qabbrev_tac `keep = \i:instruction. ~ae_deleted fn i` >>
  qabbrev_tac `kept = \i:num. keep (EL i xs)` >>
  qabbrev_tac `pos = \i:num. LENGTH (FILTER keep (TAKE i xs))` >>
  qabbrev_tac `root = \v:string. subst_op_map (assign_elim_copies fn) (Var v)` >>
  `k' = pos k /\ m' = pos m` by simp[Abbr`pos`, Abbr`keep`] >>
  `ys = MAP (\i. if i.inst_opcode = PHI then i else subst_operands_map (assign_elim_copies fn) i)
     (FILTER keep xs)` by simp[ae_list_filter, Abbr`keep`] >>
  qpat_x_assum `ys = FLAT _` kall_tac >>
  `!i. i < LENGTH xs /\ kept i ==>
    pos i < LENGTH ys /\
    EL (pos i) ys = (if (EL i xs).inst_opcode = PHI then EL i xs
                     else subst_operands_map (assign_elim_copies fn) (EL i xs))` by
    (rpt strip_tac >> fs[Abbr`pos`, Abbr`kept`] >>
     simp[filter_take_lt, filter_take_el, EL_MAP]) >>
  `!q. q < LENGTH ys ==> ?d. d < LENGTH xs /\ kept d /\ pos d = q` by
    (rpt strip_tac >> fs[Abbr`kept`,Abbr`pos`] >> metis_tac[make_ssa_filter_index_back, LENGTH_MAP]) >>
  `!i j. i < j /\ i < LENGTH xs /\ kept i ==> pos i < pos j` by
    (simp[Abbr`kept`, Abbr`pos`] >> metis_tac[make_ssa_filter_count_strict]) >>
  `!i. i < LENGTH xs /\ kept i ==>
    pos i < LENGTH ys /\
    (EL (pos i) ys).inst_opcode = (EL i xs).inst_opcode /\
    (EL (pos i) ys).inst_outputs = (EL i xs).inst_outputs /\
    ((EL i xs).inst_opcode <> PHI ==> !w.
      MEM (Var w) (EL (pos i) ys).inst_operands <=>
      ?v. MEM (Var v) (EL i xs).inst_operands /\ root v = Var w)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!i. i < LENGTH xs /\ kept i ==> pos i < LENGTH ys /\ EL _ _ = _`
       (qspec_then `i` mp_tac) >> simp[] >>
     disch_then (fn th => simp[th, pin_kept_fields]) >>
     strip_tac >> simp[subst_operands_map_def, MEM_MAP, Abbr`root`] >>
     eq_tac >> rpt strip_tac
     >- (Cases_on `y` >> gvs[subst_op_map_def] >> metis_tac[]) >>
     qexists_tac `Var v` >> simp[]) >>
  `!d v. d < LENGTH xs /\ kept d /\ MEM v (EL d xs).inst_outputs ==> root v = Var v` by
    (rpt strip_tac >> simp[Abbr`root`] >> irule ae_kept_output_root >>
     simp[] >> qexists_tac `EL d xs` >> simp[] >>
     metis_tac[MEM_fn_insts, EL_MEM, markerTheory.Abbrev_def]) >>
  `!d v. d < LENGTH xs /\ ~kept d /\ MEM v (EL d xs).inst_outputs ==>
      ?a. (EL d xs).inst_operands = [a] /\
          root v = subst_op_map (assign_elim_copies fn) a` by
    (rpt strip_tac >> simp[Abbr`root`] >> irule ae_block_deleted_root >>
     simp[] >> conj_tac >- fs[Abbr`kept`, Abbr`keep`] >> qexists_tac `bb` >> fs[Abbr`xs`, EL_MEM]) >>
  `!d v a. d < LENGTH xs /\ ~kept d /\ MEM v (EL d xs).inst_outputs /\
    MEM (Var a) (EL d xs).inst_operands ==> root v = root a` by
    (rpt strip_tac >>
     qpat_x_assum `!d v. d < LENGTH xs /\ ~kept d /\ _ ==> _`
       (qspecl_then [`d`,`v`] mp_tac) >> simp[] >> strip_tac >>
     fs[Abbr`root`]) >>
  `!d v w. d < LENGTH xs /\ ~kept d /\ MEM v (EL d xs).inst_outputs /\ root v = Var w ==>
     ?a. MEM (Var a) (EL d xs).inst_operands /\ root a = Var w` by
    (rpt strip_tac >>
     qpat_x_assum `!d v. d < LENGTH xs /\ ~kept d /\ _ ==> _`
       (qspecl_then [`d`,`v`] mp_tac) >> simp[] >> strip_tac >>
     Cases_on `a` >> gvs[subst_op_map_def, Abbr`root`] >> metis_tac[]) >>
  `!i q v. i < LENGTH ys /\ q < LENGTH ys /\
    MEM v (EL i ys).inst_outputs /\ MEM v (EL q ys).inst_outputs ==> i = q` by
    (rpt strip_tac >>
     `?d. d < LENGTH xs /\ kept d /\ pos d = i` by metis_tac[] >>
     `?e. e < LENGTH xs /\ kept e /\ pos e = q` by metis_tac[] >>
     `MEM v (EL d xs).inst_outputs /\ MEM v (EL e xs).inst_outputs` by metis_tac[] >>
     `d = e` by metis_tac[ssa_no_output_overlap_inst] >> metis_tac[]) >>
  `!q i v. q < LENGTH ys /\ (EL q ys).inst_opcode <> PHI /\
    MEM (Var v) (EL q ys).inst_operands /\ i < LENGTH ys /\
    MEM v (EL i ys).inst_outputs ==> i < q` by
    (rpt strip_tac >>
     `?d. d < LENGTH xs /\ kept d /\ pos d = i` by metis_tac[] >>
     `?e. e < LENGTH xs /\ kept e /\ pos e = q` by metis_tac[] >>
     `MEM v (EL d xs).inst_outputs /\ (EL e xs).inst_opcode <> PHI` by metis_tac[] >>
     `?w. MEM (Var w) (EL e xs).inst_operands /\ root w = Var v` by metis_tac[] >>
     `d < e` by (irule ae_root_writer_before >> simp[Abbr`root`] >> metis_tac[]) >>
     metis_tac[]) >>
  `!i. i < LENGTH xs /\ (EL i xs).inst_opcode <> ASSIGN ==> kept i` by
    (simp[Abbr`kept`,Abbr`keep`,ae_deleted_def] >> metis_tac[assign_elim_forwardable_shape]) >>
  qpat_assum `read_window_anchored xs k m` (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
  `k < LENGTH xs /\ kept k /\ kept m /\ (EL k xs).inst_opcode <> PHI` by
    (conj_tac >- decide_tac >> fs[] >> metis_tac[]) >>
  `!i. i < LENGTH xs /\ (EL i xs).inst_opcode = ASSERT ==> kept i` by
    (rpt strip_tac >> qpat_assum `!i. i < LENGTH xs /\ (EL i xs).inst_opcode <> ASSIGN ==> kept i` (qspec_then `i` mp_tac) >> simp[]) >>
  `!p v w q. anchored_before xs k p v /\ root v = Var w /\
    (!i. i < LENGTH ys /\ MEM w (EL i ys).inst_outputs ==> i < q) ==>
    anchored_before ys (pos k) q w` by
    (rpt strip_tac >> mp_tac (Q.INST [`xs` |-> `xs`, `ys` |-> `ys`, `root` |-> `root`, `pos` |-> `pos`, `kept` |-> `kept`] ae_anchor_root) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`xs`,`k`,`p`,`v`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  `!p v w q. k < p /\ p <= m /\ MEM (Var v) (EL p xs).inst_operands /\ root v = Var w /\
    (!i. i < LENGTH ys /\ MEM w (EL i ys).inst_outputs ==> i < q) ==>
    (?d. pos k <= d /\ d < q /\ MEM w (EL d ys).inst_outputs) \/
    anchored_before ys (pos k) q w` by
    (mp_tac (Q.INST [`xs` |-> `xs`, `ys` |-> `ys`, `root` |-> `root`, `pos` |-> `pos`, `kept` |-> `kept`, `k` |-> `k`, `m` |-> `m`] ae_window_root_operand) >> impl_tac
     >- (rpt conj_tac
         >- (qpat_assum `read_window_anchored xs k m` ACCEPT_TAC)
         >- first_assum ACCEPT_TAC
         >- (rpt strip_tac >> qpat_assum `!i. i < LENGTH xs /\ kept i ==> pos i < LENGTH ys /\
                (EL (pos i) ys).inst_opcode = _ /\ _` (qspec_then `i` mp_tac) >> simp[])
         >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  `pos k < pos m /\ pos m < LENGTH ys` by metis_tac[] >>
  qpat_x_assum `ys = MAP _ _` kall_tac >>
  qpat_x_assum `k' = LENGTH _` kall_tac >>
  qpat_x_assum `m' = LENGTH _` kall_tac >>
  `(EL (pos k) ys).inst_opcode = (EL k xs).inst_opcode /\
    (EL (pos m) ys).inst_opcode = ASSERT` by
      (conj_tac >> qpat_assum `!i. i < LENGTH xs /\ kept i ==> pos i < LENGTH ys /\
       (EL (pos i) ys).inst_opcode = _ /\ _` (fn th => mp_tac (Q.SPEC `k` th) >> mp_tac (Q.SPEC `m` th)) >> simp[]) >>
  PURE_REWRITE_TAC [read_window_anchored_def] >>
  asm_rewrite_tac[] >>
  gen_tac >> strip_tac >>
  `?q. q < LENGTH xs /\ kept q /\ pos q = p` by
    (qpat_assum `!q. q < LENGTH ys ==> _` (qspec_then `p` mp_tac) >>
     `p < LENGTH ys` by decide_tac >> simp[]) >>
  `k < q /\ q <= m` by
    (conj_tac >- (spose_not_then assume_tac >> Cases_on `q = k` >> fs[] >>
                  `q < k` by decide_tac >> `pos q < pos k` by metis_tac[] >> decide_tac) >>
     spose_not_then assume_tac >> `m < q` by decide_tac >>
     `pos m < pos q` by metis_tac[] >> decide_tac) >>
  qpat_x_assum `!p. k < p /\ p <= m ==> _` (qspec_then `q` mp_tac) >>
  simp[] >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `(EL p ys).inst_opcode = (EL q xs).inst_opcode` by metis_tac[] >>
  conj_tac
  >- (qpat_x_assum `!i. i < LENGTH xs /\ kept i ==> pos i < LENGTH ys /\ EL _ _ = _`
      (qspec_then `q` mp_tac) >> simp[] >>
      strip_tac >> fs[subst_operands_map_def]) >>
  rpt strip_tac >>
  `(EL q xs).inst_opcode <> PHI` by metis_tac[read_window_opcode_facts, MEM] >>
  `?v0. MEM (Var v0) (EL q xs).inst_operands /\ root v0 = Var v` by metis_tac[] >>
  qpat_assum `!p v w q. k < p /\ p <= m /\ _ ==> _`
    (qspecl_then [`q`,`v0`,`v`,`p`] mp_tac) >>
  impl_tac >- (simp[] >> rpt strip_tac >> metis_tac[]) >>
  simp[]
QED

Theorem ae_block_window_slice:
  read_window_anchored xs k m /\
  ys = FLAT (MAP (assign_elim_inst (phi_used_vars fn) (assign_elim_copies fn)) xs) /\
  k' = LENGTH (FILTER (\i. ~ae_deleted fn i) (TAKE k xs)) /\
  m' = LENGTH (FILTER (\i. ~ae_deleted fn i) (TAKE m xs)) ==>
  EL k' ys = subst_operands_map (assign_elim_copies fn) (EL k xs) /\
  TAKE (m' - k') (DROP (SUC k') ys) =
    MAP (subst_operands_map (assign_elim_copies fn))
      (FILTER (\i. ~ae_deleted fn i) (TAKE (m - k) (DROP (SUC k) xs)))
Proof
  strip_tac >>
  qabbrev_tac `keep = \i:instruction. ~ae_deleted fn i` >>
  qabbrev_tac `mid = TAKE (m - k) (DROP (SUC k) xs)` >>
  qabbrev_tac `f = \i:instruction. if i.inst_opcode = PHI then i
                     else subst_operands_map (assign_elim_copies fn) i` >>
  `ys = MAP f (FILTER keep xs)` by simp[ae_list_filter, Abbr`keep`, Abbr`f`] >>
  qpat_x_assum `ys = FLAT _` kall_tac >>
  qpat_assum `read_window_anchored xs k m` (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
  `k < LENGTH xs /\ SUC k <= SUC m` by decide_tac >>
  `keep (EL k xs) /\ keep (EL m xs) /\ (EL k xs).inst_opcode <> PHI` by
    (simp[Abbr`keep`, ae_deleted_def] >> fs[] >> rpt conj_tac >> strip_tac >> drule assign_elim_forwardable_shape >> simp[]) >>
  `TAKE (SUC k) xs ++ mid = TAKE (SUC m) xs` by
    (mp_tac (Q.ISPECL [`SUC m`,`SUC k`,`xs:instruction list`] rich_listTheory.take_drop_partition) >>
     simp[Abbr`mid`]) >>
  `TAKE (SUC k) xs = TAKE k xs ++ [EL k xs]` by
    metis_tac[rich_listTheory.TAKE_EL_SNOC, ADD1, SNOC_APPEND] >>
  `TAKE (SUC m) xs = TAKE k xs ++ EL k xs::mid` by
    metis_tac[APPEND_ASSOC, APPEND] >>
  `LENGTH (FILTER keep (TAKE (SUC m) xs)) = SUC m'` by
    simp[filter_take_keep] >>
  `SUC m' = k' + 1 + LENGTH (FILTER keep mid)` by
    (qpat_x_assum `LENGTH (FILTER keep (TAKE (SUC m) xs)) = SUC m'` mp_tac >>
     simp[FILTER_APPEND_DISTRIB]) >>
  `xs = (TAKE k xs ++ EL k xs::mid) ++ DROP (SUC m) xs` by metis_tac[TAKE_DROP] >>
  `ys = MAP f (FILTER keep (TAKE k xs)) ++ f (EL k xs)::
               (MAP f (FILTER keep mid) ++ MAP f (FILTER keep (DROP (SUC m) xs)))` by
    (qpat_x_assum `ys = MAP f _` mp_tac >>
     qpat_x_assum `xs = _ ++ DROP _ _` (fn th => CONV_TAC (LAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [th])))) >>
     simp[FILTER_APPEND_DISTRIB, MAP_APPEND, APPEND_ASSOC]) >>
  `!i. MEM i mid ==> i.inst_opcode <> PHI` by
    (rpt strip_tac >> fs[Abbr`mid`,MEM_EL] >> rename1 `j < LENGTH (TAKE _ _)` >>
     `k < SUC k + j /\ SUC k + j <= m /\ j < LENGTH (DROP (SUC k) xs)` by
       (fs[LENGTH_TAKE_EQ, LENGTH_DROP, MIN_DEF] >> decide_tac) >>
     `i = EL (SUC k + j) xs` by
       (`j < m - k /\ j + SUC k < LENGTH xs` by decide_tac >>
        qpat_x_assum `i = EL j (TAKE _ _)` mp_tac >> simp[EL_TAKE, EL_DROP, ADD_COMM]) >>
     qpat_assum `!p. k < p /\ p <= m ==> _` (qspec_then `SUC k + j` mp_tac) >>
     simp[] >> metis_tac[read_window_opcode_facts, MEM]) >>
  `MAP f (FILTER keep mid) = MAP (subst_operands_map (assign_elim_copies fn)) (FILTER keep mid)` by
    (irule MAP_CONG >> simp[Abbr`f`,MEM_FILTER]) >>
  qabbrev_tac `prelist = MAP f (FILTER keep (TAKE k xs))` >>
  qabbrev_tac `midlist = MAP f (FILTER keep mid)` >>
  `LENGTH prelist = k' /\ LENGTH midlist = m' - k'` by
    (simp[Abbr`prelist`, Abbr`midlist`] >> decide_tac) >>
  qpat_x_assum `k' = LENGTH _` kall_tac >>
  qpat_x_assum `m' = LENGTH _` kall_tac >>
  qpat_x_assum `ys = prelist ++ _` SUBST_ALL_TAC >>
  conj_tac
  >- (simp[rich_listTheory.EL_APPEND2, Abbr`f`]) >>
  `DROP (SUC k') (prelist ++ f (EL k xs)::(midlist ++ MAP f (FILTER keep (DROP (SUC m) xs)))) =
   midlist ++ MAP f (FILTER keep (DROP (SUC m) xs))` by
    (qpat_x_assum `LENGTH prelist = k'` (SUBST1_TAC o SYM) >>
     mp_tac (Q.ISPECL [`prelist:instruction list`, `SUC (LENGTH (prelist:instruction list))`] DROP_APPEND2) >>
     impl_tac >- decide_tac >>
     disch_then (qspec_then `f (EL k xs)::(midlist ++ MAP f (FILTER keep (DROP (SUC m) xs)))` SUBST1_TAC) >>
     `SUC (LENGTH prelist) - LENGTH prelist = 1` by decide_tac >> simp[]) >>
  qpat_x_assum `DROP (SUC k') _ = _` SUBST1_TAC >>
  qpat_x_assum `LENGTH midlist = m' - k'` (SUBST1_TAC o SYM) >>
  REWRITE_TAC [rich_listTheory.TAKE_LENGTH_APPEND] >>
  first_assum ACCEPT_TAC
QED
