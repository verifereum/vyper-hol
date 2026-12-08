Theory dftReadWindowPreserveTrial
Ancestors dftReadWindowScheduledIntervalTrial dftReadWindowReanchorTrial
  dftReadWindowEndpointsTrial decodeAbortDefs
  dftShape dftSsaPreserve dftScheduleOrder dftStructural dftCorrectness
  dftDefs dftRunRel venomWf venomInst venomEffects passSharedDefs
  list rich_list arithmetic pred_set sorting

Triviality id_position_distinct:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\ i < LENGTH xs /\ j < LENGTH xs /\
  (EL i xs).inst_id = (EL j xs).inst_id ==> i = j
Proof
  strip_tac >>
  qspecl_then [`MAP (\i. i.inst_id) xs`,`i`,`j`] mp_tac ALL_DISTINCT_EL_IMP >>
  simp[EL_MAP]
QED

Triviality mapped_id_permutation:
  PERM (MAP (\i. i.inst_id) dst) (MAP (\i. i.inst_id) src) ==>
  ?f. (!i. i < LENGTH src ==> f i < LENGTH dst /\
         (EL (f i) dst).inst_id = (EL i src).inst_id) /\
      (!i. i < LENGTH dst ==> ?j. j < LENGTH src /\ f j = i)
Proof
  strip_tac >>
  `LENGTH src = LENGTH dst` by metis_tac[PERM_LENGTH, LENGTH_MAP] >>
  drule PERM_BIJ >> strip_tac >> qexists_tac `f` >>
  `BIJ f (count (LENGTH dst)) (count (LENGTH dst))` by fs[] >>
  qpat_x_assum `BIJ f _ _` (strip_assume_tac o REWRITE_RULE [BIJ_DEF, SURJ_DEF, IN_COUNT]) >>
  `!i. i < LENGTH dst ==> (EL i src).inst_id = (EL (f i) dst).inst_id` by
    (rpt strip_tac >>
     qpat_x_assum `MAP _ src = GENLIST _ _`
       (mp_tac o AP_TERM (Term `EL i:num list -> num`)) >>
     fs[EL_MAP, EL_GENLIST]) >>
  metis_tac[]
QED

Triviality dft_id_mapping:
  dft_block_rel bb bb' /\ src = bb.bb_instructions /\ dst = bb'.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) src) ==>
  ?f. (!i. i < LENGTH src ==> f i < LENGTH dst /\
         (EL (f i) dst).inst_id = (EL i src).inst_id /\
         (EL (f i) dst = EL i src \/
          is_flippable (EL i src).inst_opcode /\ EL (f i) dst = flip_operands (EL i src))) /\
      (!i. i < LENGTH dst ==> ?j. j < LENGTH src /\ f j = i)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `PERM (MAP (\i. i.inst_id) dst) (MAP (\i. i.inst_id) src)` by
    metis_tac[dft_block_rel_ids_perm] >>
  drule mapped_id_permutation >>
  disch_then (qx_choose_then `f` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `f` >> simp[] >>
  gen_tac >> strip_tac >>
  `f i < LENGTH dst /\ (EL (f i) dst).inst_id = (EL i src).inst_id` by metis_tac[] >>
  `MEM (EL (f i) dst) bb'.bb_instructions` by metis_tac[EL_MEM] >>
  qspecl_then [`bb`,`bb'`,`EL (f i) dst`] mp_tac dft_block_rel_origin >>
  impl_tac >- simp[] >>
  disch_then (qx_choose_then `src_inst` (map_every assume_tac o CONJUNCTS)) >>
  `src_inst = EL i src` by metis_tac[all_distinct_map_mem_inj, EL_MEM] >>
  metis_tac[]
QED

Triviality pure_decode_flip:
  pure_decode_opcode (flip_operands inst).inst_opcode <=> pure_decode_opcode inst.inst_opcode
Proof
  Cases_on `inst.inst_operands` >> simp[flip_operands_def] >>
  Cases_on `t` >> simp[flip_operands_def] >>
  Cases_on `t'` >> simp[flip_operands_def] >>
  Cases_on `inst.inst_opcode` >>
  simp[is_comparator_def, flip_comparison_opcode_def, pure_decode_opcode_def, operand_only_opcode_def]
QED

Triviality read_assert_nonflippable:
  op = ASSERT \/ MEM op [MLOAD; ILOAD; SHA3] ==> ~is_flippable op /\ ~is_pseudo op
Proof
  simp[is_flippable_def, is_commutative_def, is_comparator_def, is_pseudo_def] >>
  strip_tac >> simp[is_commutative_def, is_comparator_def, is_pseudo_def]
QED

Triviality pure_assert_nonpseudo:
  pure_decode_opcode op \/ op = ASSERT ==> ~is_pseudo op
Proof
  Cases_on `op` >> simp[pure_decode_opcode_def, operand_only_opcode_def, is_pseudo_def]
QED

Triviality suffix_pos_from_full:
  dst = prefix ++ suffix /\ EVERY (\i. is_pseudo i.inst_opcode) prefix /\
  p < LENGTH dst /\ ~is_pseudo (EL p dst).inst_opcode ==>
  LENGTH prefix <= p /\ p - LENGTH prefix < LENGTH suffix /\
  EL (p - LENGTH prefix) suffix = EL p dst
Proof
  strip_tac >> qpat_x_assum `dst = prefix ++ suffix` SUBST_ALL_TAC >>
  `LENGTH prefix <= p` by
    (spose_not_then assume_tac >>
     `p < LENGTH prefix` by decide_tac >>
     fs[EL_APPEND1, EVERY_EL] >> metis_tac[]) >>
  fs[EL_APPEND2] >> decide_tac
QED

Triviality suffix_order_position:
  dst = prefix ++ suffix /\ ALL_DISTINCT (MAP (\i. i.inst_id) dst) /\
  u < LENGTH dst /\ v < LENGTH dst /\
  id_before (MAP (\i. i.inst_id) suffix) (EL u dst).inst_id (EL v dst).inst_id ==>
  u < v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `id_before _ _ _` (strip_assume_tac o REWRITE_RULE [id_before_def]) >>
  rename1 `hi < LENGTH (MAP _ suffix)` >>
  rename1 `lo < hi` >>
  `hi < LENGTH suffix /\ lo < LENGTH suffix` by (fs[] >> decide_tac) >>
  `LENGTH prefix + lo < LENGTH dst /\ LENGTH prefix + hi < LENGTH dst` by
    (fs[] >> decide_tac) >>
  `EL (LENGTH prefix + lo) dst = EL lo suffix /\
   EL (LENGTH prefix + hi) dst = EL hi suffix` by simp[EL_APPEND2] >>
  `(EL lo suffix).inst_id = (EL u dst).inst_id /\
   (EL hi suffix).inst_id = (EL v dst).inst_id` by
    (qpat_x_assum `dst = _` kall_tac >>
     qpat_x_assum `EL lo (MAP _ suffix) = _` mp_tac >>
     qpat_x_assum `EL hi (MAP _ suffix) = _` mp_tac >> simp[EL_MAP]) >>
  `u = LENGTH prefix + lo /\ v = LENGTH prefix + hi` by metis_tac[id_position_distinct] >>
  decide_tac
QED

Triviality pseudo_pos_from_full:
  dst = prefix ++ suffix /\ EVERY (\i. ~is_pseudo i.inst_opcode) suffix /\
  p < LENGTH dst /\ is_pseudo (EL p dst).inst_opcode ==>
  p < LENGTH prefix
Proof
  strip_tac >> qpat_x_assum `dst = prefix ++ suffix` SUBST_ALL_TAC >>
  spose_not_then assume_tac >>
  `p - LENGTH prefix < LENGTH suffix` by (fs[] >> decide_tac) >>
  qpat_x_assum `EVERY _ suffix` (qspec_then `p - LENGTH prefix` mp_tac o REWRITE_RULE [EVERY_EL]) >>
  simp[EL_APPEND2] >> fs[EL_APPEND2]
QED

Triviality dft_map_comes_before_use:
  bb_well_formed bb /\ src = bb.bb_instructions /\
  dst = (dft_block order bb).bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) src) /\ non_pseudo_defs_before_uses src /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) src)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) dst) /\
  (!i. i < LENGTH src ==> f i < LENGTH dst /\
         (EL (f i) dst).inst_id = (EL i src).inst_id /\
         (EL (f i) dst = EL i src \/
          is_flippable (EL i src).inst_opcode /\ EL (f i) dst = flip_operands (EL i src))) /\
  d < LENGTH src /\ i < LENGTH src /\ ~is_pseudo (EL i src).inst_opcode /\
  MEM v (EL d src).inst_outputs /\ MEM (Var v) (EL i src).inst_operands ==>
  f d < f i
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!n. n < LENGTH src ==> _` (fn th =>
    let
      val at_i = MATCH_MP (Q.SPEC `i` th) (Q.ASSUME `i < LENGTH (src:instruction list)`)
      val at_d = MATCH_MP (Q.SPEC `d` th) (Q.ASSUME `d < LENGTH (src:instruction list)`)
    in
      map_every assume_tac (CONJUNCTS at_i @ CONJUNCTS at_d)
    end) >>
  `~is_pseudo (EL (f i) dst).inst_opcode /\ MEM (Var v) (EL (f i) dst).inst_operands` by
    metis_tac[flip_operands_var_mem, flip_operands_is_pseudo] >>
  Cases_on `is_pseudo (EL d src).inst_opcode`
  >- (qabbrev_tac `prefix = FILTER (\i. is_pseudo i.inst_opcode) src` >>
      qabbrev_tac `suffix = FILTER (\i. ~is_pseudo i.inst_opcode) dst` >>
      `dst = prefix ++ suffix` by metis_tac[dft_block_suffix_decomposition, markerTheory.Abbrev_def] >>
      `is_pseudo (EL (f d) dst).inst_opcode` by
        metis_tac[flip_operands_is_pseudo] >>
      `EVERY (\i. is_pseudo i.inst_opcode) prefix /\ EVERY (\i. ~is_pseudo i.inst_opcode) suffix` by
        (simp[Abbr `prefix`, Abbr `suffix`, EVERY_MEM, MEM_FILTER]) >>
      `f d < LENGTH prefix` by metis_tac[pseudo_pos_from_full] >>
      `LENGTH prefix <= f i` by metis_tac[suffix_pos_from_full] >>
      decide_tac) >>
  `?j. j < f i /\ (EL j dst).inst_id = (EL d src).inst_id` by
    (qspecl_then [`bb`, `order`, `EL d src`, `v`, `f i`] mp_tac dft_block_producer_position >>
     impl_tac >- gvs[EL_MEM] >>
     disch_then (qx_choose_then `j` strip_assume_tac) >>
     qexists_tac `j` >> fs[]) >>
  `j < LENGTH dst` by decide_tac >>
  `j = f d` by
    (qpat_x_assum `dst = (dft_block _ _).bb_instructions` kall_tac >>
     irule id_position_distinct >>
     qexists_tac `dst` >> simp[]) >>
  decide_tac
QED

Triviality assert_before_read_ids:
  bb_well_formed bb /\ src = bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) src) /\ non_pseudo_defs_before_uses src /\ EVERY inst_wf src /\
  i < k /\ k < LENGTH src /\ (EL i src).inst_opcode = ASSERT /\
  MEM (EL k src).inst_opcode [MLOAD; ILOAD; SHA3] ==>
  id_before (MAP (\i. i.inst_id)
    (FILTER (\i. ~is_pseudo i.inst_opcode) (dft_block order bb).bb_instructions))
    (EL i src).inst_id (EL k src).inst_id
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `src = bb.bb_instructions` SUBST_ALL_TAC >>
  `i < LENGTH bb.bb_instructions` by decide_tac >>
  `(EL i bb.bb_instructions).inst_outputs = []` by
    (qpat_x_assum `EVERY inst_wf _`
       (qspec_then `i` mp_tac o REWRITE_RULE [EVERY_EL]) >> simp[inst_wf_def]) >>
  irule dft_block_suffix_root_order >>
  fs[EL_MEM, is_pseudo_def, read_effects_def, write_effects_def] >>
  simp[id_before_def] >> qexistsl_tac [`i`, `k`] >> simp[EL_MAP]
QED

Triviality mapped_position_features:
  ((EL t dst = EL i src) \/
   (is_flippable (EL i src).inst_opcode /\ EL t dst = flip_operands (EL i src))) ==>
  (EL t dst).inst_outputs = (EL i src).inst_outputs /\
  (!v. MEM (Var v) (EL t dst).inst_operands <=> MEM (Var v) (EL i src).inst_operands) /\
  (pure_decode_opcode (EL t dst).inst_opcode <=> pure_decode_opcode (EL i src).inst_opcode) /\
  ((EL i src).inst_opcode = ASSERT \/ MEM (EL i src).inst_opcode [MLOAD; ILOAD; SHA3] ==>
     EL t dst = EL i src)
Proof
  strip_tac >> simp[flip_operands_var_mem, pure_decode_flip] >>
  strip_tac >> gvs[is_flippable_def, is_commutative_def, is_comparator_def]
QED

Triviality ssa_output_index_unique:
  !dst i j v. ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) dst)) /\
  i < LENGTH dst /\ j < LENGTH dst /\
  MEM v (EL i dst).inst_outputs /\ MEM v (EL j dst).inst_outputs ==> i = j
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  gvs[ALL_DISTINCT_APPEND] >> Cases_on `i` >> Cases_on `j` >> gvs[] >>
  metis_tac[MEM_FLAT, EL_MEM, MEM_MAP]
QED

Theorem dft_block_preserves_read_window:
  !bb order k m k' m'.
    bb_well_formed bb /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
    non_pseudo_defs_before_uses bb.bb_instructions /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) /\
    EVERY inst_wf bb.bb_instructions /\ read_window_anchored bb.bb_instructions k m /\
    k' < m' /\ m' < LENGTH (dft_block order bb).bb_instructions /\
    (EL k' (dft_block order bb).bb_instructions).inst_id = (EL k bb.bb_instructions).inst_id /\
    (EL m' (dft_block order bb).bb_instructions).inst_id = (EL m bb.bb_instructions).inst_id ==>
    read_window_anchored (dft_block order bb).bb_instructions k' m' /\
    !p. k' < p /\ p <= m' ==>
        (?q. k < q /\ q <= m /\
             EL p (dft_block order bb).bb_instructions = EL q bb.bb_instructions) \/
        pure_decode_opcode (EL p (dft_block order bb).bb_instructions).inst_opcode
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `src = bb.bb_instructions` >>
  qabbrev_tac `dst = (dft_block order bb).bb_instructions` >>
  `dft_block_rel bb (dft_block order bb)` by metis_tac[dft_block_rel_step, markerTheory.Abbrev_def] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) dst) /\
   ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) dst))` by
    metis_tac[dft_block_rel_ids_distinct, dft_block_outputs_distinct, markerTheory.Abbrev_def] >>
  `?f. (!i. i < LENGTH src ==> f i < LENGTH dst /\
         (EL (f i) dst).inst_id = (EL i src).inst_id /\
         (EL (f i) dst = EL i src \/
          is_flippable (EL i src).inst_opcode /\ EL (f i) dst = flip_operands (EL i src))) /\
      (!i. i < LENGTH dst ==> ?j. j < LENGTH src /\ f j = i)` by
    (mp_tac (Q.INST [`bb'` |-> `dft_block order bb`] dft_id_mapping) >>
     simp[Abbr `src`, Abbr `dst`]) >>
  `k < LENGTH src /\ m < LENGTH src /\ k' < LENGTH dst /\
   MEM (EL k src).inst_opcode [MLOAD; ILOAD; SHA3] /\ (EL m src).inst_opcode = ASSERT` by
    (fs[read_window_anchored_def] >> decide_tac) >>
  `k' = f k /\ m' = f m` by metis_tac[id_position_distinct] >>
  `!i. i < LENGTH src ==>
     f i < LENGTH dst /\ (EL (f i) dst).inst_outputs = (EL i src).inst_outputs /\
     (!v. MEM (Var v) (EL (f i) dst).inst_operands <=> MEM (Var v) (EL i src).inst_operands) /\
     (pure_decode_opcode (EL (f i) dst).inst_opcode <=> pure_decode_opcode (EL i src).inst_opcode) /\
     ((EL i src).inst_opcode = ASSERT \/ MEM (EL i src).inst_opcode [MLOAD; ILOAD; SHA3] ==>
       EL (f i) dst = EL i src)` by metis_tac[mapped_position_features] >>
  `EL k' dst = EL k src /\ EL m' dst = EL m src` by metis_tac[] >>
  `~is_pseudo (EL k' dst).inst_opcode /\ ~is_pseudo (EL m' dst).inst_opcode` by
    metis_tac[read_assert_nonflippable] >>
  qabbrev_tac `prefix = FILTER (\i. is_pseudo i.inst_opcode) src` >>
  qabbrev_tac `suffix = FILTER (\i. ~is_pseudo i.inst_opcode) dst` >>
  `dst = prefix ++ suffix` by metis_tac[dft_block_suffix_decomposition, markerTheory.Abbrev_def] >>
  `EVERY (\i. is_pseudo i.inst_opcode) prefix` by simp[Abbr `prefix`, EVERY_MEM, MEM_FILTER] >>
  `!i. i < k /\ (EL i src).inst_opcode = ASSERT ==> f i < f k` by
    (gen_tac >> strip_tac >>
     `i < LENGTH src` by decide_tac >>
     `id_before (MAP (\i. i.inst_id) suffix) (EL i src).inst_id (EL k src).inst_id` by
       (mp_tac (Q.INST [`bb` |-> `bb:basic_block`, `order` |-> `order:string list`] assert_before_read_ids) >>
        simp[Abbr `suffix`, Abbr `dst`, Abbr `src`]) >>
     `f i < LENGTH dst /\ (EL (f i) dst).inst_id = (EL i src).inst_id /\
      f k < LENGTH dst /\ (EL (f k) dst).inst_id = (EL k src).inst_id` by metis_tac[] >>
     irule suffix_order_position >> qexistsl_tac [`dst`, `prefix`, `suffix`] >>
     qpat_x_assum `dst = prefix ++ suffix` (fn th => assume_tac (SYM th)) >> simp[]) >>
  `!d i v. d < LENGTH src /\ i < LENGTH src /\ ~is_pseudo (EL i src).inst_opcode /\
           MEM v (EL d src).inst_outputs /\ MEM (Var v) (EL i src).inst_operands ==> f d < f i` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     mp_tac (Q.INST [`bb` |-> `bb:basic_block`, `order` |-> `order:string list`]
              dft_map_comes_before_use) >>
     impl_tac >- (rpt conj_tac >> simp[markerTheory.Abbrev_def] >> metis_tac[]) >> simp[]) >>
  `!i. i < LENGTH src /\ (EL i src).inst_opcode = ASSERT ==> (EL i src).inst_outputs = []` by
    (gen_tac >> strip_tac >>
     qpat_assum `EVERY inst_wf src` (qspec_then `i` mp_tac o REWRITE_RULE [EVERY_EL]) >>
     simp[inst_wf_def]) >>
  `!v i j. i < LENGTH dst /\ j < LENGTH dst /\
           MEM v (EL i dst).inst_outputs /\ MEM v (EL j dst).inst_outputs ==> i = j` by
    metis_tac[ssa_output_index_unique] >>
  `LENGTH prefix <= k' /\ LENGTH prefix <= m' /\
   k' - LENGTH prefix < LENGTH suffix /\ m' - LENGTH prefix < LENGTH suffix /\
   EL (k' - LENGTH prefix) suffix = EL k' dst /\ EL (m' - LENGTH prefix) suffix = EL m' dst` by
    metis_tac[suffix_pos_from_full] >>
  `!r. k' < r /\ r <= m' ==>
      (pure_decode_opcode (EL r dst).inst_opcode \/ (EL r dst).inst_opcode = ASSERT) /\
      (!v. MEM (Var v) (EL r dst).inst_operands ==>
         (?i. k' <= i /\ i < r /\ MEM v (EL i dst).inst_outputs) \/ anchored_before dst k' r v) /\
      ((?q. k < q /\ q <= m /\ EL r dst = EL q src) \/ pure_decode_opcode (EL r dst).inst_opcode)` by
  (gen_tac >> strip_tac >>
    `LENGTH prefix <= r /\ r < LENGTH dst /\
     k' - LENGTH prefix < m' - LENGTH prefix /\
     k' - LENGTH prefix < r - LENGTH prefix /\ r - LENGTH prefix <= m' - LENGTH prefix` by decide_tac >>
    `EL (r - LENGTH prefix) suffix = EL r dst` by
      (qpat_x_assum `dst = prefix ++ suffix` SUBST_ALL_TAC >> simp[EL_APPEND2]) >>
    qpat_x_assum `dst = prefix ++ suffix` kall_tac >>
    `?q. q < LENGTH src /\ (EL q src).inst_id = (EL r dst).inst_id /\
          ((k < q /\ q <= m) \/
           (q < k /\ pure_decode_opcode (EL q src).inst_opcode /\
            !w. MEM (Var w) (EL q src).inst_operands ==> anchored_before src k q w))` by
      (mp_tac (Q.INST [`a` |-> `k' - LENGTH (prefix:instruction list)`, `b` |-> `m' - LENGTH (prefix:instruction list)`,
                      `out_suffix` |-> `suffix:instruction list`]
               dft_block_read_window_interval) >>
       impl_tac
       >- (rpt conj_tac >> simp[markerTheory.Abbrev_def] >> metis_tac[]) >>
       disch_then (qspec_then `r - LENGTH (prefix:instruction list)` mp_tac) >> metis_tac[]) >>
    `f q = r` by metis_tac[id_position_distinct] >>
    `pure_decode_opcode (EL q src).inst_opcode \/ (EL q src).inst_opcode = ASSERT` by
      (fs[read_window_anchored_def] >> metis_tac[]) >>
    `pure_decode_opcode (EL r dst).inst_opcode \/ (EL r dst).inst_opcode = ASSERT` by
      metis_tac[] >>
    `!v. MEM (Var v) (EL r dst).inst_operands ==>
       (?i. k' <= i /\ i < r /\ MEM v (EL i dst).inst_outputs) \/ anchored_before dst k' r v` by
      (gen_tac >> strip_tac >>
       `MEM (Var v) (EL q src).inst_operands /\ ~is_pseudo (EL q src).inst_opcode` by
         metis_tac[pure_assert_nonpseudo] >>
       mp_tac (Q.INST [`src` |-> `src:instruction list`, `dst` |-> `dst:instruction list`,
                      `k` |-> `k:num`, `m` |-> `m:num`, `f` |-> `f:num -> num`]
               read_window_operand_transport) >>
       impl_tac >- (rpt conj_tac >> metis_tac[]) >>
       disch_then (qspecl_then [`r`,`q`,`v`] mp_tac) >> metis_tac[]) >>
    qpat_assum `q < LENGTH src` (fn bound =>
      qpat_assum `f q = r` (fn position =>
      qpat_assum `!i. i < LENGTH src ==> _ /\ _ /\ _ /\ (pure_decode_opcode _ <=> _) /\ _`
        (strip_assume_tac o PURE_ONCE_REWRITE_RULE [position] o C MATCH_MP bound o Q.SPEC `q`))) >>
    fs[] >> disj1_tac >> qexists_tac `q` >> simp[]) >>
  fs[read_window_anchored_def] >>
  qpat_assum `!r. k' < r /\ r <= m' ==> _` (fn th =>
    POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[th])
QED

Theorem dft_block_preserves_read_window_anchor:
  !bb order k m k' m'.
    bb_well_formed bb /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
    non_pseudo_defs_before_uses bb.bb_instructions /\
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) /\
    EVERY inst_wf bb.bb_instructions /\ read_window_anchored bb.bb_instructions k m /\
    k' < m' /\ m' < LENGTH (dft_block order bb).bb_instructions /\
    (EL k' (dft_block order bb).bb_instructions).inst_id = (EL k bb.bb_instructions).inst_id /\
    (EL m' (dft_block order bb).bb_instructions).inst_id = (EL m bb.bb_instructions).inst_id ==>
    read_window_anchored (dft_block order bb).bb_instructions k' m'
Proof
  metis_tac[dft_block_preserves_read_window]
QED

Theorem dft_block_read_window_anchored:
  !order func bb k m.
    wf_ssa func /\ wf_function func /\ fn_inst_wf func /\ MEM bb func.fn_blocks /\
    read_window_anchored bb.bb_instructions k m /\ read_feeds bb.bb_instructions k m ==>
    ?k' m'.
      EL k' (dft_block order bb).bb_instructions = EL k bb.bb_instructions /\
      EL m' (dft_block order bb).bb_instructions = EL m bb.bb_instructions /\
      read_window_anchored (dft_block order bb).bb_instructions k' m' /\
      !p. k' < p /\ p <= m' ==>
          (?q. k < q /\ q <= m /\
               EL p (dft_block order bb).bb_instructions = EL q bb.bb_instructions) \/
          pure_decode_opcode (EL p (dft_block order bb).bb_instructions).inst_opcode
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all wf_fn_initial_dft_inv >>
  disch_then (qspec_then `bb` mp_tac o REWRITE_RULE [dft_inv_def, EVERY_MEM]) >>
  simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY inst_wf bb.bb_instructions` by metis_tac[fn_inst_wf_def, EVERY_MEM] >>
  qspecl_then [`order`,`func`,`bb`,`k`,`m`] mp_tac dft_block_read_window_endpoints >>
  simp[] >> strip_tac >> qexistsl_tac [`k'`,`m'`] >> simp[] >>
  qspecl_then [`bb`,`order`,`k`,`m`,`k'`,`m'`] mp_tac dft_block_preserves_read_window >> simp[]
QED

Triviality dft_block_read_assert_pair:
  bb_well_formed bb /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  non_pseudo_defs_before_uses bb.bb_instructions /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) /\
  EVERY inst_wf bb.bb_instructions /\
  MEM read_inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ assert_inst.inst_opcode = ASSERT /\
  k < LENGTH bb.bb_instructions /\ m < LENGTH bb.bb_instructions /\
  EL k bb.bb_instructions = read_inst /\ EL m bb.bb_instructions = assert_inst /\
  (m < k \/ read_window_anchored bb.bb_instructions k m) ==>
  ?k' m'. k' < LENGTH (dft_block order bb).bb_instructions /\
          m' < LENGTH (dft_block order bb).bb_instructions /\
          EL k' (dft_block order bb).bb_instructions = read_inst /\
          EL m' (dft_block order bb).bb_instructions = assert_inst /\
          (m' < k' \/ read_window_anchored (dft_block order bb).bb_instructions k' m')
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `src = bb.bb_instructions` >>
  qabbrev_tac `dst = (dft_block order bb).bb_instructions` >>
  `dft_block_rel bb (dft_block order bb)` by metis_tac[dft_block_rel_step, markerTheory.Abbrev_def] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) dst)` by
    metis_tac[dft_block_rel_ids_distinct, markerTheory.Abbrev_def] >>
  `?f. (!i. i < LENGTH src ==> f i < LENGTH dst /\
         (EL (f i) dst).inst_id = (EL i src).inst_id /\
         (EL (f i) dst = EL i src \/
          is_flippable (EL i src).inst_opcode /\ EL (f i) dst = flip_operands (EL i src))) /\
      (!i. i < LENGTH dst ==> ?j. j < LENGTH src /\ f j = i)` by
    (mp_tac (Q.INST [`bb'` |-> `dft_block order bb`] dft_id_mapping) >>
     simp[Abbr `src`, Abbr `dst`]) >>
  `f k < LENGTH dst /\ f m < LENGTH dst /\ EL (f k) dst = read_inst /\ EL (f m) dst = assert_inst` by
    metis_tac[mapped_position_features] >>
  qexistsl_tac [`f k`, `f m`] >>
  `f k <> f m` by
    (strip_tac >> `read_inst = assert_inst` by metis_tac[] >> gvs[]) >>
  `m < k ==> f m < f k` by
    (strip_tac >>
     qabbrev_tac `prefix = FILTER (\i. is_pseudo i.inst_opcode) src` >>
     qabbrev_tac `suffix = FILTER (\i. ~is_pseudo i.inst_opcode) dst` >>
     `dst = prefix ++ suffix` by metis_tac[dft_block_suffix_decomposition, markerTheory.Abbrev_def] >>
     `id_before (MAP (\i. i.inst_id) suffix) assert_inst.inst_id read_inst.inst_id` by
       (mp_tac (Q.INST [`i` |-> `m:num`] assert_before_read_ids) >>
        qpat_x_assum `dst = prefix ++ suffix` kall_tac >>
        simp[Abbr `suffix`, Abbr `src`, Abbr `dst`] >> fs[]) >>
     metis_tac[suffix_order_position]) >>
  Cases_on `f m < f k` >> simp[] >>
  `f k < f m` by decide_tac >>
  `read_window_anchored src k m` by metis_tac[] >>
  qspecl_then [`bb`, `order`, `k`, `m`, `f k`, `f m`] mp_tac
    dft_block_preserves_read_window_anchor >>
  fs[Abbr `src`, Abbr `dst`]
QED

Triviality dft_process_one_preserves_block_property:
  (!bb order. bb_well_formed bb /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
              non_pseudo_defs_before_uses bb.bb_instructions /\
              ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) /\
              EVERY inst_wf bb.bb_instructions /\ P bb ==> P (dft_block order bb)) /\
  dft_inv st.dls_blocks /\ EVERY (\bb. EVERY inst_wf bb.bb_instructions /\ P bb) st.dls_blocks ==>
  EVERY (\bb. EVERY inst_wf bb.bb_instructions /\ P bb)
    (FST (dft_process_one cfg lr fn st lbl)).dls_blocks
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[dft_process_one_def, LET_THM] >>
  Cases_on `lookup_block lbl st.dls_blocks` >> simp[] >>
  rename1 `SOME bb` >>
  `MEM bb st.dls_blocks` by metis_tac[lookup_block_def, venomExecPropsTheory.FIND_MEM] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  irule every_map_replace >> simp[] >>
  `EVERY inst_wf bb.bb_instructions /\ P bb` by (fs[EVERY_MEM] >> metis_tac[]) >>
  conj_tac >- metis_tac[dft_block_inst_wf] >>
  qpat_x_assum `!b order. _ ==> P (dft_block order b)` irule >>
  fs[dft_inv_def, EVERY_MEM] >> metis_tac[]
QED

Triviality dft_loop_preserves_block_property:
  !n cfg lr fn trip.
    (!bb order. bb_well_formed bb /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
                non_pseudo_defs_before_uses bb.bb_instructions /\
                ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) /\
                EVERY inst_wf bb.bb_instructions /\ P bb ==> P (dft_block order bb)) /\
    dft_inv (FST trip).dls_blocks /\
    EVERY (\bb. EVERY inst_wf bb.bb_instructions /\ P bb) (FST trip).dls_blocks ==>
    EVERY (\bb. EVERY inst_wf bb.bb_instructions /\ P bb)
      (FST (FUNPOW (dft_loop_step cfg lr fn) n trip)).dls_blocks
Proof
  Induct >> simp[FUNPOW_SUC] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `cur = FUNPOW (dft_loop_step cfg lr fn) n trip` >>
  `dft_inv (FST cur).dls_blocks` by
    metis_tac[funpow_dft_loop_preserves_inv, markerTheory.Abbrev_def] >>
  `EVERY (\bb. EVERY inst_wf bb.bb_instructions /\ P bb) (FST cur).dls_blocks` by
    (simp[Abbr `cur`] >> first_x_assum irule >> simp[]) >>
  qpat_x_assum `Abbrev (cur = _)` kall_tac >>
  PairCases_on `cur` >> fs[] >>
  simp[dft_loop_step_def, LET_THM] >>
  IF_CASES_TAC >> simp[] >> Cases_on `cur1` >> simp[] >>
  `EVERY (\bb. EVERY inst_wf bb.bb_instructions /\ P bb)
    (FST (dft_process_one cfg lr fn cur0 h)).dls_blocks` by
    (irule dft_process_one_preserves_block_property >> fs[]) >>
  pairarg_tac >> gvs[] >> IF_CASES_TAC >> simp[]
QED

Theorem dft_fn_read_assert_pair:
  wf_ssa func /\ wf_function func /\ fn_inst_wf func /\
  lookup_block lbl func.fn_blocks = SOME bb /\
  lookup_block lbl (dft_fn func).fn_blocks = SOME bb' /\
  read_window_anchored bb.bb_instructions k m ==>
  ?i j. i < LENGTH bb'.bb_instructions /\ j < LENGTH bb'.bb_instructions /\
        EL i bb'.bb_instructions = EL k bb.bb_instructions /\
        EL j bb'.bb_instructions = EL m bb.bb_instructions /\
        (j < i \/ read_window_anchored bb'.bb_instructions i j)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `read_inst = EL k bb.bb_instructions` >>
  qabbrev_tac `assert_inst = EL m bb.bb_instructions` >>
  `k < LENGTH bb.bb_instructions /\ m < LENGTH bb.bb_instructions /\
   MEM read_inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ assert_inst.inst_opcode = ASSERT` by
    (fs[read_window_anchored_def, Abbr `read_inst`, Abbr `assert_inst`] >> decide_tac) >>
  qabbrev_tac `P = \b. b.bb_label = lbl ==>
    ?i j. i < LENGTH b.bb_instructions /\ j < LENGTH b.bb_instructions /\
          EL i b.bb_instructions = read_inst /\ EL j b.bb_instructions = assert_inst /\
          (j < i \/ read_window_anchored b.bb_instructions i j)` >>
  `!b order. bb_well_formed b /\ ALL_DISTINCT (MAP (\i. i.inst_id) b.bb_instructions) /\
     non_pseudo_defs_before_uses b.bb_instructions /\
     ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) b.bb_instructions)) /\
     EVERY inst_wf b.bb_instructions /\ P b ==> P (dft_block order b)` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `(dft_block order b).bb_label = b.bb_label` by simp[dft_block_def, LET_THM] >>
     fs[Abbr `P`] >>
     strip_tac >>
     `?i j. i < LENGTH b.bb_instructions /\ j < LENGTH b.bb_instructions /\
          EL i b.bb_instructions = read_inst /\ EL j b.bb_instructions = assert_inst /\
          (j < i \/ read_window_anchored b.bb_instructions i j)` by metis_tac[] >>
     mp_tac (Q.INST [`bb` |-> `b:basic_block`, `k` |-> `i:num`, `m` |-> `j:num`]
              dft_block_read_assert_pair) >>
     simp[]) >>
  `dft_inv func.fn_blocks` by metis_tac[wf_fn_initial_dft_inv] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) func.fn_blocks)` by fs[wf_function_def, fn_labels_def] >>
  `EVERY (\b. EVERY inst_wf b.bb_instructions /\ P b) func.fn_blocks` by
    (simp[EVERY_MEM, Abbr `P`] >> rpt strip_tac
     >- (fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
     `lookup_block lbl func.fn_blocks = SOME b` by
       (irule venomExecPropsTheory.MEM_lookup_block >> simp[]) >>
     `b = bb` by metis_tac[optionTheory.SOME_11] >>
     qexistsl_tac [`k`, `m`] >> gvs[]) >>
  `EVERY (\b. EVERY inst_wf b.bb_instructions /\ P b) (dft_fn func).fn_blocks` by
    (simp[dft_fn_def, LET_THM] >>
     CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >> simp[] >>
     irule dft_loop_preserves_block_property >> simp[]) >>
  `MEM bb' (dft_fn func).fn_blocks /\ bb'.bb_label = lbl` by
    metis_tac[venomExecPropsTheory.lookup_block_MEM, venomExecPropsTheory.lookup_block_label] >>
  `P bb'` by (fs[EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `P bb'` mp_tac >> simp[Abbr `P`, Abbr `read_inst`, Abbr `assert_inst`]
QED

Theorem dft_fn_preserves_read_window_anchor:
  wf_ssa func /\ wf_function func /\ fn_inst_wf func /\
  lookup_block lbl func.fn_blocks = SOME bb /\
  lookup_block lbl (dft_fn func).fn_blocks = SOME bb' /\
  read_window_anchored bb.bb_instructions k m /\
  k' < m' /\ m' < LENGTH bb'.bb_instructions /\
  EL k' bb'.bb_instructions = EL k bb.bb_instructions /\
  EL m' bb'.bb_instructions = EL m bb.bb_instructions ==>
  read_window_anchored bb'.bb_instructions k' m'
Proof
  strip_tac >> drule_all dft_fn_read_assert_pair >> strip_tac >>
  `MEM bb' (dft_fn func).fn_blocks` by metis_tac[venomExecPropsTheory.lookup_block_MEM] >>
  `dft_inv (dft_fn func).fn_blocks` by (irule dft_fn_dft_inv >> simp[]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb'.bb_instructions)` by
    (qpat_x_assum `dft_inv (dft_fn func).fn_blocks`
       (qspec_then `bb'` mp_tac o REWRITE_RULE [dft_inv_def, EVERY_MEM]) >> simp[]) >>
  `i = k' /\ j = m'` by
    (`k' < LENGTH bb'.bb_instructions` by decide_tac >>
     metis_tac[id_position_distinct]) >>
  gvs[]
QED
