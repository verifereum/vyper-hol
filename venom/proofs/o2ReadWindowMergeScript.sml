Theory o2ReadWindowMerge
Ancestors
  o2DecodeAnchor simplifyCfgDefs cfgTransform venomInst list arithmetic
  decodeAbortDefs relation pred_set rich_list

Theorem merge_decode_path_window:
  no_phis b /\
  decode_path_window
    (pre ++ MAP (decode_path_inst pred) (FRONT a.bb_instructions) ++
     MAP (decode_path_inst (SOME a.bb_label)) b.bb_instructions)
    (LENGTH pre + LENGTH (FRONT a.bb_instructions) + k)
    (LENGTH pre + LENGTH (FRONT a.bb_instructions) + m) ==>
  decode_path_window
    (pre ++ MAP (decode_path_inst pred) (merge_blocks a b).bb_instructions)
    (LENGTH pre + LENGTH (FRONT a.bb_instructions) + k)
    (LENGTH pre + LENGTH (FRONT a.bb_instructions) + m)
Proof
  simp[merge_blocks_def, no_phis_def, MAP_APPEND] >>
  strip_tac >>
  `!p. MAP (decode_path_inst p) b.bb_instructions = b.bb_instructions` by
    (gen_tac >>
     `MAP (decode_path_inst p) b.bb_instructions = MAP I b.bb_instructions`
       suffices_by simp[] >>
     fs[MAP_EQ_f, EVERY_MEM, decode_path_inst_def]) >>
  fs[]
QED

Triviality prefix_writes_between:
  (!i. i < n ==> EL i xs = EL i ys) /\
  n <= LENGTH xs /\ n <= LENGTH ys /\ hi <= n ==>
  (writes_between xs v lo hi <=> writes_between ys v lo hi)
Proof
  simp[writes_between_def] >>
  rpt strip_tac >> eq_tac >> rpt strip_tac >>
  qexists_tac `i` >> simp[] >>
  `i < n /\ i < LENGTH xs /\ i < LENGTH ys` by decide_tac >>
  metis_tac[]
QED

Triviality prefix_dda:
  (!i. i < n ==> EL i xs = EL i ys) /\
  n <= LENGTH xs /\ n <= LENGTH ys ==>
  !p d. RTC (pure_dda_step xs) p d /\ p < n ==>
    RTC (pure_dda_step ys) p d /\ d < n
Proof
  strip_tac >>
  `!p d. pure_dda_step xs p d /\ p < n ==>
      pure_dda_step ys p d /\ d < n` by
    (simp[pure_dda_step_def] >> rpt strip_tac >>
     `d < n /\ p < LENGTH ys` by decide_tac >>
     `EL d ys = EL d xs /\ EL p ys = EL p xs` by metis_tac[]
     >~ [`pure_decode_opcode _`] >- metis_tac[] >>
     qexists_tac `v` >>
     `writes_between xs v (SUC d) p <=> writes_between ys v (SUC d) p`
       by (irule prefix_writes_between >> qexists_tac `n` >>
           simp[LESS_IMP_LESS_OR_EQ]) >>
     metis_tac[LESS_IMP_LESS_OR_EQ]) >>
  PURE_REWRITE_TAC[GSYM AND_IMP_INTRO] >> ho_match_mp_tac RTC_INDUCT >>
  simp[] >> metis_tac[RTC_SINGLE, RTC_TRANS]
QED

Triviality prefix_writers_pinned:
  (!i. i < n ==> EL i xs = EL i ys) /\
  n <= LENGTH xs /\ n <= LENGTH ys /\ d < k /\ k < n /\
  decode_read_writers_pinned xs k d ==>
  decode_read_writers_pinned ys k d
Proof
  strip_tac >>
  `d < n` by decide_tac >>
  rewrite_tac[decode_read_writers_pinned_def] >>
  disch_tac >> gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `decode_read_writers_pinned xs k d`
    (assume_tac o REWRITE_RULE[decode_read_writers_pinned_def]) >>
  `i < n` by decide_tac >>
  `EL d xs = EL d ys /\ EL i xs = EL i ys` by metis_tac[] >>
  qpat_x_assum `_ ==> !i. i < d /\ _ ==> _` mp_tac >>
  impl_tac >- metis_tac[] >>
  disch_then (qspec_then `i` mp_tac) >>
  impl_tac >- metis_tac[] >> rpt strip_tac >>
  qexistsl_tac [`j`, `u`, `v`] >>
  `j < n /\ u < n` by decide_tac >>
  `writes_between xs v (SUC i) u <=> writes_between ys v (SUC i) u`
    by (irule prefix_writes_between >> qexists_tac `n` >>
        simp[LESS_IMP_LESS_OR_EQ]) >>
  metis_tac[prefix_dda]
QED

Triviality prefix_anchor:
  !xs k p v. decode_path_anchored_before xs k p v ==>
    !n ys. k < n /\ p < n /\ n <= LENGTH xs /\ n <= LENGTH ys /\
      (!i. i < n ==> EL i xs = EL i ys) ==>
      decode_path_anchored_before ys k p v
Proof
  ho_match_mp_tac decode_path_anchored_before_ind >> rpt conj_tac
  >- (rpt strip_tac >>
      `j < n /\ u < n /\ k < LENGTH ys /\ MAX u p <= n`
        by (rw[MAX_DEF] >> decide_tac) >>
      irule decode_path_anchored_before_use >> simp[] >>
      qexistsl_tac [`j`, `u`] >>
      metis_tac[prefix_writes_between, prefix_dda])
  >- (rpt strip_tac >> rename1 `d < MIN k p` >>
      `d < n /\ d < LENGTH ys` by (fs[MIN_DEF, AllCaseEqs()] >> decide_tac) >>
      irule decode_path_anchored_before_pure >> qexists_tac `d` >>
      metis_tac[LESS_IMP_LESS_OR_EQ, prefix_writes_between])
  >- (rpt strip_tac >> rename1 `d < MIN k p` >>
      `d < n /\ d < LENGTH ys` by (fs[MIN_DEF, AllCaseEqs()] >> decide_tac) >>
      irule decode_path_anchored_before_phi >> qexistsl_tac [`d`, `op`] >>
      metis_tac[LESS_IMP_LESS_OR_EQ, prefix_writes_between]) >>
  rpt strip_tac >> rename1 `d < MIN k p` >>
  `d < n /\ d < k /\ d < LENGTH ys` by (fs[MIN_DEF, AllCaseEqs()] >> decide_tac) >>
  irule decode_path_anchored_before_read >> qexists_tac `d` >>
  metis_tac[LESS_IMP_LESS_OR_EQ, prefix_writes_between, prefix_writers_pinned]
QED

Theorem decode_path_window_prefix:
  decode_path_window xs k m /\ m < n /\
  n <= LENGTH xs /\ n <= LENGTH ys /\ (!i. i < n ==> EL i xs = EL i ys) ==>
  decode_path_window ys k m
Proof
  strip_tac >>
  qpat_x_assum `decode_path_window _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [decode_path_window_def]) >>
  `k < n /\ m < LENGTH ys` by decide_tac >>
  rewrite_tac[decode_path_window_def] >> rpt conj_tac
  >| [first_assum ACCEPT_TAC, first_assum ACCEPT_TAC, metis_tac[], metis_tac[],
      gen_tac >> strip_tac >>
      `p < n` by decide_tac >>
      `EL p xs = EL p ys` by metis_tac[] >>
      qpat_x_assum `!q. k < q /\ q <= m ==> _` (qspec_then `p` mp_tac) >>
      impl_tac >- simp[] >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      conj_tac >- metis_tac[] >>
      rpt strip_tac >>
      `writes_between xs v k p <=> writes_between ys v k p` by
        (irule prefix_writes_between >> qexists_tac `n` >>
         simp[LESS_IMP_LESS_OR_EQ]) >>
      `writes_between xs v k p \/ decode_path_anchored_before xs k p v`
        by metis_tac[] >>
      metis_tac[prefix_anchor]]
QED

Theorem merge_decode_path_window_left:
  decode_path_window (pre ++ MAP (decode_path_inst pred) a.bb_instructions) k m /\
  m < LENGTH pre + LENGTH (FRONT a.bb_instructions) ==>
  decode_path_window
    (pre ++ MAP (decode_path_inst pred) (merge_blocks a b).bb_instructions) k m
Proof
  strip_tac >> irule decode_path_window_prefix >>
  qexistsl_tac [`LENGTH pre + LENGTH (FRONT a.bb_instructions)`,
    `pre ++ MAP (decode_path_inst pred) a.bb_instructions`] >>
  simp[merge_blocks_def, MAP_APPEND] >>
  Cases_on `a.bb_instructions` using SNOC_CASES >>
  simp[SNOC_APPEND, FRONT_APPEND, EL_APPEND1, EL_APPEND2] >>
  rpt strip_tac >> Cases_on `i < LENGTH pre` >> simp[EL_APPEND1, EL_APPEND2]
QED

Theorem merge_decode_path_window_right_endpoints:
  no_phis b /\
  decode_path_window
    (pre ++ MAP (decode_path_inst pred) (FRONT a.bb_instructions) ++
     MAP (decode_path_inst (SOME a.bb_label)) b.bb_instructions)
    (LENGTH pre + LENGTH (FRONT a.bb_instructions) + k)
    (LENGTH pre + LENGTH (FRONT a.bb_instructions) + m) ==>
  decode_path_window
    (pre ++ MAP (decode_path_inst pred) (merge_blocks a b).bb_instructions)
    (LENGTH pre + LENGTH (FRONT a.bb_instructions) + k)
    (LENGTH pre + LENGTH (FRONT a.bb_instructions) + m) /\
  get_instruction (merge_blocks a b) (LENGTH (FRONT a.bb_instructions) + k) =
    get_instruction b k /\
  get_instruction (merge_blocks a b) (LENGTH (FRONT a.bb_instructions) + m) =
    get_instruction b m
Proof
  strip_tac >> conj_tac >- metis_tac[merge_decode_path_window] >>
  simp[merge_blocks_def, get_instruction_def, EL_APPEND2]
QED

Theorem o2_read_window_path_transport:
  o2_read_window_anchored fn bb k m /\
  (?pre'. decode_entry_path_to fn' pre' bb'.bb_label) /\
  (!pre'. decode_entry_path_to fn' pre' bb'.bb_label ==>
    ?pre xs ys.
      decode_entry_path_to fn pre bb.bb_label /\
      xs = decode_path_prefix fn NONE pre ++
           MAP (decode_path_inst (if pre = [] then NONE else SOME (LAST pre)))
               bb.bb_instructions /\
      ys = decode_path_prefix fn' NONE pre' ++
           MAP (decode_path_inst (if pre' = [] then NONE else SOME (LAST pre')))
               bb'.bb_instructions /\
      LENGTH (decode_path_prefix fn' NONE pre') + k' =
        LENGTH (decode_path_prefix fn NONE pre) + k /\
      LENGTH (decode_path_prefix fn' NONE pre') + m' =
        LENGTH (decode_path_prefix fn NONE pre) + m /\
      LENGTH (decode_path_prefix fn' NONE pre') + m' < LENGTH ys /\
      (!i. i <= LENGTH (decode_path_prefix fn' NONE pre') + m' ==> EL i xs = EL i ys)) ==>
  o2_read_window_anchored fn' bb' k' m'
Proof
  simp[o2_read_window_anchored_def] >> strip_tac >> qx_gen_tac `q'` >> strip_tac >>
  qpat_x_assum `!pre'. decode_entry_path_to fn' pre' _ ==> _`
    (qspec_then `q'` mp_tac) >>
  simp[] >> disch_then (qx_choose_then `q` strip_assume_tac) >>
  qpat_x_assum `!pre. decode_entry_path_to fn pre _ ==> _`
    (qspec_then `q` mp_tac) >>
  simp[] >> strip_tac >>
  irule decode_path_window_prefix >>
  qexistsl_tac [`SUC (LENGTH (decode_path_prefix fn' NONE q') + m')`,
    `decode_path_prefix fn NONE q ++
     MAP (decode_path_inst (if q = [] then NONE else SOME (LAST q)))
       bb.bb_instructions`] >>
  ASM_REWRITE_TAC[LT_SUC_LE] >> fs[decode_path_window_def] >>
  rpt strip_tac >> fs[] >> decide_tac
QED
