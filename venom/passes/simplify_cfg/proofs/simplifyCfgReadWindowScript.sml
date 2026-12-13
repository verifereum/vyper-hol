Theory simplifyCfgReadWindow
Ancestors
  readWindowTransport decodeAbortDefs
  simplifyCfgRoundSemantics simplifyCfgGeneratedSubst
  simplifyCfgBypassClosure simplifyCfgBypassPrecondition simplifyCfgBypassWrapper
  simplifyCfgMergePaths simplifyCfgCollapseSemantics simplifyCfgMergeClosure
  simplifyCfgFixupPrefixes simplifyCfgFixupStatic simplifyCfgFixupSemantics
  simplifyCfgStaticInterface simplifyCfgRestriction simplifyCfgLabelProps simplifyCfgDefs
  simplifyCfgStruct simplifyCfgControl simplifyCfgBypassEntry simplifyCfgBypassShape
  simplifyCfgMergeSegment stateEquiv venomState
  cfgTransform analysisSimProofsBase venomWf venomExecProofs
  venomInst list rich_list arithmetic pair

fun window_op op_tm =
  ``pure_decode_opcode ^op_tm \/ MEM ^op_tm [MLOAD; ILOAD; SHA3; ASSERT; NOP]``;

Triviality window_opcode:
  ^(window_op ``op:opcode``) ==> op <> PHI /\ ~is_terminator op
Proof
  rw[pure_decode_opcode_def, operand_only_opcode_def] >> gvs[is_terminator_def]
QED

Triviality window_indices:
  read_window_anchored xs k m ==>
  k < LENGTH xs /\ m < LENGTH xs /\
  ^(window_op ``(EL k xs).inst_opcode``) /\ ^(window_op ``(EL m xs).inst_opcode``)
Proof
  simp[read_window_anchored_def] >> metis_tac[LESS_TRANS]
QED

Triviality window_not_last:
  bb_well_formed bb /\ i < LENGTH bb.bb_instructions /\
  ^(window_op ``(EL i bb.bb_instructions).inst_opcode``) ==>
  i < LENGTH (FRONT bb.bb_instructions)
Proof
  strip_tac >>
  `~is_terminator (EL i bb.bb_instructions).inst_opcode` by metis_tac[window_opcode] >>
  CCONTR_TAC >>
  `i = PRE (LENGTH bb.bb_instructions)` by (fs[listTheory.LENGTH_FRONT] >> decide_tac) >>
  metis_tac[bb_well_formed_def, LAST_EL]
QED

Triviality window_after_phi_prefix:
  i < LENGTH xs /\ ^(window_op ``(EL i xs).inst_opcode``) ==> phi_prefix_length xs <= i
Proof
  strip_tac >>
  `(EL i xs).inst_opcode <> PHI` by metis_tac[window_opcode] >>
  CCONTR_TAC >>
  mp_tac (Q.SPEC `xs` phi_prefix_all_phi) >>
  PURE_REWRITE_TAC [EVERY_EL] >>
  disch_then (qspec_then `i` mp_tac) >>
  simp[EL_TAKE, LENGTH_TAKE_EQ, phi_prefix_length_le]
QED

val window_after_phi_prefix = SIMP_RULE (srw_ss()) [] window_after_phi_prefix;

Triviality fix_phi_window:
  bb_well_formed bb /\ read_window_anchored bb.bb_instructions k m ==>
  read_window_anchored (fix_phis_in_block ps bb).bb_instructions k m /\
  get_instruction (fix_phis_in_block ps bb) k = get_instruction bb k /\
  get_instruction (fix_phis_in_block ps bb) m = get_instruction bb m
Proof
  strip_tac >>
  qabbrev_tac `n = phi_prefix_length bb.bb_instructions` >>
  `!i. n <= i ==> get_instruction (fix_phis_in_block ps bb) i = get_instruction bb i` by
    (rpt strip_tac >> sym_tac >> irule scfg_fix_phis_tail_lookup >>
     qexistsl_tac [`TAKE n bb.bb_instructions`, `DROP n bb.bb_instructions`] >>
     fs[Abbr `n`, LENGTH_TAKE_EQ, phi_prefix_length_le, TAKE_DROP, bb_well_formed_def] >>
     irule scfg_phi_suffix_nonphi >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (mp_tac (Q.INST [`lo` |-> `n`, `hi` |-> `LENGTH bb.bb_instructions`,
        `offset` |-> `0`, `xs` |-> `bb.bb_instructions`,
        `ys` |-> `(fix_phis_in_block ps bb).bb_instructions`] read_window_anchored_interval) >>
      simp[] >> disch_then irule >> rpt conj_tac
      >- (unabbrev_all_tac >> metis_tac[window_after_phi_prefix])
      >> rpt strip_tac >>
      qpat_x_assum `!i. n <= i ==> _` (qspec_then `i` mp_tac) >>
      simp[get_instruction_def, scfg_fix_phis_length]) >>
  drule window_indices >>
  simp[Abbr `n`] >> metis_tac[window_after_phi_prefix]
QED

val windows = ``λf g. !lbl bb k m.
  fn_reachable f lbl /\ lookup_block lbl f.fn_blocks = SOME bb /\
  read_window_anchored bb.bb_instructions k m ==>
  ?bb' off. lookup_block bb'.bb_label g.fn_blocks = SOME bb' /\
    fn_reachable g bb'.bb_label /\
    read_window_anchored bb'.bb_instructions (off + k) (off + m) /\
    get_instruction bb' (off + k) = get_instruction bb k /\
    get_instruction bb' (off + m) = get_instruction bb m``;

fun windows_between src dst =
  rhs (concl (DEPTH_CONV BETA_CONV ``^windows ^src ^dst``));

Triviality windows_refl:
  ^(windows_between ``f:ir_function`` ``f:ir_function``)
Proof
  rpt strip_tac >>
  qexistsl_tac [`bb`, `0`] >> simp[] >>
  metis_tac[lookup_block_member_label]
QED

Triviality windows_trans:
  ^(windows_between ``f:ir_function`` ``g:ir_function``) /\ ^(windows_between ``g:ir_function`` ``h:ir_function``) ==> ^(windows_between ``f:ir_function`` ``h:ir_function``)
Proof
  rpt gen_tac >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt strip_tac >>
  qpat_x_assum `!l bb k m. fn_reachable f l /\ _ ==> _`
    (drule_all_then strip_assume_tac) >>
  qpat_x_assum `!l bb k m. fn_reachable g l /\ _ ==> _`
    (drule_all_then strip_assume_tac) >>
  rename1 `read_window_anchored result.bb_instructions (q + (p + k)) _` >>
  qexistsl_tac [`result`, `q + p`] >>
  PURE_REWRITE_TAC [GSYM ADD_ASSOC] >> metis_tac[]
QED

Triviality cleanup_windows:
  scfg_static f ==> ^(windows_between ``f:ir_function`` ``(fix_all_phis (remove_unreachable_blocks f))``)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `r = remove_unreachable_blocks f` >>
  `wf_function f` by metis_tac[scfg_static_wf] >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def, fn_labels_def] >>
  `lookup_block lbl r.fn_blocks = SOME bb` by
    metis_tac[scfg_restriction_lookup_reachable, markerTheory.Abbrev_def] >>
  qexistsl_tac [`fix_phis_in_block (pred_labels r bb.bb_label) bb`, `0`] >>
  `bb.bb_label = lbl` by metis_tac[lookup_block_member_label] >>
  simp[bb_label_fix_phis_in_block, scfg_fix_all_phis_lookup] >>
  `scfg_normalized (fix_all_phis r)` by
    metis_tac[scfg_normalized_cleanup, markerTheory.Abbrev_def] >>
  `lookup_block lbl (fix_all_phis r).fn_blocks =
    SOME (fix_phis_in_block (pred_labels r bb.bb_label) bb)` by
    simp[scfg_fix_all_phis_lookup] >>
  `fn_reachable (fix_all_phis r) lbl` by
    metis_tac[scfg_normalized_reachable, lookup_block_member_label] >>
  simp[] >> irule fix_phi_window >>
  metis_tac[lookup_block_MEM, wf_function_bb_well_formed,
            remove_unreachable_blocks_wf, markerTheory.Abbrev_def]
QED

Triviality chain_phi_image_window:
  read_window_anchored xs k m ==> !a b l.
  read_window_anchored (MAP (scfg_phi_image a b l) xs) k m /\
  EL k (MAP (scfg_phi_image a b l) xs) = EL k xs /\
  EL m (MAP (scfg_phi_image a b l) xs) = EL m xs
Proof
  strip_tac >> rpt gen_tac >>
  `!i. ^(window_op ``i.inst_opcode``) ==> scfg_phi_image a b l i = i` by
    (gen_tac >> disch_tac >> drule window_opcode >> simp[scfg_phi_image_def]) >>
  conj_tac
  >- (irule read_window_anchored_map >> simp[] >>
      qpat_x_assum `!i. _ ==> scfg_phi_image _ _ _ i = i`
           (assume_tac o SIMP_RULE (srw_ss()) []) >>
      metis_tac[]) >>
  drule window_indices >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `scfg_phi_image a b l (EL k xs) = EL k xs /\
   scfg_phi_image a b l (EL m xs) = EL m xs` by metis_tac[] >>
  simp[EL_MAP]
QED

Triviality merge_left_window:
  bb_well_formed a /\ read_window_anchored a.bb_instructions k m ==> !b.
  read_window_anchored (FRONT a.bb_instructions ++ b.bb_instructions) k m /\
  EL k (FRONT a.bb_instructions ++ b.bb_instructions) = EL k a.bb_instructions /\
  EL m (FRONT a.bb_instructions ++ b.bb_instructions) = EL m a.bb_instructions
Proof
  strip_tac >> gen_tac >>
  `!i. i < LENGTH (FRONT a.bb_instructions) ==>
    i < LENGTH (FRONT a.bb_instructions ++ b.bb_instructions) /\
    EL i (FRONT a.bb_instructions ++ b.bb_instructions) = EL i a.bb_instructions` by
    (rpt strip_tac >> fs[bb_well_formed_def] >> simp[EL_APPEND1, EL_FRONT, NULL_EQ]) >>
  drule window_indices >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `k < LENGTH (FRONT a.bb_instructions) /\ m < LENGTH (FRONT a.bb_instructions)` by
    metis_tac[window_not_last] >>
  simp[] >>
  mp_tac (Q.INST [`lo` |-> `0`, `hi` |-> `LENGTH (FRONT a.bb_instructions)`,
        `offset` |-> `0`, `xs` |-> `a.bb_instructions`,
        `ys` |-> `FRONT a.bb_instructions ++ b.bb_instructions`] read_window_anchored_interval) >>
  simp[] >> metis_tac[SIMP_RULE (srw_ss()) [] window_not_last]
QED

Triviality chain_window_pair:
  scfg_chain_hyp f a b /\
  lookup_block lbl f.fn_blocks = SOME bb /\
  read_window_anchored bb.bb_instructions k m ==>
  ?bb' off. lookup_block bb'.bb_label (scfg_chain f a b).fn_blocks = SOME bb' /\
    read_window_anchored bb'.bb_instructions (off + k) (off + m) /\
    get_instruction bb' (off + k) = get_instruction bb k /\
    get_instruction bb' (off + m) = get_instruction bb m
Proof
  strip_tac >>
  `bb.bb_label = lbl` by metis_tac[lookup_block_member_label] >>
  `a.bb_label <> b.bb_label` by metis_tac[scfg_chain_hyp_def, can_merge_blocks_distinct] >>
  `wf_function f` by metis_tac[scfg_chain_old_wf] >>
  drule scfg_chain_lookup_eq >>
  disch_then assume_tac >>
  Cases_on `lbl = b.bb_label`
  >- (fs[scfg_chain_hyp_def] >>
      `bb = b` by metis_tac[optionTheory.SOME_11] >> gvs[] >>
      qexistsl_tac [`scfg_chain_block a b a`, `LENGTH (FRONT a.bb_instructions)`] >>
      qpat_x_assum `!l. lookup_block l (scfg_chain f a b).fn_blocks = _`
        (qspec_then `a.bb_label` assume_tac) >>
      `read_window_anchored (FRONT a.bb_instructions ++ b.bb_instructions)
         (LENGTH (FRONT a.bb_instructions) + k)
         (LENGTH (FRONT a.bb_instructions) + m)` by
        metis_tac[prepend_read_window_anchored] >>
      qpat_assum `read_window_anchored (FRONT _ ++ _) _ _`
        (mp_tac o MATCH_MP chain_phi_image_window) >>
      disch_then (qspecl_then [`a`, `b`, `a.bb_label`] (map_every assume_tac o CONJUNCTS)) >>
      `k < LENGTH b.bb_instructions /\ m < LENGTH b.bb_instructions` by
        metis_tac[window_indices] >>
      fs[scfg_chain_block_def, get_instruction_def, EL_APPEND2]) >>
  qexistsl_tac [`scfg_chain_block a b bb`, `0`] >>
  qpat_x_assum `!l. lookup_block l (scfg_chain f a b).fn_blocks = _`
    (qspec_then `lbl` assume_tac) >>
  Cases_on `lbl = a.bb_label`
  >- (fs[scfg_chain_hyp_def] >>
      `bb = a` by metis_tac[optionTheory.SOME_11] >> gvs[] >>
      `bb_well_formed a` by metis_tac[lookup_block_MEM, wf_function_bb_well_formed] >>
      drule_all merge_left_window >> disch_then (qspec_then `b` strip_assume_tac) >>
      qpat_assum `read_window_anchored (FRONT _ ++ _) _ _`
        (mp_tac o MATCH_MP chain_phi_image_window) >>
      disch_then (qspecl_then [`a`, `b`, `a.bb_label`] strip_assume_tac) >>
      `k < LENGTH (FRONT a.bb_instructions ++ b.bb_instructions) /\
       m < LENGTH (FRONT a.bb_instructions ++ b.bb_instructions)` by metis_tac[window_indices] >>
      `k < LENGTH a.bb_instructions /\ m < LENGTH a.bb_instructions` by
        metis_tac[window_indices] >>
      fs[scfg_chain_block_def, get_instruction_def]) >>
  drule chain_phi_image_window >>
  disch_then (qspecl_then [`a`, `b`, `lbl`] strip_assume_tac) >>
  `k < LENGTH bb.bb_instructions /\ m < LENGTH bb.bb_instructions` by
    metis_tac[window_indices] >>
  fs[scfg_chain_block_def, get_instruction_def]
QED

Triviality normalized_target_reachable:
  scfg_normalized g /\ lookup_block l g.fn_blocks = SOME bb ==> fn_reachable g l
Proof
  metis_tac[scfg_normalized_reachable, lookup_block_member_label]
QED

Triviality chain_windows:
  scfg_chain_hyp f a b ==> ^(windows_between ``f:ir_function`` ``(scfg_chain f a b)``)
Proof
  rpt strip_tac >> drule_all chain_window_pair >> strip_tac >>
  `scfg_normalized (scfg_chain f a b)` by metis_tac[scfg_chain_normalized] >>
  metis_tac[normalized_target_reachable]
QED

Triviality bypass_windows:
  scfg_bypass_hyp f a b g ==> ^(windows_between ``f:ir_function`` ``g:ir_function``)
Proof
  rpt strip_tac >>
  `lbl <> b.bb_label` by
    (strip_tac >> gvs[scfg_bypass_hyp_def, can_bypass_jump_def, read_window_anchored_def] >> decide_tac) >>
  `bb.bb_label = lbl` by metis_tac[lookup_block_member_label] >>
  drule scfg_bypass_lookup_eq >> disch_then (qspec_then `lbl` assume_tac) >>
  qabbrev_tac `bt = scfg_bypass_block a b bb` >>
  qexistsl_tac [`bt`, `0`] >>
  `bt.bb_label = lbl /\ lookup_block lbl g.fn_blocks = SOME bt` by
    fs[Abbr `bt`] >>
  `fn_reachable g lbl` by metis_tac[normalized_target_reachable, scfg_bypass_normalized] >>
  simp[] >>
  qabbrev_tac `image = scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) bb.bb_label` >>
  `bt.bb_instructions = MAP image bb.bb_instructions` by
    (simp[Abbr `bt`, Abbr `image`, scfg_bypass_block_def] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  `!i. ^(window_op ``i.inst_opcode``) ==> image i = i` by
    (gen_tac >> disch_tac >> drule window_opcode >>
     simp[Abbr `image`, scfg_bypass_image_def, scfg_bypass_term_def, update_phi_bypass_def]) >>
  drule window_indices >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `image (EL k bb.bb_instructions) = EL k bb.bb_instructions /\
   image (EL m bb.bb_instructions) = EL m bb.bb_instructions` by metis_tac[] >>
  simp[get_instruction_def, EL_MAP] >>
  irule read_window_anchored_map >> simp[] >>
  `!i. (image i).inst_outputs = i.inst_outputs` by simp[Abbr `image`] >>
  qpat_x_assum `!i. _ ==> image i = i` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  metis_tac[]
QED

Triviality collapse_windows:
  scfg_normalized f ==>
  ^(windows_between ``f:ir_function`` ``(FST (collapse_dfs f lm visited lbl))``)
Proof
  mp_tac (Q.INST [`R` |-> `λf g. scfg_normalized g /\ ^(windows_between ``f:ir_function`` ``g:ir_function``)`]
    scfg_collapse_joint_relation) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  impl_tac
  >- (rpt conj_tac
      >- metis_tac[windows_refl]
      >- (qx_genl_tac [`src`, `mid`, `dst`] >>
          disch_then (map_every assume_tac o CONJUNCTS) >>
          conj_tac >- first_assum ACCEPT_TAC >>
          mp_tac (Q.INST [`f` |-> `src`, `g` |-> `mid`, `h` |-> `dst`] windows_trans) >>
          impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
          disch_then ACCEPT_TAC)
      >- simp[]
      >- metis_tac[chain_windows, scfg_chain_normalized]
      >> rpt gen_tac >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      drule_all scfg_try_bypass_choice >>
      disch_then (DISJ_CASES_THEN2 SUBST_ALL_TAC strip_assume_tac)
      >- (conj_tac >- first_assum ACCEPT_TAC >> MATCH_ACCEPT_TAC windows_refl) >>
      conj_tac
      >- (drule scfg_bypass_normalized >> disch_then ACCEPT_TAC) >>
      drule bypass_windows >> disch_then ACCEPT_TAC) >>
  disch_then (qspecl_then [`f`, `lm`, `visited`, `lbl`] mp_tac o CONJUNCT1) >>
  disch_then (fn th => disch_then (ACCEPT_TAC o CONJUNCT2 o MATCH_MP th))
QED

Theorem simplify_cfg_round_with_labels_read_window_anchored:
  scfg_static f ==> !lbl bb k m.
    fn_reachable f lbl /\ lookup_block lbl f.fn_blocks = SOME bb /\
    read_window_anchored bb.bb_instructions k m ==>
    ?bb' off. lookup_block bb'.bb_label (FST (simplify_cfg_round_with_labels f)).fn_blocks = SOME bb' /\
      fn_reachable (FST (simplify_cfg_round_with_labels f)) bb'.bb_label /\
      read_window_anchored bb'.bb_instructions (off + k) (off + m) /\
      get_instruction bb' (off + k) = get_instruction bb k /\
      get_instruction bb' (off + m) = get_instruction bb m
Proof
  strip_tac >>
  Cases_on `fn_entry_label f`
  >- (asm_simp_tac std_ss [simplify_cfg_round_with_labels_def, optionTheory.option_case_def, FST] >>
      MATCH_ACCEPT_TAC windows_refl) >>
  qabbrev_tac `clean = fix_all_phis (remove_unreachable_blocks f)` >>
  `scfg_normalized clean` by metis_tac[scfg_normalized_cleanup, markerTheory.Abbrev_def] >>
  Cases_on `collapse_dfs clean [] [] x` >> PairCases_on `r` >>
  `scfg_normalized q` by metis_tac[scfg_collapse_normalized] >>
  `ALL_DISTINCT (fn_labels clean)` by
    fs[scfg_normalized_def, scfg_static_def, wf_function_def, fn_labels_def] >>
  `subst_block_labels_fn r0 q = q` by metis_tac[scfg_collapse_subst_identity] >>
  `^(windows_between ``f:ir_function`` ``clean:ir_function``)` by
    (qpat_assum `Abbrev (clean = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     drule cleanup_windows >> disch_then ACCEPT_TAC) >>
  `^(windows_between ``clean:ir_function`` ``q:ir_function``)` by
    (mp_tac (Q.INST [`f` |-> `clean`, `lm` |-> `[]`, `visited` |-> `[]`,
       `lbl` |-> `x`] collapse_windows) >>
     asm_simp_tac std_ss [FST]) >>
  `^(windows_between ``q:ir_function`` ``(fix_all_phis (remove_unreachable_blocks q))``)` by
    qpat_assum `scfg_normalized q`
      (ACCEPT_TAC o MATCH_MP cleanup_windows o MATCH_MP scfg_normalized_static) >>
  `FST (simplify_cfg_round_with_labels f) = fix_all_phis (remove_unreachable_blocks q)` by
    (Cases_on `r0 = []` >> gvs[simplify_cfg_round_with_labels_def, Abbr `clean`]) >>
  PURE_ASM_REWRITE_TAC [] >>
  `^(windows_between ``f:ir_function`` ``q:ir_function``)` by
    (mp_tac (Q.INST [`g` |-> `clean`, `h` |-> `q`] windows_trans) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  mp_tac (Q.INST [`g` |-> `q`, `h` |-> `fix_all_phis (remove_unreachable_blocks q)`] windows_trans) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem simplify_cfg_fn_with_labels_read_window_anchored:
  scfg_static f ==> !lbl bb k m.
    fn_reachable f lbl /\ lookup_block lbl f.fn_blocks = SOME bb /\
    read_window_anchored bb.bb_instructions k m ==>
    ?bb' off. lookup_block bb'.bb_label (FST (simplify_cfg_fn_with_labels f)).fn_blocks = SOME bb' /\
      fn_reachable (FST (simplify_cfg_fn_with_labels f)) bb'.bb_label /\
      read_window_anchored bb'.bb_instructions (off + k) (off + m) /\
      get_instruction bb' (off + k) = get_instruction bb k /\
      get_instruction bb' (off + m) = get_instruction bb m
Proof
  strip_tac >> PURE_REWRITE_TAC [simplify_cfg_fn_with_labels_def] >>
  mp_tac (Q.INST [`R` |-> `^windows`] scfg_iter_relation) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  impl_tac
  >- (rpt conj_tac
      >- (rpt gen_tac >> disch_tac >> MATCH_ACCEPT_TAC windows_refl)
      >- MATCH_ACCEPT_TAC windows_trans
      >> MATCH_ACCEPT_TAC simplify_cfg_round_with_labels_read_window_anchored) >>
  disch_then (qspecl_then [`LENGTH f.fn_blocks`, `f`] mp_tac) >>
  disch_then (fn th => first_assum (ACCEPT_TAC o MATCH_MP th))
QED

Triviality scfg_payload_execution_equiv:
  scfg_payload s t ==> execution_equiv {} s t
Proof
  simp[scfg_payload_def] >> disch_then SUBST1_TAC >>
  simp[scfg_ctrl_def, execution_equiv_def, lookup_var_def]
QED

Triviality scfg_decode_read_block:
  decode_read_at fn inst st ==>
  ?bb. lookup_block st.vs_current_bb fn.fn_blocks = SOME bb
Proof
  simp[decode_read_at_def] >> metis_tac[]
QED

Triviality scfg_window_image:
  read_window_anchored xs k m /\
  (!i. (pure_decode_opcode i.inst_opcode \/
        MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==> image i = i) /\
  (!i. (image i).inst_outputs = i.inst_outputs) ==>
  read_window_anchored (MAP image xs) k m /\
  !i. k <= i /\ i <= m ==> EL i (MAP image xs) = EL i xs
Proof
  strip_tac >> conj_tac >- metis_tac[read_window_anchored_map] >>
  rpt strip_tac >> drule_all read_window_opcodes >> strip_tac >> simp[EL_MAP] >> metis_tac[]
QED

Theorem scfg_bypass_aligned_decode_read:
  scfg_bypass_hyp fn a b fn' /\ scfg_bypass_aligned a b s t /\
  decode_read_at fn inst s ==>
  decode_read_at fn'
    (scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) s.vs_current_bb inst) t
Proof
  strip_tac >> drule scfg_decode_read_block >> strip_tac >>
  `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_member_label] >>
  `s.vs_inst_idx = t.vs_inst_idx /\ s.vs_current_bb = t.vs_current_bb /\
   s.vs_current_bb <> b.bb_label /\ scfg_payload s t` by
    fs[scfg_bypass_aligned_def, scfg_ctrl_def, scfg_payload_def] >>
  qabbrev_tac `image = scfg_bypass_image a.bb_label b.bb_label
    (HD (bb_succs b)) s.vs_current_bb` >>
  `!i. ^(window_op ``i.inst_opcode``) ==> image i = i` by
    metis_tac[markerTheory.Abbrev_def, window_opcode, scfg_bypass_image_ordinary] >>
  `image inst = inst` by fs[decode_read_at_def] >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME (scfg_bypass_block a b bb)` by
    (drule scfg_bypass_lookup_eq >> disch_then (qspec_then `t.vs_current_bb` mp_tac) >> gvs[]) >>
  `(scfg_bypass_block a b bb).bb_instructions = MAP image bb.bb_instructions` by
    (simp[Abbr `image`, scfg_bypass_block_def] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  gvs[] >>
  irule decode_read_at_transport_same_window >>
  qexistsl_tac [`bb`, `scfg_bypass_block a b bb`, `fn`, `{}:string set`, `s`] >>
  simp[scfg_payload_execution_equiv] >>
  gen_tac >> strip_tac >>
  `t.vs_inst_idx < m` by fs[read_window_anchored_def] >>
  `t.vs_inst_idx + (m - t.vs_inst_idx) = m` by decide_tac >>
  `read_window_anchored (MAP image bb.bb_instructions) t.vs_inst_idx m /\
    !i. t.vs_inst_idx <= i /\ i <= m ==>
      EL i (MAP image bb.bb_instructions) = EL i bb.bb_instructions` by
    (irule scfg_window_image >> simp[Abbr `image`] >> metis_tac[window_opcode, scfg_bypass_image_ordinary]) >>
  simp[] >> rpt strip_tac >>
  `t.vs_inst_idx <= j + t.vs_inst_idx /\ j + t.vs_inst_idx <= m` by decide_tac >>
  metis_tac[]
QED

Triviality scfg_fix_phis_tail_read_index:
  bb_well_formed bb /\ i < LENGTH bb.bb_instructions /\
  ^(window_op ``(EL i bb.bb_instructions).inst_opcode``) ==>
  EL i (fix_phis_in_block ps bb).bb_instructions = EL i bb.bb_instructions
Proof
  strip_tac >>
  qabbrev_tac `n = phi_prefix_length bb.bb_instructions` >>
  `n <= i` by fs[Abbr `n`, window_after_phi_prefix] >>
  `get_instruction bb i = get_instruction (fix_phis_in_block ps bb) i` by
    (irule scfg_fix_phis_tail_lookup >>
     qexistsl_tac [`TAKE n bb.bb_instructions`, `DROP n bb.bb_instructions`] >>
     fs[Abbr `n`, LENGTH_TAKE_EQ, phi_prefix_length_le, bb_well_formed_def] >>
     metis_tac[scfg_phi_suffix_nonphi]) >>
  qpat_x_assum `get_instruction bb i = _` mp_tac >>
  simp[get_instruction_def] >> IF_CASES_TAC >> simp[]
QED

Theorem scfg_fix_all_phis_decode_read:
  wf_function fn /\ decode_read_at fn inst s ==>
  decode_read_at (fix_all_phis fn) inst s
Proof
  strip_tac >> drule scfg_decode_read_block >> strip_tac >>
  `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_member_label] >>
  `bb_well_formed bb` by metis_tac[lookup_block_MEM, wf_function_bb_well_formed] >>
  irule decode_read_at_transport_same_window >>
  qexistsl_tac [`bb`, `fix_phis_in_block (pred_labels fn bb.bb_label) bb`,
    `fn`, `{}:string set`, `s`] >>
  simp[scfg_fix_all_phis_lookup, execution_equiv_def] >>
  rpt strip_tac >>
  `s.vs_inst_idx < m` by fs[read_window_anchored_def] >>
  `s.vs_inst_idx + (m - s.vs_inst_idx) = m` by decide_tac
  >- metis_tac[fix_phi_window] >>
  irule scfg_fix_phis_tail_read_index >> simp[] >>
  `s.vs_inst_idx <= j + s.vs_inst_idx /\ j + s.vs_inst_idx <= m` by decide_tac >>
  drule_all read_window_opcodes >> simp[]
QED

Triviality scfg_chain_body_window:
  (xs = a.bb_instructions /\ off = 0 /\
   ys = FRONT a.bb_instructions ++ b.bb_instructions /\ bb_well_formed a \/
   xs = b.bb_instructions /\ off = LENGTH (FRONT a.bb_instructions) /\
   ys = FRONT a.bb_instructions ++ b.bb_instructions \/
   xs = ys /\ off = 0) /\ read_window_anchored xs k m ==>
  read_window_anchored ys (off + k) (off + m) /\
  !i. k <= i /\ i <= m ==> EL (off + i) ys = EL i xs
Proof
  strip_tac >> gvs[prepend_read_window_anchored, EL_APPEND2] >>
  conj_tac
  >- (drule_all merge_left_window >> disch_then (qspec_then `b` strip_assume_tac) >> simp[]) >>
  rpt strip_tac >>
  `i < LENGTH (FRONT a.bb_instructions)` by metis_tac[read_window_opcodes, window_not_last] >>
  fs[bb_well_formed_def] >> simp[EL_APPEND1, EL_FRONT, NULL_EQ]
QED

Theorem scfg_chain_segment_decode_read:
  scfg_chain_hyp fn a b /\ scfg_chain_segment a b s t /\
  decode_read_at fn inst s ==>
  decode_read_at (scfg_chain fn a b) inst t
Proof
  strip_tac >> drule scfg_decode_read_block >> strip_tac >>
  `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_member_label] >>
  `a.bb_label <> b.bb_label /\ wf_function fn` by
    metis_tac[scfg_chain_hyp_def, can_merge_blocks_distinct, scfg_chain_old_wf] >>
  `scfg_payload s t` by fs[scfg_chain_segment_def] >>
  qabbrev_tac `dst = if s.vs_current_bb = b.bb_label then a else bb` >>
  qabbrev_tac `off = if s.vs_current_bb = b.bb_label
                     then LENGTH (FRONT a.bb_instructions) else 0` >>
  `lookup_block t.vs_current_bb (scfg_chain fn a b).fn_blocks =
       SOME (scfg_chain_block a b dst) /\
    t.vs_inst_idx = off + s.vs_inst_idx` by
    (drule scfg_chain_lookup_eq >> strip_tac >>
     gvs[scfg_chain_segment_def, scfg_chain_hyp_def, Abbr `dst`, Abbr `off`]) >>
  irule decode_read_at_transport_same_window >>
  qexistsl_tac [`bb`, `scfg_chain_block a b dst`, `fn`, `{}:string set`, `s`] >>
  simp[scfg_payload_execution_equiv] >> gen_tac >> strip_tac >>
  qabbrev_tac `merged = if dst.bb_label = a.bb_label
    then FRONT a.bb_instructions ++ b.bb_instructions else dst.bb_instructions` >>
  `read_window_anchored merged (off + s.vs_inst_idx) (off + m) /\
   !i. s.vs_inst_idx <= i /\ i <= m ==> EL (off + i) merged = EL i bb.bb_instructions` by
    (irule scfg_chain_body_window >> simp[] >> qexistsl_tac [`a`, `b`] >>
     `bb_well_formed a` by metis_tac[lookup_block_MEM, wf_function_bb_well_formed, scfg_chain_hyp_def] >>
     fs[scfg_chain_hyp_def, Abbr `dst`, Abbr `off`, Abbr `merged`] >>
     rpt IF_CASES_TAC >> gvs[]) >>
  `!i. ^(window_op ``i.inst_opcode``) ==> scfg_phi_image a b dst.bb_label i = i` by
    metis_tac[window_opcode, scfg_phi_image_nonphi] >>
  `(scfg_chain_block a b dst).bb_instructions =
      MAP (scfg_phi_image a b dst.bb_label) merged` by
    simp[scfg_chain_block_def, Abbr `merged`] >>
  `read_window_anchored (MAP (scfg_phi_image a b dst.bb_label) merged)
      (off + s.vs_inst_idx) (off + m) /\
    !i. off + s.vs_inst_idx <= i /\ i <= off + m ==>
      EL i (MAP (scfg_phi_image a b dst.bb_label) merged) = EL i merged` by
    (irule scfg_window_image >> simp[] >> metis_tac[MEM]) >>
  `s.vs_inst_idx < m` by fs[read_window_anchored_def] >>
  `off + s.vs_inst_idx + (m - s.vs_inst_idx) = off + m` by decide_tac >>
  qpat_assum `(scfg_chain_block a b dst).bb_instructions = _`
    (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `off + s.vs_inst_idx + (m - s.vs_inst_idx) = off + m`
    (fn th => PURE_REWRITE_TAC [th]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> strip_tac >>
  `off + s.vs_inst_idx <= off + (s.vs_inst_idx + j) /\
    off + (s.vs_inst_idx + j) <= off + m /\
    s.vs_inst_idx <= s.vs_inst_idx + j /\ s.vs_inst_idx + j <= m /\
    j + (off + s.vs_inst_idx) = off + (s.vs_inst_idx + j) /\
    j + s.vs_inst_idx = s.vs_inst_idx + j` by decide_tac >>
  metis_tac[]
QED
