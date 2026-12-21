Theory simplifyCfgReadWindow
Ancestors
  readWindowTransport decodeAbortDefs decodeStopReach[qualified]
  simplifyCfgRoundSemantics simplifyCfgGeneratedSubst
  simplifyCfgBypassClosure simplifyCfgBypassPrecondition simplifyCfgBypassWrapper
  simplifyCfgMergePaths simplifyCfgCollapseSemantics simplifyCfgMergeClosure
  simplifyCfgFixupPrefixes simplifyCfgFixupStatic simplifyCfgFixupSemantics
  simplifyCfgStaticInterface simplifyCfgRestriction simplifyCfgLabelProps simplifyCfgDefs
  simplifyCfgStruct simplifyCfgControl simplifyCfgBypassEntry simplifyCfgBypassShape
  simplifyCfgMergeSegment o2ScfgDjumpMergeEntry o2ScfgDjumpBypassEntry
  stateEquiv venomState
  cfgTransform analysisSimProofsBase venomWf venomExecProofs
  venomInst list rich_list arithmetic pair

fun window_op op_tm =
  ``pure_decode_opcode ^op_tm \/ MEM ^op_tm [MLOAD; ILOAD; SHA3; ASSERT; NOP]``;

Triviality window_indices:
  read_window_anchored xs k m ==>
  k < LENGTH xs /\ m < LENGTH xs /\
  ^(window_op ``(EL k xs).inst_opcode``) /\ ^(window_op ``(EL m xs).inst_opcode``)
Proof
  strip_tac >>
  `k <= m` by fs[read_window_anchored_def] >>
  metis_tac[read_window_opcodes, LESS_EQ_REFL]
QED

Triviality window_not_last:
  bb_well_formed bb /\ i < LENGTH bb.bb_instructions /\
  ^(window_op ``(EL i bb.bb_instructions).inst_opcode``) ==>
  i < LENGTH (FRONT bb.bb_instructions)
Proof
  strip_tac >>
  `~is_terminator (EL i bb.bb_instructions).inst_opcode` by metis_tac[read_window_opcode] >>
  CCONTR_TAC >>
  `i = PRE (LENGTH bb.bb_instructions)` by (fs[listTheory.LENGTH_FRONT] >> decide_tac) >>
  metis_tac[bb_well_formed_def, LAST_EL]
QED

Triviality window_after_phi_prefix:
  i < LENGTH xs /\ ^(window_op ``(EL i xs).inst_opcode``) ==> phi_prefix_length xs <= i
Proof
  strip_tac >>
  `(EL i xs).inst_opcode <> PHI` by metis_tac[read_window_opcode] >>
  CCONTR_TAC >>
  mp_tac (Q.SPEC `xs` phi_prefix_all_phi) >>
  PURE_REWRITE_TAC [EVERY_EL] >>
  disch_then (qspec_then `i` mp_tac) >>
  simp[EL_TAKE, LENGTH_TAKE_EQ, phi_prefix_length_le]
QED

val window_after_phi_prefix = SIMP_RULE (srw_ss()) [] window_after_phi_prefix;

Triviality scfg_read_window_fix_phis_tail_el:
  bb_well_formed bb /\ phi_prefix_length bb.bb_instructions <= i /\
  i < LENGTH bb.bb_instructions ==>
  i < LENGTH (fix_phis_in_block ps bb).bb_instructions /\
  EL i (fix_phis_in_block ps bb).bb_instructions = EL i bb.bb_instructions
Proof
  strip_tac >>
  qabbrev_tac `n = phi_prefix_length bb.bb_instructions` >>
  `get_instruction bb i = get_instruction (fix_phis_in_block ps bb) i` by
    (irule scfg_fix_phis_tail_lookup >>
     qexistsl_tac [`TAKE n bb.bb_instructions`, `DROP n bb.bb_instructions`] >>
     fs[Abbr `n`, LENGTH_TAKE_EQ, phi_prefix_length_le, bb_well_formed_def] >>
     metis_tac[scfg_phi_suffix_nonphi]) >>
  qpat_x_assum `get_instruction bb i = _` mp_tac >>
  simp[get_instruction_def] >> IF_CASES_TAC >> simp[]
QED

Triviality fix_phi_window:
  bb_well_formed bb /\ read_window_anchored bb.bb_instructions k m ==>
  read_window_anchored (fix_phis_in_block ps bb).bb_instructions k m
Proof
  strip_tac >> qabbrev_tac `n = phi_prefix_length bb.bb_instructions` >>
  mp_tac (Q.INST [`lo` |-> `n`, `hi` |-> `LENGTH bb.bb_instructions`,
    `offset` |-> `0`, `xs` |-> `bb.bb_instructions`,
    `ys` |-> `(fix_phis_in_block ps bb).bb_instructions`] read_window_anchored_interval) >>
  simp[] >> disch_then irule >> rpt conj_tac
  >- (unabbrev_all_tac >> metis_tac[window_after_phi_prefix]) >>
  simp[Abbr `n`] >> metis_tac[scfg_read_window_fix_phis_tail_el]
QED

Triviality merge_left_window:
  bb_well_formed a /\ read_window_anchored a.bb_instructions k m ==> !b.
  read_window_anchored (FRONT a.bb_instructions ++ b.bb_instructions) k m /\
  !i. k <= i /\ i <= m ==>
    EL i (FRONT a.bb_instructions ++ b.bb_instructions) = EL i a.bb_instructions
Proof
  strip_tac >> gen_tac >>
  `!i. i < LENGTH (FRONT a.bb_instructions) ==>
    i < LENGTH (FRONT a.bb_instructions ++ b.bb_instructions) /\
    EL i (FRONT a.bb_instructions ++ b.bb_instructions) = EL i a.bb_instructions` by
    (rpt strip_tac >> fs[bb_well_formed_def] >> simp[EL_APPEND1, EL_FRONT, NULL_EQ]) >>
  drule window_indices >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `k < LENGTH (FRONT a.bb_instructions) /\ m < LENGTH (FRONT a.bb_instructions)` by
    metis_tac[window_not_last] >>
  conj_tac
  >- (mp_tac (Q.INST [`lo` |-> `0`, `hi` |-> `LENGTH (FRONT a.bb_instructions)`,
        `offset` |-> `0`, `xs` |-> `a.bb_instructions`,
        `ys` |-> `FRONT a.bb_instructions ++ b.bb_instructions`] read_window_anchored_interval) >>
  simp[] >> metis_tac[SIMP_RULE (srw_ss()) [] window_not_last]) >>
  rpt strip_tac >>
  metis_tac[LESS_EQ_LESS_TRANS]
QED

Triviality scfg_payload_execution_equiv:
  scfg_payload s t ==> execution_equiv {} s t
Proof
  simp[scfg_payload_def] >> disch_then SUBST1_TAC >>
  simp[scfg_ctrl_def, execution_equiv_def, lookup_var_def]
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

Theorem scfg_bypass_aligned_decode_read_core:
  lookup_block a.bb_label fn.fn_blocks = SOME a /\
  lookup_block b.bb_label fn.fn_blocks = SOME b /\
  can_bypass_jump fn a b /\ do_merge_jump fn a b lm = SOME (fn',lm') /\
  scfg_bypass_aligned a b s t /\
  decode_read_at fn inst s ==>
  decode_read_at fn'
    (scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) s.vs_current_bb inst) t
Proof
  strip_tac >> drule decodeStopReachTheory.decode_read_at_abort_prefix >>
  simp[in_decode_abort_prefix_def] >> strip_tac >>
  `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_member_label] >>
  `s.vs_inst_idx = t.vs_inst_idx /\ s.vs_current_bb = t.vs_current_bb /\
   s.vs_current_bb <> b.bb_label /\ scfg_payload s t` by
    fs[scfg_bypass_aligned_def, scfg_ctrl_def, scfg_payload_def] >>
  qabbrev_tac `image = scfg_bypass_image a.bb_label b.bb_label
    (HD (bb_succs b)) s.vs_current_bb` >>
  `!i. ^(window_op ``i.inst_opcode``) ==> image i = i` by
    metis_tac[markerTheory.Abbrev_def, read_window_opcode, scfg_bypass_image_ordinary] >>
  `image inst = inst` by metis_tac[decode_read_at_opcode, MEM] >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME (scfg_bypass_block a b bb)` by
    (drule_all scfg_djmp_bypass_lookup >>
     disch_then (qspec_then `t.vs_current_bb` mp_tac) >> gvs[]) >>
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
    (irule scfg_window_image >> simp[Abbr `image`] >> metis_tac[read_window_opcode, scfg_bypass_image_ordinary]) >>
  simp[] >> rpt strip_tac >>
  `t.vs_inst_idx <= j + t.vs_inst_idx /\ j + t.vs_inst_idx <= m` by decide_tac >>
  metis_tac[]
QED

Theorem scfg_bypass_aligned_decode_read:
  scfg_bypass_hyp fn a b fn' /\ scfg_bypass_aligned a b s t /\
  decode_read_at fn inst s ==>
  decode_read_at fn'
    (scfg_bypass_image a.bb_label b.bb_label (HD (bb_succs b)) s.vs_current_bb inst) t
Proof
  simp[scfg_bypass_hyp_def] >> metis_tac[scfg_bypass_aligned_decode_read_core]
QED

Theorem scfg_fix_all_phis_decode_read:
  wf_function fn /\ decode_read_at fn inst s ==>
  decode_read_at (fix_all_phis fn) inst s
Proof
  strip_tac >> drule decodeStopReachTheory.decode_read_at_abort_prefix >>
  simp[in_decode_abort_prefix_def] >> strip_tac >>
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
  `s.vs_inst_idx <= j + s.vs_inst_idx /\ j + s.vs_inst_idx <= m` by decide_tac >>
  drule_all read_window_opcodes >> strip_tac >>
  `phi_prefix_length bb.bb_instructions <= j + s.vs_inst_idx` by
    (irule window_after_phi_prefix >> conj_tac >- first_assum ACCEPT_TAC >>
     FIRST
       [disj1_tac >> first_assum ACCEPT_TAC,
        qpat_assum `MEM (EL (j + s.vs_inst_idx) bb.bb_instructions).inst_opcode
          [MLOAD; ILOAD; SHA3; ASSERT; NOP]` mp_tac >>
        simp_tac (srw_ss()) [MEM]]) >>
  irule (cj 2 scfg_read_window_fix_phis_tail_el) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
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
  drule_all merge_left_window >> disch_then (qspec_then `b` ACCEPT_TAC)
QED

Theorem scfg_chain_segment_decode_read_core:
  wf_function fn /\ can_merge_blocks fn a b /\
  lookup_block a.bb_label fn.fn_blocks = SOME a /\
  lookup_block b.bb_label fn.fn_blocks = SOME b /\
  scfg_chain_segment a b s t /\
  decode_read_at fn inst s ==>
  decode_read_at (scfg_chain fn a b) inst t
Proof
  strip_tac >> drule decodeStopReachTheory.decode_read_at_abort_prefix >>
  simp[in_decode_abort_prefix_def] >> strip_tac >>
  `bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_member_label] >>
  `a.bb_label <> b.bb_label` by metis_tac[can_merge_blocks_distinct] >>
  `b.bb_instructions <> []` by
    metis_tac[lookup_block_MEM,wf_function_bb_well_formed,bb_well_formed_def] >>
  `scfg_payload s t` by fs[scfg_chain_segment_def] >>
  qabbrev_tac `dst = if s.vs_current_bb = b.bb_label then a else bb` >>
  qabbrev_tac `off = if s.vs_current_bb = b.bb_label
                     then LENGTH (FRONT a.bb_instructions) else 0` >>
  `lookup_block t.vs_current_bb (scfg_chain fn a b).fn_blocks =
       SOME (scfg_chain_block a b dst) /\
    t.vs_inst_idx = off + s.vs_inst_idx` by
    (simp[scfg_djmp_chain_lookup] >>
     gvs[scfg_chain_segment_def, Abbr `dst`, Abbr `off`]) >>
  irule decode_read_at_transport_same_window >>
  qexistsl_tac [`bb`, `scfg_chain_block a b dst`, `fn`, `{}:string set`, `s`] >>
  simp[scfg_payload_execution_equiv] >> gen_tac >> strip_tac >>
  qabbrev_tac `merged = if dst.bb_label = a.bb_label
    then FRONT a.bb_instructions ++ b.bb_instructions else dst.bb_instructions` >>
  `read_window_anchored merged (off + s.vs_inst_idx) (off + m) /\
   !i. s.vs_inst_idx <= i /\ i <= m ==> EL (off + i) merged = EL i bb.bb_instructions` by
    (irule scfg_chain_body_window >> simp[] >> qexistsl_tac [`a`, `b`] >>
     `bb_well_formed a` by metis_tac[lookup_block_MEM, wf_function_bb_well_formed] >>
     fs[Abbr `dst`, Abbr `off`, Abbr `merged`] >>
     rpt IF_CASES_TAC >> gvs[]) >>
  `!i. ^(window_op ``i.inst_opcode``) ==> scfg_phi_image a b dst.bb_label i = i` by
    metis_tac[read_window_opcode, scfg_phi_image_nonphi] >>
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

Theorem scfg_chain_segment_decode_read:
  scfg_chain_hyp fn a b /\ scfg_chain_segment a b s t /\
  decode_read_at fn inst s ==>
  decode_read_at (scfg_chain fn a b) inst t
Proof
  metis_tac[scfg_chain_segment_decode_read_core,scfg_chain_hyp_def,scfg_chain_old_wf]
QED
