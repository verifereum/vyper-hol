Theory o2ScfgDjumpStickyShape
Ancestors
  o2ScfgDjumpMergeRun o2ScfgDjumpBypassRun simplifyCfgMergePaths
  simplifyCfgCleanup simplifyCfgReachuses simplifyCfgPhiRepair
  o1PassLift simplifyCfgSimTools
  o2ScfgDjumpInvariantDefs o2ScfgDjumpWitnessSteps o2ScfgDjumpStickyAssert
  o2ScfgDjumpRoundShape o2ScfgDjumpBypassShape o2ScfgDjumpRoundPhi o2ScfgDjumpPhiFixups simplifyCfgInvariant
  simplifyCfgFixupSemantics simplifyCfgReferences simplifyCfgPhiShape
  o2ScfgDjumpStickyFrame o2ScfgDjumpAnchors stackPlanTypes venomExecProofs unitLabelMapIdentity
  o2ScfgDjumpRegion simplifyCfgDefs simplifyCfgStruct simplifyCfgWfssa
  simplifyCfgBypassDataflow simplifyCfgLabelProps simplifyCfgGraphShape
  simplifyCfgChainDataflow simplifyCfgShape venomInst venomWf
  cfgTransform cfgWf o2UnitShapeDefs list rich_list pred_set relation

Overload protected_scfg_label[local] = Term `\f P p.
  ?bb. lookup_block p f.fn_blocks = SOME bb /\ bb.bb_instructions <> [] /\
    (bb_succs bb = [] \/
     (?c t e. (LAST bb.bb_instructions).inst_opcode = JNZ /\
        (LAST bb.bb_instructions).inst_operands = [c; Label t; Label e] /\
        !x. RTC (fn_succ f) t x ==> ~reach_avoiding f P e x) \/
     (?i. MEM i (FRONT bb.bb_instructions) /\ i.inst_opcode = ASSERT) \/
     (?d n. d <> n /\ d <> p /\ djmp_lists f d p /\
        fn_entry_label f = SOME n /\ fn_succ f n p /\ fn_succ f n d))`

Triviality fn_succ_lookup:
  lookup_block p f.fn_blocks = SOME bb /\ MEM q (bb_succs bb) ==> fn_succ f p q
Proof
  simp[fn_succ_def] >> metis_tac[]
QED

Triviality jnz_label_successors:
  bb.bb_instructions <> [] /\ (LAST bb.bb_instructions).inst_opcode = JNZ /\
  (LAST bb.bb_instructions).inst_operands = [c; Label t; Label e] ==>
  MEM t (bb_succs bb) /\ MEM e (bb_succs bb)
Proof
  Cases_on `bb.bb_instructions` >>
  simp[bb_succs_def, get_successors_mem_label, is_terminator_def]
QED

Theorem djmp_sticky_protected_label:
  djmp_sticky local f P p ==> protected_scfg_label f P p
Proof
  rw[djmp_sticky_def] >> qexists `bb` >> simp[]
  >- metis_tac[] >>
  `d <> e` by
    (CCONTR_TAC >> fs[djmp_lists_def] >> gvs[]) >>
  disj2_tac >> disj2_tac >> disj2_tac >>
  qexists `d` >> simp[] >>
  drule_all jnz_label_successors >> metis_tac[fn_succ_lookup]
QED

Theorem scfg_bypass_protected_labels:
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  can_bypass_jump f a b /\ MEM a f.fn_blocks /\
  (!p. p IN P ==> protected_scfg_label f P p) ==>
  b.bb_label NOTIN P
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  `?i. b.bb_instructions = [i]` by
    (fs[can_bypass_jump_def] >> Cases_on `b.bb_instructions` >>
     gvs[] >> Cases_on `t` >> gvs[]) >>
  `?target. bb_succs b = [target]` by
    (fs[can_bypass_jump_def, num_succs_def] >> Cases_on `bb_succs b` >>
     gvs[] >> Cases_on `t` >> gvs[]) >>
  qpat_x_assum `!p. p IN P ==> _` (qspec_then `b.bb_label` mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  `bb = b` by metis_tac[optionTheory.SOME_11] >> gvs[]
  >- (`MEM t (bb_succs b) /\ MEM e (bb_succs b)` by
        (mp_tac (Q.INST [`bb` |-> `b`] jnz_label_successors) >> simp[]) >>
      gvs[reach_avoiding_def] >> metis_tac[RTC_REFL]) >>
  drule djmp_lists_successor >>
  disch_then (qx_choose_then `db` strip_assume_tac) >>
  `db = a` by metis_tac[can_bypass_jump_unique_pred] >>
  `?ent. lookup_block n f.fn_blocks = SOME ent /\ MEM b.bb_label (bb_succs ent)` by
    metis_tac[fn_succ_def] >>
  `ent = a` by metis_tac[can_bypass_jump_unique_pred, lookup_block_member_label] >>
  metis_tac[is_djmp_block_def, lookup_block_member_label]
QED

Triviality retained_block:
  wf_function f /\ MEM d (fn_labels f) ==>
  ?bb. lookup_block d f.fn_blocks = SOME bb /\ bb.bb_instructions <> []
Proof
  strip_tac >> fs[fn_labels_def, MEM_MAP] >>
  qexists `bb` >> conj_tac
  >- (irule venomExecProofsTheory.MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  metis_tac[wf_function_def, bb_well_formed_def]
QED

Triviality djmp_successors_listed:
  is_djmp_block f d bb /\ EVERY o2_label_positions_ok (fn_insts f) /\
  MEM l (bb_succs bb) ==> djmp_lists f d l
Proof
  rw[is_djmp_block_def] >>
  `MEM (LAST bb.bb_instructions) (fn_insts f)` by
    metis_tac[fn_insts_MEM, lookup_block_member_label, LAST_MEM] >>
  `o2_label_positions_ok (LAST bb.bb_instructions)` by fs[EVERY_MEM] >>
  qpat_x_assum `MEM l (bb_succs bb)` mp_tac >>
  PURE_REWRITE_TAC[bb_succs_def] >>
  Cases_on `bb.bb_instructions` >> gvs[] >>
  rename1 `bb.bb_instructions = first::rest` >>
  Cases_on `(LAST (first::rest)).inst_operands` >>
  gvs[djmp_lists_def, o2_label_positions_ok_def,
      get_successors_mem_label, is_terminator_def] >>
  metis_tac[stackPlanTypesTheory.is_label_operand_def]
QED

Triviality scfg_bypass_avoids_djmp:
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  can_bypass_jump f a b /\ EVERY o2_label_positions_ok (fn_insts f) /\
  (!d bb l. is_djmp_block f d bb /\ LENGTH (bb_succs bb) = 2 /\
             djmp_lists f d l ==> l IN P) /\
  (!p. p IN P ==> protected_scfg_label f P p) ==>
  b.bb_label NOTIN P /\ ~is_djmp_block f a.bb_label a
Proof
  strip_tac >>
  `b.bb_label NOTIN P` by
    (irule scfg_bypass_protected_labels >> qexistsl [`a`, `f`] >> simp[] >> metis_tac[lookup_block_member_label]) >>
  simp[] >> strip_tac >>
  `djmp_lists f a.bb_label b.bb_label` by
    (irule djmp_successors_listed >> fs[can_bypass_jump_def] >> metis_tac[]) >>
  `LENGTH (bb_succs a) = 2` by fs[can_bypass_jump_def, num_succs_def] >>
  metis_tac[]
QED

Triviality same_last_djmp:
  djmp_lists f d l /\ lookup_block d f.fn_blocks = SOME old /\
  lookup_block d' g.fn_blocks = SOME out /\ out.bb_instructions <> [] /\
  LAST out.bb_instructions = LAST old.bb_instructions ==>
  djmp_lists g d' l
Proof
  gvs[djmp_lists_def] >> metis_tac[optionTheory.SOME_11]
QED

Triviality same_last_succs:
  out.bb_instructions <> [] /\ old.bb_instructions <> [] /\
  LAST out.bb_instructions = LAST old.bb_instructions ==>
  bb_succs out = bb_succs old
Proof
  Cases_on `out.bb_instructions` >> Cases_on `old.bb_instructions` >>
  simp[bb_succs_def]
QED

Triviality merge_last_from_source:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\
  lookup_block p f.fn_blocks = SOME old /\ p <> a.bb_label ==>
  ?out. lookup_block (if p = b.bb_label then a.bb_label else p) g.fn_blocks = SOME out /\
    out.bb_instructions <> [] /\ LAST out.bb_instructions = LAST old.bb_instructions
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ MEM old f.fn_blocks` by
    metis_tac[lookup_block_member_label] >>
  `old.bb_instructions <> [] /\ is_terminator (LAST old.bb_instructions).inst_opcode` by
    metis_tac[wf_function_def, bb_well_formed_def] >>
  Cases_on `p = b.bb_label`
  >- (`old = b` by metis_tac[optionTheory.SOME_11] >>
      drule_all o2ScfgDjumpStickyFrameTheory.merge_lookup_combined >> strip_tac >>
      qexists `out` >> gvs[MAP_EQ_NIL, LAST_MAP, LAST_APPEND_NOT_NIL] >>
      metis_tac[is_terminator_not_phi]) >>
  drule_all o2ScfgDjumpAnchorsTheory.merge_lookup_unmerged >> strip_tac >>
  qexists `out` >> gvs[MAP_EQ_NIL, LAST_MAP] >> metis_tac[is_terminator_not_phi]
QED

Triviality bypass_last_unmodified:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  lookup_block p f.fn_blocks = SOME old /\ p <> a.bb_label /\ p <> b.bb_label ==>
  ?out. lookup_block p g.fn_blocks = SOME out /\
    out.bb_instructions <> [] /\ LAST out.bb_instructions = LAST old.bb_instructions
Proof
  strip_tac >>
  `wf_function g` by metis_tac[do_merge_jump_wf] >>
  `old.bb_instructions <> [] /\ is_terminator (LAST old.bb_instructions).inst_opcode` by
    metis_tac[wf_function_def, bb_well_formed_def, lookup_block_member_label] >>
  drule_all o2ScfgDjumpStickyFrameTheory.bypass_retained_lookup >> strip_tac >>
  drule_all o2ScfgDjumpAnchorsTheory.bypass_lookup_block_map >> strip_tac >>
  qexists `out` >> simp[MAP_EQ_NIL, LAST_MAP] >> metis_tac[is_terminator_not_phi]
QED

Triviality merge_djmp_not_removed:
  (!d bb. is_djmp_block f d bb ==> 2 <= LENGTH (bb_succs bb)) /\
  can_merge_blocks f a b /\ MEM a f.fn_blocks /\ djmp_lists f d p ==>
  p <> b.bb_label
Proof
  strip_tac >> strip_tac >>
  drule djmp_lists_successor >> strip_tac >>
  `bb = a` by metis_tac[can_merge_blocks_unique_pred] >>
  `2 <= LENGTH (bb_succs a)` by metis_tac[] >>
  gvs[can_merge_blocks_def]
QED

Triviality merge_djmp_forward:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\
  (!d bb. is_djmp_block f d bb ==> 2 <= LENGTH (bb_succs bb)) /\ djmp_lists f d l ==>
  djmp_lists g (if d = b.bb_label then a.bb_label else d) l
Proof
  strip_tac >>
  drule djmp_lists_successor >> disch_then (qx_choose_then `old` strip_assume_tac) >>
  `d <> a.bb_label` by
    (strip_tac >> `old = a` by fs[is_djmp_block_def] >>
     `2 <= LENGTH (bb_succs a)` by metis_tac[] >>
     gvs[can_merge_blocks_def]) >>
  fs[is_djmp_block_def] >>
  drule_all merge_last_from_source >> strip_tac >>
  irule same_last_djmp >> metis_tac[]
QED

Triviality bypass_djmp_forward:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\ ~is_djmp_block f a.bb_label a /\
  (!d bb. is_djmp_block f d bb ==> 2 <= LENGTH (bb_succs bb)) /\ djmp_lists f d l ==>
  djmp_lists g d l
Proof
  strip_tac >>
  drule djmp_lists_successor >> disch_then (qx_choose_then `old` strip_assume_tac) >>
  `d <> a.bb_label /\ d <> b.bb_label` by
    (conj_tac >> strip_tac
     >- (`old = a` by fs[is_djmp_block_def] >> metis_tac[]) >>
     `old = b` by metis_tac[is_djmp_block_def, optionTheory.SOME_11] >>
     `2 <= LENGTH (bb_succs b)` by metis_tac[] >>
     gvs[can_bypass_jump_def, num_succs_def]) >>
  fs[is_djmp_block_def] >>
  drule_all bypass_last_unmodified >> strip_tac >>
  irule same_last_djmp >> metis_tac[]
QED

Triviality merge_djmp_backward:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\ is_djmp_block g d out ==>
  ?d' old. is_djmp_block f d' old /\
    LAST out.bb_instructions = LAST old.bb_instructions /\ bb_succs out = bb_succs old
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `wf_function g` by metis_tac[chain_merge_wf] >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  `MEM d (fn_labels g)` by
    (`MEM out g.fn_blocks /\ d = out.bb_label` by
       metis_tac[is_djmp_block_def, lookup_block_member_label] >>
     pure_rewrite_tac[fn_labels_def, MEM_MAP] >> qexists `out` >> simp[]) >>
  `d <> b.bb_label /\ MEM d (fn_labels f)` by gvs[chain_merge_fn_labels, MEM_FILTER] >>
  Cases_on `d = a.bb_label`
  >- (`b.bb_label <> a.bb_label` by metis_tac[can_merge_blocks_distinct] >>
      mp_tac (Q.INST [`p` |-> `b.bb_label`, `old` |-> `b`] merge_last_from_source) >>
      asm_rewrite_tac[] >> strip_tac >> qexistsl [`b.bb_label`, `b`] >>
      gvs[is_djmp_block_def] >>
      metis_tac[optionTheory.SOME_11, same_last_succs, wf_function_def, bb_well_formed_def]) >>
  `?old. lookup_block d f.fn_blocks = SOME old /\ old.bb_instructions <> []` by
    metis_tac[retained_block] >>
  drule_all merge_last_from_source >> simp[] >> strip_tac >>
  qexistsl [`d`, `old`] >> gvs[is_djmp_block_def] >>
  metis_tac[optionTheory.SOME_11, same_last_succs]
QED

Triviality fn_succ_into_entry:
  first_block_no_preds f /\ fn_entry_label f = SOME n /\ fn_succ f p n ==> F
Proof
  strip_tac >> fs[fn_succ_def] >>
  Cases_on `f.fn_blocks` >> gvs[fn_entry_label_def, entry_block_def] >>
  metis_tac[incoming_not_entry, lookup_block_member_label, NOT_CONS_NIL, HD]
QED

Triviality merge_protected_entry_case:
  wf_function f /\ first_block_no_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\
  (!d bb. is_djmp_block f d bb ==> 2 <= LENGTH (bb_succs bb)) /\
  d <> n /\ d <> p /\ djmp_lists f d p /\ fn_entry_label f = SOME n /\
  fn_succ f n p /\ fn_succ f n d ==>
  p <> b.bb_label /\ djmp_lists g d p /\ fn_entry_label g = SOME n /\
  fn_succ g n p /\ fn_succ g n d
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `p <> b.bb_label` by metis_tac[merge_djmp_not_removed] >>
  `n <> p` by metis_tac[fn_succ_into_entry] >>
  `n <> b.bb_label` by
    (`fn_succ f a.bb_label b.bb_label` by fs[fn_succ_def, can_merge_blocks_def] >>
     metis_tac[fn_succ_into_entry]) >>
  `d <> b.bb_label` by
    (strip_tac >> `p <> n` by simp[] >> fs[fn_succ_def] >>
     `bb' = a` by metis_tac[can_merge_blocks_unique_pred, lookup_block_member_label] >>
     gvs[can_merge_blocks_def]) >>
  `djmp_lists g d p` by
    (drule_all merge_djmp_forward >> simp[]) >>
  `wf_function g /\ fn_entry_label g = SOME n` by metis_tac[chain_merge_wf, chain_merge_entry] >>
  `ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g)` by fs[wf_function_def] >>
  `!q. q <> b.bb_label /\ q <> n /\ fn_succ f n q ==> fn_succ g n q` by
    (rpt strip_tac >> `fn_cfg_edge f n q` by metis_tac[fn_cfg_edge_iff_fn_succ] >>
     drule_all chain_merge_edge_simulation >> simp[] >>
     metis_tac[fn_cfg_edge_iff_fn_succ]) >>
  simp[]
QED

Theorem scfg_merge_protected_label:
  wf_function f /\ first_block_no_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\
  (!d bb. is_djmp_block f d bb ==> 2 <= LENGTH (bb_succs bb)) /\
  protected_scfg_label f P p ==>
  protected_scfg_label g (IMAGE (\x. if x = b.bb_label then a.bb_label else x) P)
    (if p = b.bb_label then a.bb_label else p)
Proof
  strip_tac
  >- (irule djmp_sticky_protected_label >>
      drule_all merge_sticky_s1 >> metis_tac[])
  >- (`t <> e` by
        (strip_tac >> gvs[reach_avoiding_def] >> metis_tac[RTC_REFL]) >>
      drule_all merge_jnz_stays_last >> strip_tac >>
      qexists `out` >> simp[] >> disj2_tac >> disj1_tac >>
      mp_tac scfg_merge_region_separation >> asm_rewrite_tac[])
  >- (drule_all merge_assert_in_front >> strip_tac >>
      qexists `out` >> simp[] >>
      `out.bb_instructions <> []` by (strip_tac >> gvs[]) >>
      metis_tac[]) >>
  drule_all merge_protected_entry_case >> strip_tac >>
  `wf_function g` by metis_tac[chain_merge_wf, lookup_block_member_label] >>
  `MEM p (fn_labels g)` by
    (`MEM p (fn_labels f)` by
       metis_tac[fn_labels_def, MEM_MAP, lookup_block_member_label] >>
     gvs[chain_merge_fn_labels, MEM_FILTER, wf_function_def]) >>
  drule_all retained_block >> strip_tac >>
  qpat_x_assum `g = _` SUBST_ALL_TAC >>
  qexists `bb'` >> fs[] >> metis_tac[]
QED

Triviality canon_jnz_djmp_opcode[simp]:
  ((canon_jnz_inst i).inst_opcode = DJMP) <=> i.inst_opcode = DJMP
Proof
  Cases_on `canon_jnz_inst i = i` >- simp[] >>
  drule canon_jnz_inst_changed >> strip_tac >> simp[]
QED

Triviality bypass_djmp_backward:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\ ~is_djmp_block f a.bb_label a /\
  is_djmp_block g d out ==>
  ?old. is_djmp_block f d old /\
    LAST out.bb_instructions = LAST old.bb_instructions /\ bb_succs out = bb_succs old
Proof
  strip_tac >>
  `MEM out g.fn_blocks /\ d = out.bb_label` by
    metis_tac[is_djmp_block_def, lookup_block_member_label] >>
  drule_all do_merge_jump_block_map >> strip_tac >>
  `lookup_block d f.fn_blocks = SOME bb` by
    (irule venomExecProofsTheory.MEM_lookup_block >> fs[wf_function_def, fn_labels_def] >>
     metis_tac[]) >>
  `bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode` by
    metis_tac[wf_function_def, bb_well_formed_def] >>
  qexists `bb` >>
  `(LAST bb.bb_instructions).inst_opcode = DJMP` by
    (fs[is_djmp_block_def, LAST_MAP] >>
     Cases_on `bb.bb_label = a.bb_label` >> Cases_on `target = a.bb_label` >>
     Cases_on `bb.bb_label = target` >>
     gvs[combinTheory.I_DEF, subst_label_inst_def, update_phi_bypass_opcode]) >>
  `d <> a.bb_label` by
    (strip_tac >> fs[is_djmp_block_def] >> metis_tac[optionTheory.SOME_11]) >>
  `d <> b.bb_label` by metis_tac[] >>
  drule_all bypass_last_unmodified >> strip_tac >>
  `out.bb_instructions <> [] /\ LAST out.bb_instructions = LAST bb.bb_instructions` by
    metis_tac[is_djmp_block_def, optionTheory.SOME_11] >>
  `bb_succs out = bb_succs bb` by metis_tac[same_last_succs] >>
  simp[is_djmp_block_def]
QED

Triviality bypass_protected_entry_case:
  wf_function f /\ first_block_no_preds f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\ ~is_djmp_block f a.bb_label a /\
  (!d bb. is_djmp_block f d bb ==> 2 <= LENGTH (bb_succs bb)) /\
  p <> b.bb_label /\ d <> n /\ d <> p /\ djmp_lists f d p /\
  fn_entry_label f = SOME n /\ fn_succ f n p /\ fn_succ f n d ==>
  djmp_lists g d p /\ fn_entry_label g = SOME n /\ fn_succ g n p /\ fn_succ g n d
Proof
  strip_tac >>
  `wf_function g /\ fn_entry_label g = SOME n` by metis_tac[do_merge_jump_wf, do_merge_jump_entry] >>
  `ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels g)` by fs[wf_function_def] >>
  `n <> b.bb_label` by
    (`fn_succ f a.bb_label b.bb_label` by fs[fn_succ_def, can_bypass_jump_def] >>
     metis_tac[fn_succ_into_entry]) >>
  `d <> b.bb_label` by
    (strip_tac >> drule djmp_lists_successor >>
     disch_then (qx_choose_then `old` strip_assume_tac) >>
     `old = b` by metis_tac[is_djmp_block_def, optionTheory.SOME_11] >>
     `2 <= LENGTH (bb_succs b)` by metis_tac[] >>
     gvs[can_bypass_jump_def, num_succs_def]) >>
  `?target. bb_succs b = [target]` by
    (fs[can_bypass_jump_def, num_succs_def] >> Cases_on `bb_succs b` >>
     gvs[] >> Cases_on `t` >> gvs[]) >>
  `scfg_jnz_condition_ok f` by simp[o2_label_positions_ok_jnz_condition_ok] >>
  `!q. q <> b.bb_label /\ fn_succ f n q ==> fn_succ g n q` by
    (rpt strip_tac >>
     `fn_cfg_edge f n q` by metis_tac[fn_cfg_edge_iff_fn_succ] >>
     `fn_cfg_edge g n q` by
       (irule (iffRL do_merge_jump_surviving_edge_jnz) >> metis_tac[]) >>
     metis_tac[fn_cfg_edge_iff_fn_succ]) >>
  simp[] >> metis_tac[bypass_djmp_forward]
QED

Theorem scfg_bypass_protected_label:
  wf_function f /\ first_block_no_preds f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\ ~is_djmp_block f a.bb_label a /\
  b.bb_label NOTIN P /\ p IN P /\
  (!d bb. is_djmp_block f d bb ==> 2 <= LENGTH (bb_succs bb)) /\
  protected_scfg_label f P p ==> protected_scfg_label g P p
Proof
  strip_tac
  >- (irule djmp_sticky_protected_label >>
      drule_all bypass_sticky_s1 >> metis_tac[])
  >- (`p <> b.bb_label` by metis_tac[] >>
      `MEM (LAST bb.bb_instructions) (fn_insts f)` by
        metis_tac[fn_insts_MEM, lookup_block_member_label, LAST_MEM] >>
      `o2_label_positions_ok (LAST bb.bb_instructions)` by fs[EVERY_MEM] >>
      drule_all bypass_sticky_jnz >>
      disch_then (qx_choose_then `out` (qx_choose_then `target` strip_assume_tac)) >>
      `(t = b.bb_label \/ e = b.bb_label) ==> p = a.bb_label` by
        (`MEM t (bb_succs bb) /\ MEM e (bb_succs bb)` by
           (mp_tac jnz_label_successors >> simp[]) >>
         `MEM bb f.fn_blocks /\ MEM a f.fn_blocks` by metis_tac[lookup_block_member_label] >>
         strip_tac >>
         `bb = a` by metis_tac[can_bypass_jump_unique_pred] >>
         metis_tac[lookup_block_member_label]) >>
      qexists `out` >> simp[] >> disj2_tac >> disj1_tac >>
      `(p = a.bb_label /\ t = b.bb_label) <=> t = b.bb_label` by metis_tac[] >>
      `(p = a.bb_label /\ e = b.bb_label) <=> e = b.bb_label` by metis_tac[] >>
      asm_rewrite_tac[] >>
      mp_tac scfg_bypass_region_transport >> asm_rewrite_tac[])
  >- (`p <> b.bb_label` by metis_tac[] >>
      drule_all bypass_assert_in_front >> strip_tac >>
      qexists `out` >> simp[] >>
      `out.bb_instructions <> []` by (strip_tac >> gvs[]) >>
      metis_tac[]) >>
  `p <> b.bb_label` by metis_tac[] >>
  drule_all bypass_protected_entry_case >> strip_tac >>
  `wf_function g` by metis_tac[do_merge_jump_wf] >>
  drule_all bypass_retained_lookup >> strip_tac >>
  `out.bb_instructions <> []` by
    metis_tac[wf_function_def, bb_well_formed_def, lookup_block_member_label] >>
  qexists `out` >> simp[] >> metis_tac[]
QED

Overload scfg_table_protection[local] = Term `\f.
  (!d bb. is_djmp_block f d bb ==> 2 <= LENGTH (bb_succs bb)) /\
  ?P. (!d bb l. is_djmp_block f d bb /\ LENGTH (bb_succs bb) = 2 /\
                djmp_lists f d l ==> l IN P) /\
      (!p. p IN P ==> protected_scfg_label f P p)`

Theorem scfg_djmp_inv_table_protection:
  scfg_djmp_inv local f ==> scfg_table_protection f
Proof
  rw[scfg_djmp_inv_def]
  >- (res_tac >> simp[]) >>
  qexists `P` >> simp[] >> rpt strip_tac
  >- metis_tac[] >>
  irule djmp_sticky_protected_label >> qexists `local` >> simp[]
QED

Triviality merge_table_protection:
  wf_function f /\ first_block_no_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\ scfg_table_protection f ==>
  scfg_table_protection g /\
  (!l. (?d. djmp_lists f d l) ==> ?d. djmp_lists g d l)
Proof
  strip_tac >>
  `MEM a f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `!d out. is_djmp_block g d out ==>
     ?d' old. is_djmp_block f d' old /\
       LAST out.bb_instructions = LAST old.bb_instructions /\ bb_succs out = bb_succs old` by
    (rpt strip_tac >> drule_all merge_djmp_backward >> simp[]) >>
  rpt conj_tac
  >- metis_tac[]
  >- (qexists `IMAGE (\p. if p = b.bb_label then a.bb_label else p) P` >>
      conj_tac
      >- (rpt strip_tac >>
          qpat_x_assum `!d out. is_djmp_block g d out ==> _` drule >>
          disch_then (qx_choose_then `d'` (qx_choose_then `old` strip_assume_tac)) >>
          `djmp_lists f d' l` by metis_tac[same_last_djmp, is_djmp_block_def] >>
          `l IN P /\ l <> b.bb_label` by metis_tac[merge_djmp_not_removed] >>
          simp[IN_IMAGE] >> qexists `l` >> simp[]) >>
      gen_tac >> disch_then (strip_assume_tac o REWRITE_RULE [IN_IMAGE]) >>
      rename1 `q IN P` >>
      qpat_x_assum `!p. p IN P ==> _`
        (qspec_then `q` (fn th => ASSUME_TAC (MP th (ASSUME ``q IN (P:string -> bool)``)))) >>
      qpat_x_assum `p = _` SUBST_ALL_TAC >>
      mp_tac (Q.INST [`p` |-> `q`] scfg_merge_protected_label) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[NoAsms]) >>
  rpt strip_tac >> drule_all merge_djmp_forward >> metis_tac[]
QED

Triviality bypass_table_protection:
  wf_function f /\ first_block_no_preds f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\ scfg_table_protection f ==>
  scfg_table_protection g /\
  (!l. (?d. djmp_lists f d l) ==> ?d. djmp_lists g d l)
Proof
  strip_tac >>
  `b.bb_label NOTIN P /\ ~is_djmp_block f a.bb_label a` by
    (mp_tac scfg_bypass_avoids_djmp >> asm_rewrite_tac[]) >>
  `!d out. is_djmp_block g d out ==>
     ?old. is_djmp_block f d old /\
       LAST out.bb_instructions = LAST old.bb_instructions /\ bb_succs out = bb_succs old` by
    (rpt strip_tac >> drule_all bypass_djmp_backward >> simp[]) >>
  rpt conj_tac
  >- metis_tac[]
  >- (qexists `P` >> conj_tac
      >- (rpt strip_tac >>
          qpat_x_assum `!d out. is_djmp_block g d out ==> _` drule >>
          disch_then (qx_choose_then `old` strip_assume_tac) >>
          `djmp_lists f d l` by metis_tac[same_last_djmp, is_djmp_block_def] >>
          metis_tac[]) >>
      rpt strip_tac >>
      qpat_x_assum `!q. q IN P ==> _`
        (qspec_then `p` (fn th => ASSUME_TAC (MP th (ASSUME ``p IN (P:string -> bool)``)))) >>
      mp_tac scfg_bypass_protected_label >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[NoAsms]) >>
  rpt strip_tac >> drule_all bypass_djmp_forward >> metis_tac[]
QED

Overload scfg_table_carry[local] = Term `\l f.
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ all_reachable f /\
  fn_phi_labels_preds f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  scfg_table_protection f /\ (?d. djmp_lists f d l)`

Theorem scfg_collapse_dfs_table_carry:
  scfg_table_carry l f ==> scfg_table_carry l (FST (collapse_dfs f lm vis lbl))
Proof
  mp_tac (BETA_RULE (Q.INST [`Q` |-> `scfg_table_carry l`]
    collapse_dfs_preserves_predicate)) >>
  impl_tac
  >- (conj_tac
      >- (rpt gen_tac >> strip_tac >>
          `MEM a f.fn_blocks` by metis_tac[lookup_block_member_label] >>
          `scfg_jnz_condition_ok f` by simp[o2_label_positions_ok_jnz_condition_ok] >>
          `scfg_table_protection g /\ (?d. djmp_lists g d l)` by
            (mp_tac bypass_table_protection >> asm_rewrite_tac[] >>
             impl_tac >- (qexists `P` >> asm_rewrite_tac[]) >>
             disch_then (fn th => conj_tac >- ACCEPT_TAC (CONJUNCT1 th) >>
               match_mp_tac (Q.SPEC `l` (CONJUNCT2 th))) >>
             qexists `d` >> simp[]) >>
          simp[] >> rpt conj_tac
          >- metis_tac[do_merge_jump_wf]
          >- metis_tac[simplifyCfgWfssaTheory.do_merge_jump_fn_inst_wf]
          >- metis_tac[do_merge_jump_first_block_no_preds]
          >- metis_tac[do_merge_jump_all_reachable_jnz]
          >- metis_tac[o2ScfgDjumpRoundPhiTheory.do_merge_jump_phi_labels_preds_o2]
          >- metis_tac[do_merge_jump_o2_label_positions_ok]
          >- first_assum ACCEPT_TAC
          >- (qexists `P'` >> asm_rewrite_tac[]) >>
          qexists `d'` >> simp[]) >>
      rpt gen_tac >> strip_tac >>
      `MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ a.bb_label = lbl /\ b.bb_label = next` by
        metis_tac[lookup_block_member_label] >>
      qpat_x_assum `a.bb_label = lbl` (SUBST_ALL_TAC o SYM) >>
      qpat_x_assum `b.bb_label = next` (SUBST_ALL_TAC o SYM) >>
      qmatch_goalsub_abbrev_tac `wf_function g` >>
      `scfg_table_protection g /\ (?d. djmp_lists g d l)` by
        (qunabbrev_tac `g` >>
         mp_tac (Q.INST [`g` |-> `f with fn_blocks :=
           update_succ_phi_labels b.bb_label a.bb_label
             (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
             (bb_succs (merge_blocks a b))`] merge_table_protection) >> asm_rewrite_tac[] >>
         impl_tac >- (qexists `P` >> asm_rewrite_tac[]) >>
             disch_then (fn th => conj_tac >- ACCEPT_TAC (CONJUNCT1 th) >>
               match_mp_tac (Q.SPEC `l` (CONJUNCT2 th))) >>
             qexists `d` >> simp[]) >>
      simp[] >> rpt conj_tac
      >- (qunabbrev_tac `g` >> metis_tac[chain_merge_wf])
      >- (qunabbrev_tac `g` >> metis_tac[chain_merge_fn_inst_wf])
      >- (qunabbrev_tac `g` >> metis_tac[chain_merge_first_block_no_preds])
      >- (qunabbrev_tac `g` >> metis_tac[chain_merge_all_reachable])
      >- (qunabbrev_tac `g` >> metis_tac[o2ScfgDjumpRoundPhiTheory.chain_merge_phi_labels_preds])
      >- (qunabbrev_tac `g` >> metis_tac[chain_merge_o2_label_positions_ok])
      >- first_assum ACCEPT_TAC
      >- (qexists `P'` >> asm_rewrite_tac[]) >>
      qexists `d'` >> simp[]) >>
  disch_then (qspecl_then [`f`, `lm`, `vis`, `lbl`] ACCEPT_TAC)
QED

Triviality prune_lookup:
  wf_function f ==>
  (lookup_block p (remove_unreachable_blocks f).fn_blocks = SOME bb <=>
    lookup_block p f.fn_blocks = SOME bb /\ fn_reachable f p)
Proof
  strip_tac >>
  `wf_function (remove_unreachable_blocks f)` by simp[remove_unreachable_blocks_wf] >>
  `ALL_DISTINCT (fn_labels f) /\ ALL_DISTINCT (fn_labels (remove_unreachable_blocks f))` by
    fs[wf_function_def] >>
  eq_tac >> strip_tac
  >- (`MEM bb (remove_unreachable_blocks f).fn_blocks /\ p = bb.bb_label` by
        metis_tac[lookup_block_member_label] >>
      `MEM bb f.fn_blocks /\ fn_reachable f p` by metis_tac[remove_unreachable_blocks_member] >>
      simp[] >> irule venomExecProofsTheory.MEM_lookup_block >> fs[fn_labels_def]) >>
  `MEM bb f.fn_blocks /\ p = bb.bb_label` by metis_tac[lookup_block_member_label] >>
  `MEM bb (remove_unreachable_blocks f).fn_blocks` by
    metis_tac[remove_unreachable_blocks_member] >>
  irule venomExecProofsTheory.MEM_lookup_block >> fs[fn_labels_def]
QED

Overload scfg_fixup[local] = Term `\f. fix_all_phis (remove_unreachable_blocks f)`

Triviality scfg_fixup_lookup:
  wf_function f ==>
  (lookup_block p (scfg_fixup f).fn_blocks = SOME out <=>
   ?old. lookup_block p f.fn_blocks = SOME old /\ fn_reachable f p /\
         out = fix_phis_in_block (pred_labels (remove_unreachable_blocks f) old.bb_label) old)
Proof
  simp[scfg_fix_all_phis_lookup, optionTheory.OPTION_MAP_EQ_SOME] >>
  metis_tac[prune_lookup]
QED

Triviality scfg_fixup_block_last:
  wf_function f /\ lookup_block p f.fn_blocks = SOME old /\ fn_reachable f p ==>
  ?out. lookup_block p (scfg_fixup f).fn_blocks = SOME out /\
    old.bb_instructions <> [] /\ out.bb_instructions <> [] /\
    LAST out.bb_instructions = LAST old.bb_instructions /\ bb_succs out = bb_succs old
Proof
  strip_tac >>
  `bb_well_formed old` by metis_tac[lookup_block_member_label, wf_function_def] >>
  `!preds. bb_well_formed (fix_phis_in_block preds old)` by simp[fix_phis_in_block_wf] >>
  qexists `fix_phis_in_block (pred_labels (remove_unreachable_blocks f) old.bb_label) old` >>
  simp[scfg_fixup_lookup, fix_phis_in_block_last, fix_phis_in_block_succs] >>
  metis_tac[bb_well_formed_def]
QED

Triviality scfg_fixup_successor:
  wf_function f ==>
  (fn_succ (scfg_fixup f) p q <=> fn_reachable f p /\ fn_succ f p q)
Proof
  strip_tac >> simp[fn_succ_def, scfg_fixup_lookup] >>
  eq_tac >> strip_tac
  >- (`bb_well_formed old` by metis_tac[lookup_block_member_label, wf_function_def] >>
      gvs[fix_phis_in_block_succs]) >>
  `bb_well_formed bb` by metis_tac[lookup_block_member_label, wf_function_def] >>
  metis_tac[fix_phis_in_block_succs]
QED

Triviality fix_phis_keeps_assert_in_front:
  bb_well_formed bb /\ i.inst_opcode = ASSERT /\ MEM i (FRONT bb.bb_instructions) ==>
  MEM i (FRONT (fix_phis_in_block ps bb).bb_instructions)
Proof
  strip_tac >>
  `bb.bb_instructions <> [] /\ (LAST bb.bb_instructions).inst_opcode <> PHI` by
    (fs[bb_well_formed_def] >> metis_tac[is_terminator_not_phi]) >>
  `bb.bb_instructions = FRONT bb.bb_instructions ++ [LAST bb.bb_instructions]` by
    simp[APPEND_FRONT_LAST] >>
  PURE_REWRITE_TAC[fix_phis_in_block_def] >>
  qpat_x_assum `bb.bb_instructions = _` (fn th => once_rewrite_tac [th]) >>
  simp[MAP_APPEND, FILTER_APPEND, fix_phi_inst_non_phi, FRONT_APPEND_NOT_NIL, MEM_FILTER, MEM_MAP] >>
  qexists `i` >> simp[fix_phi_inst_non_phi]
QED

Triviality scfg_fixup_djmp_forward:
  wf_function f /\ djmp_lists f d l /\ fn_reachable f d ==>
  djmp_lists (scfg_fixup f) d l
Proof
  strip_tac >>
  drule djmp_lists_successor >> strip_tac >>
  fs[is_djmp_block_def] >> drule_all scfg_fixup_block_last >> strip_tac >>
  metis_tac[same_last_djmp]
QED

Triviality scfg_fixup_djmp_backward:
  wf_function f /\ is_djmp_block (scfg_fixup f) d out ==>
  ?old. is_djmp_block f d old /\ fn_reachable f d /\
    LAST out.bb_instructions = LAST old.bb_instructions /\ bb_succs out = bb_succs old
Proof
  rw[is_djmp_block_def] >>
  mp_tac (Q.INST [`p` |-> `d`] scfg_fixup_lookup) >>
  asm_rewrite_tac[] >> strip_tac >>
  `bb_well_formed old` by metis_tac[lookup_block_member_label, wf_function_def] >>
  qexists `old` >> simp[fix_phis_in_block_succs, fix_phis_in_block_last] >>
  gvs[fix_phis_in_block_last] >> fs[bb_well_formed_def]
QED

Triviality scfg_fixup_regions:
  wf_function f /\ (!x. RTC (fn_succ f) t x ==> ~reach_avoiding f P e x) ==>
  !x. RTC (fn_succ (scfg_fixup f)) t x ==>
    ~reach_avoiding (scfg_fixup f) (P INTER {p | fn_reachable f p}) e x
Proof
  strip_tac >>
  `!u v. RTC (fn_succ (scfg_fixup f)) u v ==> RTC (fn_succ f) u v` by
    (match_mp_tac RTC_MONOTONE >> simp[scfg_fixup_successor]) >>
  `!u v. reach_avoiding (scfg_fixup f) (P INTER {p | fn_reachable f p}) u v ==>
          reach_avoiding f P u v` by
    (simp[reach_avoiding_def] >> match_mp_tac RTC_MONOTONE >> simp[scfg_fixup_successor] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality scfg_fixup_protected_label:
  wf_function f /\ fn_reachable f p /\ protected_scfg_label f P p ==>
  protected_scfg_label (scfg_fixup f) (P INTER {p | fn_reachable f p}) p
Proof
  strip_tac >>
  `bb_well_formed bb` by metis_tac[lookup_block_member_label, wf_function_def] >>
  qabbrev_tac `out = fix_phis_in_block (pred_labels (remove_unreachable_blocks f) bb.bb_label) bb` >>
  `lookup_block p (scfg_fixup f).fn_blocks = SOME out` by
    (simp[BETA_RULE scfg_fixup_lookup, Abbr `out`] >> metis_tac[]) >>
  `bb_well_formed out /\ bb_succs out = bb_succs bb /\
    LAST out.bb_instructions = LAST bb.bb_instructions` by
    simp[Abbr `out`, fix_phis_in_block_wf, fix_phis_in_block_last, fix_phis_in_block_succs] >>
  `out.bb_instructions <> []` by fs[bb_well_formed_def] >>
  qexists `out` >> asm_rewrite_tac[] >> simp[]
  >- metis_tac[scfg_fixup_regions]
  >- (disj2_tac >> disj2_tac >> disj1_tac >>
      qexists `i` >> simp[Abbr `out`, fix_phis_keeps_assert_in_front]) >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  `fn_reachable f n` by simp[fn_reachable_def] >>
  `fn_reachable f d` by metis_tac[fn_reachable_step, fn_cfg_edge_iff_fn_succ] >>
  `djmp_lists (scfg_fixup f) d p` by metis_tac[scfg_fixup_djmp_forward] >>
  `fn_entry_label (scfg_fixup f) = SOME n` by simp[fix_all_phis_entry, remove_unreachable_blocks_entry] >>
  `fn_succ (scfg_fixup f) n p /\ fn_succ (scfg_fixup f) n d` by
    simp[BETA_RULE scfg_fixup_successor] >>
  disj2_tac >> disj2_tac >> disj2_tac >> metis_tac[]
QED

Triviality scfg_fixup_table_protection:
  wf_function f /\ scfg_table_protection f ==>
  scfg_table_protection (scfg_fixup f)
Proof
  strip_tac >>
  `!d out. is_djmp_block (scfg_fixup f) d out ==>
     ?old. is_djmp_block f d old /\ fn_reachable f d /\
       LAST out.bb_instructions = LAST old.bb_instructions /\ bb_succs out = bb_succs old` by
    (rpt strip_tac >> drule_all scfg_fixup_djmp_backward >> simp[]) >>
  conj_tac >- metis_tac[] >>
  qexists `P INTER {p | fn_reachable f p}` >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!d out. is_djmp_block (scfg_fixup f) d out ==> _` drule >>
      disch_then (qx_choose_then `old` strip_assume_tac) >>
      `djmp_lists f d l` by metis_tac[same_last_djmp, is_djmp_block_def] >>
      `l IN P` by metis_tac[] >>
      drule djmp_lists_successor >> disch_then (qx_choose_then `bb'` strip_assume_tac) >>
      `fn_cfg_edge f d l` by
        (simp[fn_cfg_edge_def] >> metis_tac[is_djmp_block_def, lookup_block_member_label]) >>
      simp[] >> metis_tac[fn_reachable_step]) >>
  gen_tac >> strip_tac >> fs[] >>
  qpat_x_assum `!q. q IN P ==> _`
    (qspec_then `p` (fn th => ASSUME_TAC (MP th (ASSUME ``p IN (P:string -> bool)``)))) >>
  mp_tac scfg_fixup_protected_label >> asm_rewrite_tac[]
QED

Triviality scfg_fixup_carry:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  EVERY o2_label_positions_ok (fn_insts f) /\ scfg_table_protection f /\
  (?d. fn_reachable f d /\ djmp_lists f d l) ==>
  scfg_table_carry l (scfg_fixup f)
Proof
  strip_tac >>
  `wf_function (remove_unreachable_blocks f) /\ fn_inst_wf (remove_unreachable_blocks f) /\
    first_block_no_preds (remove_unreachable_blocks f) /\
    all_reachable (remove_unreachable_blocks f) /\
    EVERY o2_label_positions_ok (fn_insts (remove_unreachable_blocks f))` by
    simp[remove_unreachable_blocks_wf, remove_unreachable_blocks_fn_inst_wf,
      remove_unreachable_blocks_first_block_no_preds, remove_unreachable_blocks_reachable,
      remove_unreachable_blocks_o2_label_positions_ok] >>
  mp_tac scfg_fixup_table_protection >>
  impl_tac >- (asm_rewrite_tac[] >> qexists `P` >> asm_rewrite_tac[]) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  simp[fix_all_phis_wf, fix_all_phis_fn_inst_wf, fix_all_phis_all_reachable,
    fix_all_phis_first_block_no_preds, fix_all_phis_phi_labels_preds,
    fix_all_phis_o2_label_positions_ok] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists `d` >> metis_tac[scfg_fixup_djmp_forward]
QED

Triviality well_formed_entry_label:
  wf_function f ==> ?e. fn_entry_label f = SOME e
Proof
  Cases_on `f.fn_blocks` >> simp[wf_function_def, fn_has_entry_def, fn_entry_label_def, entry_block_def]
QED

Triviality all_reachable_djmp:
  all_reachable f /\ djmp_lists f d l ==> fn_reachable f d
Proof
  rw[all_reachable_def, djmp_lists_def] >> metis_tac[lookup_block_member_label]
QED

Theorem scfg_round_table_carry:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  EVERY o2_label_positions_ok (fn_insts f) /\ scfg_table_protection f /\
  (?d. fn_reachable f d /\ djmp_lists f d l) ==>
  scfg_table_carry l (FST (simplify_cfg_round_with_labels f))
Proof
  strip_tac >>
  `?entry. fn_entry_label f = SOME entry` by metis_tac[well_formed_entry_label] >>
  `scfg_table_carry l (scfg_fixup f)` by
    (mp_tac scfg_fixup_carry >> asm_rewrite_tac[] >> impl_tac
     >- (conj_tac >- (qexists `P` >> fs[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
         qexists `d` >> asm_rewrite_tac[]) >>
     simp[NoAsms]) >>
  qabbrev_tac `pre = scfg_fixup f` >>
  Cases_on `collapse_dfs pre [] [] entry` >> PairCases_on `r` >>
  rename1 `collapse_dfs pre [] [] entry = (post,lm,vis)` >>
  `scfg_table_carry l post` by
    (mp_tac (Q.INST [`f` |-> `pre`, `lm` |-> `[]`, `vis` |-> `[]`, `lbl` |-> `entry`]
       scfg_collapse_dfs_table_carry) >> asm_rewrite_tac[] >> impl_tac
     >- (conj_tac >- (qexists `P'` >> asm_rewrite_tac[]) >> qexists `d'` >> simp[]) >>
     simp[NoAsms]) >>
  `EVERY (\p. ~MEM (FST p) (fn_labels post)) lm` by
    (irule simplifyCfgWfssaTheory.collapse_dfs_sources_absent >>
     metis_tac[wf_function_def]) >>
  `subst_block_labels_fn lm post = post` by
    (irule simplifyCfgReferencesTheory.phi_preds_subst_block_labels_identity >>
     fs[wf_function_def, EVERY_MEM, fn_phi_labels_preds_def,
         pred_labels_mem, fn_cfg_edge_def, pairTheory.FORALL_PROD] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC[simplify_cfg_round_with_labels_def] >>
  qpat_x_assum `Abbrev (pre = _)`
    (fn th => simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  `(?d. fn_reachable post d /\ djmp_lists post d l)` by metis_tac[all_reachable_djmp] >>
  mp_tac (Q.INST [`f` |-> `post`] scfg_fixup_carry) >>
  asm_rewrite_tac[] >> impl_tac
  >- (conj_tac >- (qexists `P''` >> asm_rewrite_tac[]) >> metis_tac[all_reachable_djmp]) >>
  simp[NoAsms]
QED

Theorem scfg_iteration_keeps_djmp_target:
  !n f.
    wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
    EVERY o2_label_positions_ok (fn_insts f) /\ scfg_table_protection f /\
    (?d. fn_reachable f d /\ djmp_lists f d l) ==>
    ?d. djmp_lists (FST (simplify_cfg_iter_with_labels n f)) d l
Proof
  Induct >- (simp[simplify_cfg_iter_with_labels_def] >> metis_tac[]) >>
  gen_tac >> strip_tac >>
  simp[Once simplify_cfg_iter_with_labels_def] >>
  Cases_on `simplify_cfg_round_with_labels f` >>
  rename1 `simplify_cfg_round_with_labels f = (post,lm)` >> simp[] >>
  IF_CASES_TAC >- (qexists `d` >> simp[]) >>
  Cases_on `simplify_cfg_iter_with_labels n post` >> simp[] >>
  `scfg_table_carry l post` by
    (mp_tac scfg_round_table_carry >> asm_rewrite_tac[] >> impl_tac
     >- (conj_tac >- (qexists `P` >> asm_rewrite_tac[]) >>
         qexists `d` >> asm_rewrite_tac[]) >>
     simp[NoAsms]) >>
  qpat_x_assum `!f. _ ==> ?d. djmp_lists (FST (simplify_cfg_iter_with_labels n f)) d l`
    (qspec_then `post` mp_tac) >>
  asm_rewrite_tac[] >> impl_tac
  >- (conj_tac >- (qexists `P'` >> asm_rewrite_tac[]) >>
      qexists `d'` >> metis_tac[all_reachable_djmp]) >>
  simp[NoAsms]
QED

Triviality anchored_djmp_reachable:
  djmp_anchored local f d ==> fn_reachable f d
Proof
  rw[djmp_anchored_def] >> simp[fn_reachable_def] >>
  irule RTC_SINGLE >> simp[fn_cfg_edge_def] >>
  qexists `ebb` >>
  `MEM ebb f.fn_blocks /\ e = ebb.bb_label` by metis_tac[lookup_block_member_label] >>
  simp[] >> Cases_on `ebb.bb_instructions` >>
  gvs[bb_succs_def, get_successors_mem_label, is_terminator_def]
QED

Theorem simplify_cfg_keeps_listed_djmp_target:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  scfg_djmp_inv local f /\ djmp_lists f d l ==>
  ?d'. djmp_lists (FST (simplify_cfg_fn_with_labels f)) d' l
Proof
  strip_tac >>
  `fn_reachable f d` by
    (drule djmp_lists_successor >> strip_tac >>
     fs[scfg_djmp_inv_def] >> metis_tac[anchored_djmp_reachable]) >>
  simp[simplify_cfg_fn_with_labels_def] >>
  irule scfg_iteration_keeps_djmp_target >>
  mp_tac scfg_djmp_inv_table_protection >> asm_rewrite_tac[] >> strip_tac >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (qexists `P` >> asm_rewrite_tac[]) >>
  qexists `d` >> simp[]
QED

Overload scfg_o2_static[local] = Term `\f.
  scfg_reachuses_inv f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  scfg_table_protection f`

Overload scfg_o2_normal[local] = Term `\f.
  scfg_o2_static f /\ scfg_phi_preds f /\ fn_phi_labels_preds f`

Overload scfg_o2_bisim[local] = Term `\f g. fn_bisim_fuel I f g /\ fn_bisim f g`

Triviality scfg_o2_bisim_trans:
  scfg_o2_bisim f g /\ scfg_o2_bisim g h ==> scfg_o2_bisim f h
Proof
  metis_tac[fn_bisim_fuel_I_trans, fn_bisim_trans]
QED

Triviality scfg_o2_bisim_refl:
  scfg_o2_bisim f f
Proof
  simp[fn_bisim_fuel_I_refl, fn_bisim_refl]
QED

Triviality scfg_o2_bisim_cleanup:
  scfg_o2_static f ==> scfg_o2_normal (scfg_fixup f) /\ scfg_o2_bisim f (scfg_fixup f)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `wf_function f /\ fn_inst_wf f /\ simplify_cfg_fn_ok f` by
    fs[scfg_reachuses_inv_def, simplify_cfg_fn_ok_phi_safe] >>
  `scfg_collapse_inv (scfg_fixup f)` by metis_tac[repair_reachable_collapse_inv] >>
  `wf_function (remove_unreachable_blocks f) /\ fn_inst_wf (remove_unreachable_blocks f)` by
    simp[remove_unreachable_blocks_wf, remove_unreachable_blocks_fn_inst_wf] >>
  SUBGOAL_THEN (Term `scfg_table_protection (scfg_fixup f)`) assume_tac
  >- (irule scfg_fixup_table_protection >> simp[] >> first_assum ACCEPT_TAC) >>
  simp[GSYM CONJ_ASSOC, scfg_cleanup_fn_bisim_fuel, scfg_cleanup_bisim,
       fix_all_phis_phi_labels_preds, fix_all_phis_o2_label_positions_ok,
       remove_unreachable_blocks_o2_label_positions_ok] >>
  fs[scfg_collapse_inv_def] >> first_assum ACCEPT_TAC
QED

Triviality try_bypass_phi_choice:
  !succs f lm a g lm'.
    try_bypass f lm a succs = (g,lm',T) ==>
    ?b dest. lookup_block b.bb_label f.fn_blocks = SOME b /\
      can_bypass_jump f a b /\ do_merge_jump f a b lm = SOME (g,lm') /\
      lookup_block (HD (bb_succs b)) f.fn_blocks = SOME dest /\
      phi_values_agree a.bb_label b.bb_label dest.bb_instructions
Proof
  Induct >> simp[try_bypass_def] >> rpt gen_tac >>
  Cases_on `lookup_block h f.fn_blocks` >> simp[] >>
  rename1 `lookup_block h f.fn_blocks = SOME b` >>
  `b.bb_label = h` by metis_tac[lookup_block_member_label] >>
  qpat_x_assum `b.bb_label = h` (SUBST_ALL_TAC o SYM) >>
  Cases_on `can_bypass_jump f a b` >> simp[] >>
  Cases_on `lookup_block (HD (bb_succs b)) f.fn_blocks` >> simp[] >>
  rename1 `lookup_block (HD (bb_succs b)) f.fn_blocks = SOME dest` >>
  Cases_on `phi_values_agree a.bb_label b.bb_label dest.bb_instructions` >> simp[] >>
  Cases_on `do_merge_jump f a b lm` >> simp[] >>
  rename1 `do_merge_jump f a b lm = SOME out` >> PairCases_on `out` >>
  simp[] >> metis_tac[]
QED

Triviality scfg_o2_normal_merge:
  scfg_o2_normal f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b ==>
  scfg_o2_normal (scfg_chain f a b) /\ scfg_o2_bisim f (scfg_chain f a b)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ simplify_cfg_fn_ok f` by
    fs[scfg_reachuses_inv_def, simplify_cfg_fn_ok_phi_safe] >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `b.bb_label <> a.bb_label /\ bb_succs a = [b.bb_label]` by fs[can_merge_blocks_def] >>
  `(LAST a.bb_instructions).inst_opcode <> DJMP` by
    (strip_tac >>
     `a.bb_instructions <> []` by (strip_tac >> fs[bb_succs_def]) >>
     `is_djmp_block f a.bb_label a` by simp[is_djmp_block_def] >>
     `2 <= LENGTH (bb_succs a)` by metis_tac[] >>
     pop_assum mp_tac >> simp[]) >>
  `scfg_collapse_inv (scfg_chain f a b)` by
    (simp[scfg_chain_def] >> irule chain_merge_collapse_inv >>
     simp[scfg_collapse_inv_def] >> metis_tac[]) >>
  `scfg_o2_bisim f (scfg_chain f a b)` by metis_tac[scfg_chain_bisim_o2] >>
  `fn_phi_labels_preds (scfg_chain f a b)` by
    (simp[scfg_chain_def] >> metis_tac[o2ScfgDjumpRoundPhiTheory.chain_merge_phi_labels_preds]) >>
  `EVERY o2_label_positions_ok (fn_insts (scfg_chain f a b))` by
    (simp[scfg_chain_def] >> metis_tac[chain_merge_o2_label_positions_ok]) >>
  SUBGOAL_THEN (Term `scfg_table_protection (scfg_chain f a b)`) assume_tac
  >- (mp_tac (Q.INST [`g` |-> `scfg_chain f a b`] merge_table_protection) >>
      impl_tac >- (simp[scfg_chain_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  fs[scfg_collapse_inv_def] >> conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `P'` >> asm_rewrite_tac[]
QED

Triviality scfg_o2_normal_bypass:
  scfg_o2_normal f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  try_bypass f lm a succs = (g,lm',T) ==>
  scfg_o2_normal g /\ scfg_o2_bisim f g
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule try_bypass_phi_choice >> strip_tac >>
  `wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ simplify_cfg_fn_ok f` by
    fs[scfg_reachuses_inv_def, simplify_cfg_fn_ok_phi_safe] >>
  `(LAST a.bb_instructions).inst_opcode <> DJMP` by
    (strip_tac >>
     `a.bb_instructions <> []` by
       (strip_tac >> fs[can_bypass_jump_def, num_succs_def, bb_succs_def]) >>
     `is_djmp_block f a.bb_label a` by simp[is_djmp_block_def] >>
     qpat_x_assum `?P. _` strip_assume_tac >>
     mp_tac scfg_bypass_avoids_djmp >> asm_rewrite_tac[] >> simp[]) >>
  `(LAST b.bb_instructions).inst_opcode <> DJMP` by
    (strip_tac >>
     `LENGTH (bb_succs b) = 1` by fs[can_bypass_jump_def, num_succs_def] >>
     `b.bb_instructions <> []` by (strip_tac >> fs[bb_succs_def]) >>
     `is_djmp_block f b.bb_label b` by simp[is_djmp_block_def] >>
     `2 <= LENGTH (bb_succs b)` by metis_tac[] >>
     decide_tac) >>
  `scfg_o2_bisim f g` by metis_tac[scfg_bypass_bisim_o2] >>
  `scfg_collapse_inv g` by metis_tac[do_merge_jump_collapse_inv, scfg_collapse_inv_def] >>
  `fn_phi_labels_preds g` by metis_tac[do_merge_jump_phi_labels_preds_o2] >>
  `EVERY o2_label_positions_ok (fn_insts g)` by metis_tac[do_merge_jump_o2_label_positions_ok, lookup_block_member_label] >>
  SUBGOAL_THEN (Term `scfg_table_protection g`) assume_tac
  >- (mp_tac bypass_table_protection >>
      impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  fs[scfg_collapse_inv_def] >> conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `P'` >> asm_rewrite_tac[]
QED

Triviality scfg_o2_collapse:
  scfg_o2_normal f ==>
  scfg_o2_normal (FST (collapse_dfs f lm vis lbl)) /\
  scfg_o2_bisim f (FST (collapse_dfs f lm vis lbl))
Proof
  mp_tac (BETA_RULE (Q.SPEC `\g. scfg_o2_normal g /\ scfg_o2_bisim f g`
    collapse_property_joint)) >>
  impl_tac
  >- (conj_tac
      >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
          pure_rewrite_tac[GSYM scfg_chain_def] >>
          drule_all scfg_o2_normal_merge >>
          disch_then (fn th => conj_tac >- ACCEPT_TAC (CONJUNCT1 th) >>
            assume_tac (CONJUNCT2 th)) >>
          metis_tac[scfg_o2_bisim_trans]) >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      drule_all scfg_o2_normal_bypass >>
      disch_then (fn th => conj_tac >- ACCEPT_TAC (CONJUNCT1 th) >>
        assume_tac (CONJUNCT2 th)) >>
      metis_tac[scfg_o2_bisim_trans]) >>
  disch_then (qspecl_then [`f`, `lm`, `vis`, `lbl`] mp_tac o CONJUNCT1) >>
  simp[scfg_o2_bisim_refl]
QED

Triviality scfg_o2_round:
  scfg_o2_static f ==> scfg_o2_static (FST (simplify_cfg_round_with_labels f)) /\
                      scfg_o2_bisim f (FST (simplify_cfg_round_with_labels f))
Proof
  disch_then assume_tac >>
  `wf_function f` by fs[scfg_reachuses_inv_def] >>
  qabbrev_tac `pre = scfg_fixup f` >>
  SUBGOAL_THEN (Term `scfg_o2_normal pre /\ scfg_o2_bisim f pre`)
    (CONJUNCTS_THEN2 assume_tac assume_tac)
  >- (qunabbrev_tac `pre` >> match_mp_tac scfg_o2_bisim_cleanup >> first_assum ACCEPT_TAC) >>
  Cases_on `fn_entry_label f`
  >- metis_tac[well_formed_entry_label, optionTheory.NOT_SOME_NONE] >>
  rename1 `fn_entry_label f = SOME entry` >>
  Cases_on `collapse_dfs pre [] [] entry` >> PairCases_on `r` >>
  rename1 `collapse_dfs pre [] [] entry = (post,lm,vis)` >>
  SUBGOAL_THEN (Term `scfg_o2_normal post /\ scfg_o2_bisim pre post`)
    (CONJUNCTS_THEN2 assume_tac assume_tac)
  >- (mp_tac (Q.INST [`f` |-> `pre`, `lm` |-> `[]`, `vis` |-> `[]`, `lbl` |-> `entry`]
       scfg_o2_collapse) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `collapse_dfs pre [] [] entry = _`
        (fn th => pure_rewrite_tac[th, pairTheory.FST]) >>
      disch_then ACCEPT_TAC) >>
  `ALL_DISTINCT (fn_labels pre)` by fs[scfg_reachuses_inv_def, wf_function_def] >>
  `EVERY (\p. ~MEM (FST p) (fn_labels post)) lm` by
    metis_tac[simplifyCfgWfssaTheory.collapse_dfs_sources_absent] >>
  `!l. MEM l (fn_labels post) ==> ~MEM l (MAP FST lm)` by
    (fs[EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `subst_block_labels_fn lm post = post` by
    (irule subst_block_labels_fn_inactive >> fs[scfg_reachuses_inv_def]) >>
  `FST (simplify_cfg_round_with_labels f) = scfg_fixup post` by
    (pure_rewrite_tac[simplify_cfg_round_with_labels_def] >>
     qpat_assum `Abbrev (pre = _)`
       (fn th => simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])) >>
  simp[] >>
  mp_tac (Q.INST [`f` |-> `post`] scfg_o2_bisim_cleanup) >>
  impl_tac >- qpat_assum `scfg_o2_normal post` (ACCEPT_TAC o CONJUNCT1) >>
  disch_then (fn th => conj_tac >- ACCEPT_TAC (CONJUNCT1 (CONJUNCT1 th)) >>
    assume_tac (CONJUNCT2 th)) >>
  metis_tac[scfg_o2_bisim_trans]
QED

Triviality scfg_o2_iter:
  !n f. scfg_o2_static f ==> scfg_o2_bisim f (FST (simplify_cfg_iter_with_labels n f))
Proof
  Induct >- simp[simplify_cfg_iter_with_labels_def, scfg_o2_bisim_refl] >>
  gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `simplify_cfg_round_with_labels f` >>
  rename1 `simplify_cfg_round_with_labels f = (mid,lm)` >>
  Cases_on `mid.fn_blocks = f.fn_blocks`
  >- simp[simplify_cfg_iter_with_labels_def, scfg_o2_bisim_refl] >>
  SUBGOAL_THEN (Term `scfg_o2_static mid /\ scfg_o2_bisim f mid`)
    (CONJUNCTS_THEN2 assume_tac assume_tac)
  >- (mp_tac scfg_o2_round >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      qpat_assum `simplify_cfg_round_with_labels f = _`
        (fn th => pure_rewrite_tac[th, pairTheory.FST]) >>
      disch_then ACCEPT_TAC) >>
  `scfg_o2_bisim mid (FST (simplify_cfg_iter_with_labels n mid))` by
    (first_x_assum (qspec_then `mid` match_mp_tac) >> first_assum ACCEPT_TAC) >>
  Cases_on `simplify_cfg_iter_with_labels n mid` >>
  simp[simplify_cfg_iter_with_labels_def] >>
  metis_tac[scfg_o2_bisim_trans, pairTheory.FST]
QED

Theorem simplify_cfg_djmp_bisim_o2:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ simplify_cfg_fn_ok f /\
  EVERY o2_label_positions_ok (fn_insts f) /\ scfg_djmp_inv local f ==>
  fn_bisim_fuel I f (simplify_cfg_fn f) /\ fn_bisim f (simplify_cfg_fn f)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `scfg_reachuses_inv f` by
    simp[scfg_reachuses_inv_def, GSYM simplify_cfg_fn_ok_phi_safe,
         o2_label_positions_ok_jnz_condition_ok] >>
  simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def] >>
  match_mp_tac (Q.SPECL [`LENGTH f.fn_blocks`, `f`] scfg_o2_iter) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  match_mp_tac (Q.INST [`local` |-> `local`] scfg_djmp_inv_table_protection) >>
  first_assum ACCEPT_TAC
QED
