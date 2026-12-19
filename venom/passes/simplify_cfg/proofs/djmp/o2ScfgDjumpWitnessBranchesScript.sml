Theory o2ScfgDjumpWitnessBranches
Ancestors
  o2ScfgDjumpInvariantDefs o2ScfgDjumpWitnessFrame o2ScfgDjumpWitnessClass
  simplifyCfgDefs simplifyCfgBypassDataflow simplifyCfgStruct simplifyCfgGraphShape simplifyCfgWfssa
  cfgTransform venomInst venomState venomWf venomExecProps stackPlanTypes o2UnitShapeDefs
  list rich_list relation pred_set

Theorem bypass_sticky_s2_targets_distinct:
  t <> e /\ b NOTIN P /\ fn_succ f b target /\
  (!x. RTC (fn_succ f) t x ==> ~reach_avoiding f P e x) ==>
  (if t = b then target else t) <> (if e = b then target else e)
Proof
  strip_tac >> Cases_on `t = b` >> Cases_on `e = b` >> gvs[] >>
  strip_tac >> gvs[reach_avoiding_def]
  >- (first_x_assum (qspec_then `e` mp_tac) >>
      simp[RTC_REFL, RTC_SINGLE]) >>
  first_x_assum (qspec_then `t` mp_tac) >> simp[RTC_REFL] >>
  irule RTC_SINGLE >> simp[]
QED

Theorem bypass_entry_anchor_terminator:
  i.inst_opcode = JNZ /\ i.inst_operands = [op; Label d; Label b] /\
  ~is_label_operand op /\ d <> b ==>
  (canon_jnz_inst (subst_label_inst b target i)).inst_opcode =
    (if target = d then JMP else JNZ) /\
  (canon_jnz_inst (subst_label_inst b target i)).inst_operands =
    (if target = d then [Label d] else [op; Label d; Label target])
Proof
  strip_tac >> Cases_on `op` >>
  gvs[is_label_operand_def, canon_jnz_inst_def, subst_label_inst_def,
      subst_label_op_def] >>
  Cases_on `target = d` >> gvs[]
QED

Theorem djmp_anchored_by_entry_jmp:
  fn_entry_label f = SOME e /\ lookup_block e f.fn_blocks = SOME bb /\
  asserts_cds local f bb.bb_instructions /\ bb.bb_instructions <> [] /\
  (LAST bb.bb_instructions).inst_opcode = JMP /\
  (LAST bb.bb_instructions).inst_operands = [Label d] ==>
  djmp_anchored local f d
Proof
  simp[djmp_anchored_def] >> metis_tac[]
QED

Theorem bypass_djmp_asserts:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  ~is_djmp_block f a.bb_label a /\ do_merge_jump f a b lm = SOME (g,lm') /\
  (!d bb. is_djmp_block f d bb ==> asserts_cds local f bb.bb_instructions) /\
  is_djmp_block g d bb ==> asserts_cds local g bb.bb_instructions
Proof
  strip_tac >>
  `!op. cds_check local f op ==> cds_check local g op` by
    (mp_tac cds_check_transport >> simp[] >>
     disch_then match_mp_tac >> conj_tac >> rpt strip_tac
     >- (irule bypass_nonphi_definition >> metis_tac[]) >>
     irule bypass_cds_local >> metis_tac[]) >>
  `MEM bb g.fn_blocks /\ d = bb.bb_label` by
    metis_tac[is_djmp_block_def, lookup_block_member_label] >>
  drule_all bypass_djmp_origin >>
  disch_then (qx_choose_then `src` strip_assume_tac) >>
  drule_all do_merge_jump_block_map >>
  disch_then (qx_choose_then `old` (qx_choose_then `target` strip_assume_tac)) >>
  `lookup_block old.bb_label f.fn_blocks = SOME old` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `src = old` by metis_tac[is_djmp_block_def, optionTheory.SOME_11] >>
  `old.bb_label <> a.bb_label` by
    (strip_tac >> `old = a` by gvs[] >> gvs[]) >>
  `asserts_cds local f old.bb_instructions` by metis_tac[] >>
  Cases_on `old.bb_label = target` >>
  fs[asserts_cds_def, MEM_MAP] >> rpt strip_tac >>
  gvs[update_phi_bypass_shape, update_phi_bypass_non_phi] >>
  metis_tac[]
QED

Theorem merge_anchor_prefix_asserts:
  wf_function f /\ first_block_no_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\ can_merge_blocks f a b /\
  djmp_anchored local f b.bb_label ==> asserts_cds local f a.bb_instructions
Proof
  strip_tac >> fs[djmp_anchored_def] >>
  `b.bb_label <> e` by
    (Cases_on `f.fn_blocks` >> fs[fn_entry_label_def, entry_block_def] >>
     metis_tac[can_merge_blocks_not_entry, NOT_CONS_NIL, HD]) >>
  gvs[] >>
  `MEM b.bb_label (bb_succs ebb)` by
    (Cases_on `ebb.bb_instructions` >>
     gvs[bb_succs_def, get_successors_def, MEM_nub, get_label_def, is_terminator_def] >>
     Cases_on `op` >> simp[get_label_def]) >>
  `ebb = a` by
    (irule can_merge_blocks_unique_pred >> qexistsl [`b`, `f`] >>
     metis_tac[lookup_block_member_label]) >>
  gvs[]
QED

Theorem merge_djmp_asserts:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\
  (!d bb. is_djmp_block f d bb ==> djmp_anchored local f d /\
          asserts_cds local f bb.bb_instructions /\ 2 <= LENGTH (bb_succs bb)) /\
  is_djmp_block g d bb ==> asserts_cds local g bb.bb_instructions
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `!op. cds_check local f op ==> cds_check local g op` by
    (mp_tac cds_check_transport >> simp[] >>
     disch_then match_mp_tac >> conj_tac >> rpt strip_tac
     >- (irule merge_nonphi_definition >> metis_tac[]) >>
     irule merge_cds_local >> simp[is_terminator_def] >> metis_tac[]) >>
  drule_all merge_djmp_origin >>
  disch_then (qx_choose_then `old` strip_assume_tac) >>
  `MEM bb g.fn_blocks /\ d = bb.bb_label` by
    metis_tac[is_djmp_block_def, lookup_block_member_label] >>
  qabbrev_tac `mid_blocks = replace_block a.bb_label (merge_blocks a b)
                     (remove_block b.bb_label f.fn_blocks)` >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) mid_blocks)` by
    (simp[Abbr `mid_blocks`] >> irule chain_merge_base_labels >> fs[wf_function_def]) >>
  qpat_x_assum `MEM bb g.fn_blocks` mp_tac >> asm_rewrite_tac[] >>
  simp[update_succ_phi_labels_exact, MEM_MAP] >>
  disch_then (qx_choose_then `mid` strip_assume_tac) >>
  `bb.bb_label = mid.bb_label` by (qpat_x_assum `bb = _` (once_rewrite_tac o single) >> rw[]) >>
  `asserts_cds local f mid.bb_instructions` by
    (qpat_x_assum `MEM mid mid_blocks` mp_tac >>
     simp[Abbr `mid_blocks`, replace_block_def, remove_block_def, MEM_MAP, MEM_FILTER] >>
     disch_then (qx_choose_then `src` strip_assume_tac) >>
     Cases_on `src.bb_label = a.bb_label` >> gvs[merge_blocks_def]
     >- (`old.bb_label = b.bb_label` by
           (Cases_on `old.bb_label = b.bb_label` >> gvs[] >>
            `old = a` by metis_tac[is_djmp_block_def, optionTheory.SOME_11] >>
            fs[can_merge_blocks_def] >> res_tac >> gvs[]) >>
         `old = b` by metis_tac[is_djmp_block_def, optionTheory.SOME_11] >>
         `asserts_cds local f a.bb_instructions` by
           (irule merge_anchor_prefix_asserts >> metis_tac[]) >>
         `asserts_cds local f b.bb_instructions` by metis_tac[] >>
         Cases_on `a.bb_instructions` >> fs[asserts_cds_def] >> metis_tac[MEM_FRONT, MEM]) >>
     `lookup_block mid.bb_label f.fn_blocks = SOME mid` by
       (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
     `old = mid` by
       (Cases_on `old.bb_label = b.bb_label` >>
        gvs[] >> metis_tac[is_djmp_block_def, optionTheory.SOME_11]) >>
     metis_tac[]) >>
  Cases_on `MEM mid.bb_label (bb_succs (merge_blocks a b))` >>
  gvs[asserts_cds_def, MEM_MAP] >> rpt strip_tac >>
  gvs[subst_label_inst_def, AllCaseEqs(), update_succ_phi_labels_exact] >>
  metis_tac[]
QED
