Theory o2ScfgDjumpAnchors
Ancestors
  o2ScfgDjumpInvariantDefs o2ScfgDjumpWitnessBranches o2ScfgDjumpWitnessFrame o2ScfgDjumpWitnessClass
  simplifyCfgDefs simplifyCfgStruct simplifyCfgBypassDataflow simplifyCfgChainDataflow
  simplifyCfgGraphShape simplifyCfgWfssa simplifyCfgLabelProps cfgTransformProps passSimulationProps
  venomWf venomInst venomExecProps venomExecProofs venomState cfgTransform o2UnitShapeDefs
  unitShapeDefs stackPlanTypes list rich_list

Theorem entry_label_lookup:
  wf_function f /\ fn_entry_label f = SOME e ==>
  ?bb. lookup_block e f.fn_blocks = SOME bb
Proof
  Cases_on `f.fn_blocks` >>
  simp[fn_entry_label_def, entry_block_def, lookup_block_def, FIND_thm]
QED

Triviality entry_anchor_is_successor:
  ebb.bb_instructions <> [] /\
  ((LAST ebb.bb_instructions).inst_opcode = JMP /\
   (LAST ebb.bb_instructions).inst_operands = [Label d] \/
   ?op other. (LAST ebb.bb_instructions).inst_opcode = JNZ /\
              (LAST ebb.bb_instructions).inst_operands = [op; Label d; Label other]) ==>
  MEM d (bb_succs ebb)
Proof
  Cases_on `ebb.bb_instructions` >>
  gvs[bb_succs_def, get_successors_def, MEM_nub, get_label_def, is_terminator_def] >>
  strip_tac >> gvs[is_terminator_def, get_label_def] >> Cases_on `op` >> simp[get_label_def]
QED

Triviality entry_anchor_result:
  fn_entry_label g = SOME e /\ lookup_block e g.fn_blocks = SOME ebb /\
  asserts_cds local g ebb.bb_instructions /\
  (e = d \/
   ebb.bb_instructions <> [] /\
   ((LAST ebb.bb_instructions).inst_opcode = JMP /\
    (LAST ebb.bb_instructions).inst_operands = [Label d] \/
    ?op other. (LAST ebb.bb_instructions).inst_opcode = JNZ /\
              (LAST ebb.bb_instructions).inst_operands = [op; Label d; Label other] /\
              cds_check local g op)) ==>
  djmp_anchored local g d
Proof
  simp[djmp_anchored_def] >> metis_tac[]
QED

Triviality bypass_anchor_end:
  d <> removed /\ o2_label_positions_ok i /\
  (i.inst_opcode = JMP /\ i.inst_operands = [Label d] \/
   ?op other. i.inst_opcode = JNZ /\ i.inst_operands = [op; Label d; Label other] /\
              cds_check local g op) /\
  j = canon_jnz_inst (subst_label_inst removed target i) ==>
  (j.inst_opcode = JMP /\ j.inst_operands = [Label d] \/
   ?op other. j.inst_opcode = JNZ /\ j.inst_operands = [op; Label d; Label other] /\
              cds_check local g op)
Proof
  strip_tac
  >- simp[canon_jnz_inst_def, subst_label_inst_def, subst_label_op_def] >>
  `~is_label_operand op /\ d <> other` by
    (qpat_x_assum `o2_label_positions_ok i` mp_tac >>
     asm_rewrite_tac[o2_label_positions_ok_def] >> simp[label_positions_ok_def]) >>
  Cases_on `op` >>
  gvs[canon_jnz_inst_def, subst_label_inst_def, subst_label_op_def, is_label_operand_def] >>
  Cases_on `other = removed` >> gvs[] >> Cases_on `target = d` >> gvs[]
QED

Theorem bypass_lookup_block_map:
  wf_function f /\ wf_function g /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  lookup_block e f.fn_blocks = SOME ebb /\ lookup_block e g.fn_blocks = SOME out ==>
  ?target edit. bb_succs b = [target] /\
    out.bb_instructions = MAP edit ebb.bb_instructions /\
    (!i. i.inst_opcode = ASSERT ==> edit i = i) /\
    (!i. (edit i).inst_opcode = ASSERT ==> i.inst_opcode = ASSERT) /\
    (!i. e <> a.bb_label /\ i.inst_opcode <> PHI ==> edit i = i) /\
    (!i. i.inst_opcode = JMP \/ i.inst_opcode = JNZ ==>
        edit i = if e = a.bb_label then canon_jnz_inst (subst_label_inst b.bb_label target i) else i)
Proof
  strip_tac >>
  `MEM out g.fn_blocks /\ e = ebb.bb_label /\ e = out.bb_label` by
    metis_tac[lookup_block_member_label] >>
  drule_all do_merge_jump_block_map >>
  disch_then (qx_choose_then `old` (qx_choose_then `target` strip_assume_tac)) >>
  `old = ebb` by
    (`lookup_block old.bb_label f.fn_blocks = SOME old` by
       (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
     metis_tac[optionTheory.SOME_11]) >>
  qpat_x_assum `old = ebb` SUBST_ALL_TAC >>
  qmatch_asmsub_abbrev_tac `out.bb_instructions = MAP edit ebb.bb_instructions` >>
  qexistsl [`target`, `edit`] >> simp[] >>
  qpat_x_assum `out.bb_instructions = _` kall_tac >>
  conj_tac
  >- rw[Abbr `edit`, update_phi_bypass_non_phi, is_terminator_def, combinTheory.I_DEF] >>
  conj_tac
  >- (`!k old new. is_terminator k.inst_opcode ==>
          (canon_jnz_inst (subst_label_inst old new k)).inst_opcode <> ASSERT` by
        (rpt strip_tac >>
         `is_terminator (canon_jnz_inst (subst_label_inst old new k)).inst_opcode`
           by simp[canon_jnz_inst_shape, subst_label_inst_def] >>
         gvs[is_terminator_def]) >>
      rw[Abbr `edit`, update_phi_bypass_shape, combinTheory.I_DEF] >> metis_tac[]) >>
  conj_tac >- rw[Abbr `edit`, update_phi_bypass_non_phi] >>
  rw[Abbr `edit`, combinTheory.I_DEF] >>
  gvs[is_terminator_def, update_phi_bypass_non_phi, canon_jnz_inst_shape, subst_label_inst_def]
QED

Theorem bypass_djmp_anchored:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  ~is_djmp_block f a.bb_label a /\ do_merge_jump f a b lm = SOME (g,lm') /\
  (!d bb. is_djmp_block f d bb ==> djmp_anchored local f d /\ 2 <= LENGTH (bb_succs bb)) /\
  is_djmp_block g d bb ==> djmp_anchored local g d
Proof
  strip_tac >>
  `wf_function g /\ fn_entry_label g = fn_entry_label f` by
    metis_tac[do_merge_jump_wf, do_merge_jump_entry] >>
  `!op. cds_check local f op ==> cds_check local g op` by
    (mp_tac cds_check_transport >> simp[] >>
     disch_then match_mp_tac >> conj_tac >> rpt strip_tac
     >- (irule bypass_nonphi_definition >> metis_tac[]) >>
     irule bypass_cds_local >> metis_tac[]) >>
  drule_all bypass_djmp_origin >>
  disch_then (qx_choose_then `old` strip_assume_tac) >>
  `djmp_anchored local f d` by metis_tac[] >>
  qpat_x_assum `djmp_anchored local f d` (strip_assume_tac o REWRITE_RULE [djmp_anchored_def]) >>
  `?out. lookup_block e g.fn_blocks = SOME out` by metis_tac[entry_label_lookup] >>
  `d <> b.bb_label` by
    (strip_tac >> `old = b` by metis_tac[is_djmp_block_def, optionTheory.SOME_11] >>
     res_tac >> gvs[can_bypass_jump_def, num_succs_def]) >>
  drule_all bypass_lookup_block_map >>
  disch_then (qx_choose_then `target` (qx_choose_then `edit` strip_assume_tac)) >>
  irule entry_anchor_result >> qexistsl [`e`, `out`] >> simp[] >>
  `asserts_cds local g out.bb_instructions` by
    (fs[asserts_cds_def, MEM_MAP] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  simp[LAST_MAP, MAP_EQ_NIL] >>
  rpt strip_tac >> gvs[] >>
  `o2_label_positions_ok (LAST ebb.bb_instructions)` by
    (fs[EVERY_MEM, fn_insts_def, fn_insts_blocks_mem] >>
     metis_tac[lookup_block_member_label, LAST_MEM]) >>
  Cases_on `e = a.bb_label` >>
  fs[] >> metis_tac[bypass_anchor_end]
QED

Theorem merge_lookup_unmerged:
  wf_function f /\ MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\
  lookup_block e f.fn_blocks = SOME ebb /\ e <> a.bb_label /\ e <> b.bb_label ==>
  ?out edit. lookup_block e g.fn_blocks = SOME out /\
    out.bb_instructions = MAP edit ebb.bb_instructions /\
    (!i. i.inst_opcode <> PHI ==> edit i = i) /\
    (!i. (edit i).inst_opcode = i.inst_opcode)
Proof
  strip_tac >>
  qabbrev_tac `mid_blocks = replace_block a.bb_label (merge_blocks a b)
                           (remove_block b.bb_label f.fn_blocks)` >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) mid_blocks)` by
    (simp[Abbr `mid_blocks`] >> irule chain_merge_base_labels >> fs[wf_function_def]) >>
  `lookup_block e mid_blocks = SOME ebb` by
    simp[Abbr `mid_blocks`, lookup_block_replace_neq, lookup_block_remove_neq, merge_blocks_def] >>
  qabbrev_tac `retag = \i. if i.inst_opcode = PHI then subst_label_inst b.bb_label a.bb_label i else i` >>
  qabbrev_tac `map_block = \bb. if MEM bb.bb_label (bb_succs (merge_blocks a b)) then
                      bb with bb_instructions := MAP retag bb.bb_instructions else bb` >>
  `!bb. (map_block bb).bb_label = bb.bb_label` by rw[Abbr `map_block`] >>
  `g.fn_blocks = MAP map_block mid_blocks` by
    simp[Abbr `retag`, Abbr `map_block`, update_succ_phi_labels_exact] >>
  qexists_tac `map_block ebb` >> simp[lookup_block_map] >>
  Cases_on `MEM ebb.bb_label (bb_succs (merge_blocks a b))`
  >- (qexists_tac `retag` >> rw[Abbr `map_block`, Abbr `retag`, subst_label_inst_def]) >>
  qexists_tac `I` >> simp[Abbr `map_block`, combinTheory.I_DEF]
QED

Triviality merge_anchor_entry_label:
  wf_function f /\ first_block_no_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  can_merge_blocks f a b /\ fn_entry_label f = SOME e /\
  lookup_block e f.fn_blocks = SOME ebb /\
  (e = d \/ MEM d (bb_succs ebb)) ==>
  e <> b.bb_label /\ (d = b.bb_label ==> e = a.bb_label) /\
  (d <> b.bb_label /\ e <> d ==> e <> a.bb_label)
Proof
  strip_tac >>
  `e <> b.bb_label` by
    (Cases_on `f.fn_blocks` >> fs[fn_entry_label_def, entry_block_def] >>
     metis_tac[can_merge_blocks_not_entry, NOT_CONS_NIL, HD]) >>
  gvs[] >> conj_tac
  >- (strip_tac >> `ebb = a` by
        (irule can_merge_blocks_unique_pred >> qexistsl [`b`, `f`] >>
         metis_tac[lookup_block_member_label]) >>
      metis_tac[lookup_block_member_label]) >>
  strip_tac >> strip_tac >>
  `ebb = a` by metis_tac[optionTheory.SOME_11] >>
  gvs[can_merge_blocks_def]
QED

Theorem merge_djmp_anchored:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\
  (!d bb. is_djmp_block f d bb ==> djmp_anchored local f d /\
          asserts_cds local f bb.bb_instructions /\ 2 <= LENGTH (bb_succs bb)) /\
  is_djmp_block g d bb ==> djmp_anchored local g d
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `fn_entry_label g = fn_entry_label f` by metis_tac[chain_merge_entry] >>
  `asserts_cds local g bb.bb_instructions` by (irule merge_djmp_asserts >> metis_tac[]) >>
  `!op. cds_check local f op ==> cds_check local g op` by
    (mp_tac cds_check_transport >> simp[] >>
     disch_then match_mp_tac >> conj_tac >> rpt strip_tac
     >- (irule merge_nonphi_definition >> metis_tac[]) >>
     irule merge_cds_local >> simp[is_terminator_def] >> metis_tac[]) >>
  drule_all merge_djmp_origin >>
  disch_then (qx_choose_then `old` strip_assume_tac) >>
  `djmp_anchored local f old.bb_label` by metis_tac[] >>
  qpat_x_assum `djmp_anchored local f old.bb_label`
    (mp_tac o REWRITE_RULE [djmp_anchored_def]) >>
  disch_then (qx_choose_then `e` (qx_choose_then `ebb` (map_every assume_tac o CONJUNCTS))) >>
  `e <> b.bb_label /\ (old.bb_label = b.bb_label ==> e = a.bb_label) /\
   (old.bb_label <> b.bb_label /\ e <> old.bb_label ==> e <> a.bb_label)` by
    (irule merge_anchor_entry_label >> metis_tac[entry_anchor_is_successor]) >>
  Cases_on `e = d`
  >- (irule entry_anchor_result >> qexistsl [`e`, `bb`] >> gvs[is_djmp_block_def]) >>
  `old.bb_label <> b.bb_label /\ e <> a.bb_label` by
    (Cases_on `old.bb_label = b.bb_label` >> gvs[]) >>
  drule_all merge_lookup_unmerged >>
  disch_then (qx_choose_then `out` (qx_choose_then `edit` strip_assume_tac)) >>
  irule entry_anchor_result >> qexistsl [`e`, `out`] >> simp[LAST_MAP, MAP_EQ_NIL] >>
  `asserts_cds local g out.bb_instructions` by
    (fs[asserts_cds_def, MEM_MAP] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  fs[] >> metis_tac[]
QED
