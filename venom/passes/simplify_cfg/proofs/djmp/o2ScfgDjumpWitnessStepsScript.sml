Theory o2ScfgDjumpWitnessSteps
Ancestors
  o2ScfgDjumpInvariantDefs o2ScfgDjumpPhiFixups o2ScfgDjumpBypassShape o2ScfgDjumpRoundShape
  o2ScfgDjumpRoundPhi simplifyCfgStruct simplifyCfgDefs simplifyCfgGraphShape
  simplifyCfgReferences venomWf venomInst cfgTransform o2UnitShapeDefs
  unitShapeDefs stackPlanTypes unitLabelMapIdentity pred_set list rich_list relation

Theorem djmp_lists_successor:
  djmp_lists f d l ==>
  ?bb. is_djmp_block f d bb /\ MEM bb f.fn_blocks /\ MEM l (bb_succs bb)
Proof
  rw[djmp_lists_def, is_djmp_block_def] >>
  qexists_tac `bb` >> simp[] >>
  conj_tac >- metis_tac[lookup_block_member_label] >>
  Cases_on `bb.bb_instructions` >> gvs[bb_succs_def, get_successors_mem_label, is_terminator_def]
QED

Theorem chain_merge_removed_label_not_djmp_listed:
  scfg_djmp_inv local f /\ can_merge_blocks f a b /\ MEM a f.fn_blocks ==>
  !d. ~djmp_lists f d b.bb_label
Proof
  strip_tac >> rpt strip_tac >> drule djmp_lists_successor >> strip_tac >>
  `bb = a` by metis_tac[can_merge_blocks_unique_pred] >>
  `2 <= LENGTH (bb_succs a)` by (fs[scfg_djmp_inv_def] >> metis_tac[]) >>
  gvs[can_merge_blocks_def]
QED

Theorem sticky_not_one_instruction_successor:
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  can_bypass_jump f a b /\ MEM a f.fn_blocks /\
  djmp_sticky local f P b.bb_label ==> F
Proof
  strip_tac >>
  `?i. b.bb_instructions = [i]` by
    (fs[can_bypass_jump_def] >> Cases_on `b.bb_instructions` >> gvs[] >>
     Cases_on `t` >> gvs[]) >>
  `MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `?target. bb_succs b = [target]` by
    (fs[can_bypass_jump_def, num_succs_def] >>
     Cases_on `bb_succs b` >> gvs[] >> Cases_on `t` >> gvs[]) >>
  fs[djmp_sticky_def] >> gvs[]
  >- (qsuff_tac `MEM t (bb_succs b) /\ MEM e (bb_succs b)`
      >- (simp[] >> fs[reach_avoiding_def] >> metis_tac[RTC_REFL]) >>
      pure_rewrite_tac[bb_succs_def] >>
      simp[get_successors_mem_label, is_terminator_def]) >>
  drule djmp_lists_successor >>
  disch_then (qx_choose_then `db` strip_assume_tac) >>
  `db = a` by metis_tac[can_bypass_jump_unique_pred] >>
  `MEM ebb f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `MEM b.bb_label (bb_succs ebb)` by
    (Cases_on `ebb.bb_instructions` >>
     gvs[bb_succs_def, get_successors_mem_label, is_terminator_def]) >>
  `ebb = a` by metis_tac[can_bypass_jump_unique_pred] >>
  gvs[is_djmp_block_def]
QED

Theorem bypass_removed_label_not_djmp_listed:
  scfg_djmp_inv local f /\ can_bypass_jump f a b /\ MEM a f.fn_blocks /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  EVERY o2_label_positions_ok (fn_insts f) ==>
  !d. ~djmp_lists f d b.bb_label
Proof
  strip_tac >> rpt strip_tac >>
  drule djmp_lists_successor >> strip_tac >>
  `bb = a` by metis_tac[can_bypass_jump_unique_pred] >>
  `LENGTH (bb_succs a) = 2` by fs[can_bypass_jump_def, num_succs_def] >>
  fs[scfg_djmp_inv_def] >>
  `b.bb_label IN P` by metis_tac[] >>
  irule sticky_not_one_instruction_successor >> metis_tac[]
QED

Theorem bypass_source_not_djmp:
  scfg_djmp_inv local f /\ can_bypass_jump f a b /\ MEM a f.fn_blocks /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  EVERY o2_label_positions_ok (fn_insts f) ==>
  ~is_djmp_block f a.bb_label a
Proof
  strip_tac >> strip_tac >>
  `MEM b.bb_label (bb_succs a)` by fs[can_bypass_jump_def] >>
  `djmp_lists f a.bb_label b.bb_label` by
    (fs[is_djmp_block_def] >>
     `MEM (LAST a.bb_instructions) (fn_insts f)` by
       metis_tac[fn_insts_MEM, LAST_MEM] >>
     `o2_label_positions_ok (LAST a.bb_instructions)` by fs[EVERY_MEM] >>
     qpat_x_assum `MEM b.bb_label (bb_succs a)` mp_tac >>
     pure_rewrite_tac[bb_succs_def] >>
     Cases_on `a.bb_instructions` >> gvs[] >>
     rename1 `a.bb_instructions = top::rest` >>
     Cases_on `(LAST (top::rest)).inst_operands` >>
     gvs[djmp_lists_def, o2_label_positions_ok_def,
         get_successors_mem_label, is_terminator_def] >>
     metis_tac[is_label_operand_def]) >>
  metis_tac[bypass_removed_label_not_djmp_listed]
QED
