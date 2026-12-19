Theory simplifyCfgDjumpDataOrigin
Ancestors
  simplifyCfgBypassDataflow simplifyCfgShape simplifyCfgDefs simplifyCfgInvariant
  venomFnInstsProofs venomWf cfgTransform rich_list list pred_set

val listed_targets_in = ``\repr allowed inst. inst.inst_opcode = DJMP ==>
  !lbl. MEM (Label lbl) (DROP 1 inst.inst_operands) ==> repr lbl IN allowed``

Triviality listed_targets_subst:
  ^listed_targets_in repr allowed inst /\ repr old = repr new ==>
  ^listed_targets_in repr allowed (subst_label_inst old new inst)
Proof
  simp[subst_label_inst_def, GSYM MAP_DROP, MEM_MAP] >>
  rpt strip_tac >> rename1 `Label lbl = subst_label_op old new operand` >>
  Cases_on `operand` >> gvs[subst_label_op_def] >>
  fs[AllCaseEqs()] >> metis_tac[]
QED

Triviality listed_targets_canon:
  ^listed_targets_in repr allowed inst ==>
  ^listed_targets_in repr allowed (canon_jnz_inst inst)
Proof
  Cases_on `canon_jnz_inst inst = inst` >> simp[] >>
  drule_then strip_assume_tac canon_jnz_inst_changed >> simp[]
QED

Triviality listed_targets_phi_bypass:
  ^listed_targets_in repr allowed inst ==>
  ^listed_targets_in repr allowed (update_phi_bypass a b inst)
Proof
  Cases_on `inst.inst_opcode = PHI` >>
  simp[update_phi_bypass_def, update_phi_bypass_opcode] >> rw[]
QED

Theorem bypass_preserves_listed_target_representatives:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  EVERY (\(old,new). repr old = repr new) lm' /\
  EVERY (^listed_targets_in repr allowed) (fn_insts f) ==>
  EVERY (^listed_targets_in repr allowed) (fn_insts g)
Proof
  strip_tac >> rewrite_tac[EVERY_MEM] >> rpt strip_tac >>
  drule fn_insts_mem_block >> strip_tac >>
  drule_all do_merge_jump_block_map >> strip_tac >>
  rename1 `bb_succs b = [target]` >>
  `lm' = (b.bb_label,target)::lm` by fs[do_merge_jump_def, AllCaseEqs()] >>
  `repr b.bb_label = repr target` by fs[] >>
  fs[MEM_MAP] >>
  rename1 `MEM before_inst source.bb_instructions` >>
  `^listed_targets_in repr allowed before_inst` by
    (fs[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  rpt (COND_CASES_TAC >> gvs[combinTheory.I_DEF]) >>
  metis_tac[listed_targets_subst, listed_targets_canon, listed_targets_phi_bypass]
QED
