Theory firstRepeatMakeSsa
Ancestors
  firstRepeatCfg firstRepeatPhi firstRepeatCarry
  makeSsaDefs makeSsaCurrentProps makeSsaCurrentCfg makeSsaCurrentInputOk
  makeSsaCurrentNonDegenerate makeSsaCurrentNonDegCleanup makeSsaCurrentEdgeTrace
  makeSsaCurrentNonDegPhiInput makeSsaPresortShape
  o1MakeSsaFormats o1PassContract cfgTransform irSupply venomInst venomWf list pred_set arithmetic

Theorem make_ssa_first_repeat_preds_bounded:
  make_ssa_current_fn supply func = (func',supply') /\
  wf_function func /\ fn_first_repeat_preds_bounded func ==>
  fn_first_repeat_preds_bounded func'
Proof
  strip_tac >> drule_all make_ssa_sorted_cfg >> strip_tac >>
  drule make_ssa_current_fn_labels >> strip_tac >>
  `ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
  fs[fn_first_repeat_preds_bounded_def] >> rpt strip_tac >>
  `fn_first_repeat_label func lbl` by metis_tac[fn_first_repeat_label_edge_mono] >>
  `num_preds func' lbl <= num_preds func lbl` by
    (irule num_preds_same_labels_mono >> simp[fn_labels_def] >> fs[fn_labels_def]) >>
  metis_tac[LESS_EQ_TRANS]
QED

Triviality phi_pair_length_bound:
  ALL_DISTINCT (MAP FST pairs) /\
  (!p v. MEM (p,v) pairs ==> fn_cfg_edge func p lbl) ==>
  LENGTH pairs <= num_preds func lbl
Proof
  strip_tac >>
  `set (MAP FST pairs) SUBSET set (pred_labels func lbl)` by
    (simp[pred_labels_def, SUBSET_DEF, MEM_MAP, pairTheory.EXISTS_PROD] >> rpt strip_tac >>
     qpat_x_assum `!p v. _ ==> _` drule >>
     simp[fn_cfg_edge_def, block_preds_def, MEM_FILTER] >> metis_tac[]) >>
  `CARD (set (MAP FST pairs)) <= CARD (set (pred_labels func lbl))` by
    (irule CARD_SUBSET >> simp[]) >>
  `CARD (set (MAP FST pairs)) = LENGTH pairs` by simp[ALL_DISTINCT_CARD_LIST_TO_SET] >>
  `CARD (set (pred_labels func lbl)) <= num_preds func lbl` by
    (mp_tac (Q.ISPEC `pred_labels func lbl` (GEN_ALL CARD_LIST_TO_SET)) >> simp[pred_labels_def, num_preds_def]) >>
  metis_tac[LESS_EQ_TRANS]
QED

Triviality phi_two_nonself_slots:
  phi_well_formed ops /\ LENGTH (phi_pairs ops) <= 2 /\
  MEM (p,v) (phi_pairs ops) /\ MEM (q,w) (phi_pairs ops) /\
  v <> w /\ v <> out /\ w <> out ==>
  ?l x k y. ops = [Label l;Var x;Label k;Var y] /\ x <> y /\ x <> out /\ y <> out
Proof
  strip_tac >>
  qabbrev_tac `slots = phi_pairs ops` >>
  `current_phi_slots slots = ops` by simp[Abbr`slots`, current_nondeg_slots_decode] >>
  `?head tail. slots = [head;tail]` by
    (Cases_on `slots` >> fs[] >> Cases_on `t` >> fs[] >-
       metis_tac[pairTheory.PAIR_EQ] >>
     rename1 `rest = []` >>
     Cases_on `rest` >> fs[] >> decide_tac) >>
  PairCases_on `head` >> PairCases_on `tail` >>
  qpat_x_assum `current_phi_slots slots = ops` mp_tac >>
  qpat_x_assum `slots = _` SUBST_ALL_TAC >> simp[current_phi_slots_def] >>
  strip_tac >> gvs[]
QED

Triviality bounded_nondegenerate_phi:
  fn_first_repeat_preds_bounded func /\ fn_inst_wf func /\
  fn_phis_non_degenerate func /\
  (!bb inst. MEM bb func.fn_blocks /\ MEM inst bb.bb_instructions /\
     inst.inst_opcode = PHI ==>
     ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)) /\
     !l v. MEM (l,v) (phi_pairs inst.inst_operands) ==>
       fn_cfg_edge func l bb.bb_label) ==>
  fn_first_repeat_phis_non_degenerate func
Proof
  rw[fn_first_repeat_phis_non_degenerate_def] >>
  `inst_wf inst /\ num_preds func bb.bb_label <= 2` by
    metis_tac[fn_inst_wf_def, fn_first_repeat_preds_bounded_def] >>
  `LENGTH (phi_pairs inst.inst_operands) <= num_preds func bb.bb_label` by
    (irule phi_pair_length_bound >> metis_tac[]) >>
  `LENGTH inst.inst_outputs = 1 /\ phi_well_formed inst.inst_operands` by
    (qpat_x_assum `inst_wf inst` mp_tac >> simp[inst_wf_def]) >>
  `?out. inst.inst_outputs = [out]` by
    (Cases_on `inst.inst_outputs` >> fs[]) >>
  `LENGTH (phi_pairs inst.inst_operands) <= 2` by metis_tac[LESS_EQ_TRANS] >>
  `MEM inst (fn_insts func)` by
    metis_tac[fn_insts_def, fmp_fn_insts_blocks_intro] >>
  fs[fn_phis_non_degenerate_def] >>
  qpat_x_assum `!i out. MEM i (fn_insts func) /\ _ ==> _` drule_all >> strip_tac >>
  drule_all phi_two_nonself_slots >> metis_tac[LESS_EQ_TRANS]
QED


Theorem first_make_ssa_first_repeat_carry:
  EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts func) /\
  make_ssa_input_ok func /\ wf_function func /\ fn_inst_wf func /\
  first_block_no_preds func /\ first_block_no_phi func /\
  ir_supply_covers_fn supply func /\ ir_supply_inst_ok supply /\
  fn_first_repeat_preds_bounded func /\
  make_ssa_current_fn supply func = (func',supply') ==>
  fn_first_repeat_preds_bounded func' /\
  fn_first_repeat_phis_non_degenerate func'
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
  drule_all make_ssa_first_repeat_preds_bounded >> strip_tac >> simp[] >>
  drule_all make_ssa_current_fn_inst_wf >> strip_tac >>
  `make_ssa_precondition func` by fs[make_ssa_input_ok_iff_precondition] >>
  drule_all make_ssa_current_fn_input_ok >> strip_tac >>
  drule_all make_ssa_current_fn_phis_non_degenerate >> strip_tac >>
  irule bounded_nondegenerate_phi >> asm_rewrite_tac[]
QED

Triviality no_leading_phi_means_no_phi:
  !bbs. EVERY bb_well_formed bbs /\ ~blocks_have_leading_phi bbs ==>
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts_blocks bbs)
Proof
  Induct >> simp[blocks_have_leading_phi_def, fn_insts_blocks_def] >>
  gen_tac >> Cases_on `h.bb_instructions` >> gvs[] >> rpt strip_tac >>
  simp[EVERY_MEM, MEM_EL] >> rpt strip_tac >>
  fs[bb_well_formed_def] >>
  qpat_x_assum `!i j. _ ==> _` (qspecl_then [`0`,`SUC n`] mp_tac) >>
  gvs[]
QED

Theorem make_ssa_first_repeat_carry_with_output_ssa:
  wf_function func /\ fn_inst_wf func /\ all_reachable func /\
  fn_defs_reach_uses func /\ first_block_no_preds func /\ first_block_no_phi func /\
  ir_supply_covers_fn supply func /\ ir_supply_inst_ok supply /\
  fn_first_repeat_preds_bounded func /\
  make_ssa_current_fn supply func = (func',supply') /\ wf_ssa func' ==>
  fn_first_repeat_preds_bounded func' /\ fn_first_repeat_phis_non_degenerate func'
Proof
  strip_tac >>
  Cases_on `blocks_have_leading_phi func.fn_blocks`
  >- (`ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
      drule_all make_ssa_first_repeat_preds_bounded >> strip_tac >> simp[] >>
      drule_all make_ssa_current_fn_inst_wf >> strip_tac >>
      drule_all current_nondeg_phi_input >> strip_tac >>
      irule bounded_nondegenerate_phi >> simp[] >>
      fs[wf_ssa_def, def_dominates_uses_def] >> rpt strip_tac >>
      first_x_assum drule_all >> simp[phi_edge_uses_wf_def] >> metis_tac[]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (fn_insts func)` by
    (simp[fn_insts_def] >> irule no_leading_phi_means_no_phi >>
     fs[wf_function_def, EVERY_MEM]) >>
  `make_ssa_input_ok func` by
    (fs[make_ssa_input_ok_def, fn_phi_operands_single_def_def, fn_phi_outputs_single_def_def,
        fn_phis_cover_preds_def, fn_phis_non_degenerate_def, fn_insts_def, EVERY_MEM,
        unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  irule first_make_ssa_first_repeat_carry >>
  qexistsl_tac [`func`,`supply`,`supply'`] >> simp[]
QED
