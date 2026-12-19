Theory o2ScfgDjumpWitnessClass
Ancestors
  o2ScfgDjumpInvariantDefs o2ScfgDjumpRoundPhi simplifyCfgDefs simplifyCfgStruct
  simplifyCfgGraphShape simplifyCfgLabelProps simplifyCfgPhiShape
  simplifyCfgWfssa simplifyCfgChainDataflow simplifyCfgBypassDataflow
  o2UnitShapeDefs cfgTransform venomWf venomInst venomExecProps venomExecProofs
  simplifyCfgShape cfgTransformProps passSimulationProps list rich_list relation

Triviality map_reachable:
  wf_function f /\ wf_function g /\ fn_entry_label g = fn_entry_label f /\
  (!l. fn_entry_label f = SOME l ==> map_lbl l = l) /\
  (!x y. fn_cfg_edge f x y ==> map_lbl x = map_lbl y \/ fn_cfg_edge g (map_lbl x) (map_lbl y)) /\
  reachable f lbl ==> reachable g (map_lbl lbl)
Proof
  strip_tac >>
  `!x y. RTC (fn_cfg_edge f) x y ==> RTC (fn_cfg_edge g) (map_lbl x) (map_lbl y)` by
    (ho_match_mp_tac rtc_map_simulation >> simp[]) >>
  `fn_cfg_edge f = fn_succ f /\ fn_cfg_edge g = fn_succ g` by
    fs[wf_function_def, FUN_EQ_THM, fn_cfg_edge_iff_fn_succ] >>
  fs[reachable_def] >> metis_tac[]
QED

Theorem merge_reachable_image:
  wf_function f /\ first_block_no_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\
  reachable f lbl ==>
  reachable g (if lbl = b.bb_label then a.bb_label else lbl)
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `wf_function g` by (gvs[] >> irule chain_merge_wf >> metis_tac[]) >>
  `fn_entry_label g = fn_entry_label f` by (gvs[] >> irule chain_merge_entry >> simp[]) >>
  `!l. fn_entry_label f = SOME l ==> l <> b.bb_label` by
    (gen_tac >> Cases_on `f.fn_blocks` >> simp[fn_entry_label_def, entry_block_def] >>
     metis_tac[can_merge_blocks_not_entry, NOT_CONS_NIL, HD]) >>
  mp_tac (Q.INST [`map_lbl` |-> `\l. if l = b.bb_label then a.bb_label else l`] map_reachable) >>
  simp[] >> disch_then irule >> rpt strip_tac >>
  irule chain_merge_edge_simulation >> metis_tac[]
QED

Triviality bypass_edge_image_o2:
  wf_function f /\ fn_inst_wf f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\ fn_cfg_edge f x y ==>
  (if x = b.bb_label then a.bb_label else x) = (if y = b.bb_label then a.bb_label else y) \/
  fn_cfg_edge g (if x = b.bb_label then a.bb_label else x)
    (if y = b.bb_label then a.bb_label else y)
Proof
  strip_tac >> Cases_on `y = b.bb_label`
  >- (`x = a.bb_label` by
        (fs[fn_cfg_edge_def] >> metis_tac[lookup_block_member_label, can_bypass_jump_unique_pred]) >>
      Cases_on `a.bb_label = b.bb_label` >> simp[]) >>
  disj2_tac >> simp[GSYM pred_labels_mem, fn_cfg_edge_def] >>
  irule do_merge_jump_pred_labels_o2 >>
  `MEM y (fn_labels f)` by metis_tac[wf_function_def, fn_succs_closed_def, fn_cfg_edge_def] >>
  `MEM y (fn_labels g)` by (drule do_merge_jump_labels >> simp[MEM_FILTER]) >>
  `MEM x (pred_labels f y)` by metis_tac[pred_labels_mem, fn_cfg_edge_def] >>
  fs[wf_function_def, EVERY_MEM, fn_inst_wf_def, fn_insts_def, fn_insts_blocks_mem] >>
  metis_tac[]
QED

Theorem bypass_reachable_retained:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  reachable f lbl /\ lbl <> b.bb_label ==> reachable g lbl
Proof
  strip_tac >>
  `wf_function g` by metis_tac[do_merge_jump_wf] >>
  `fn_entry_label g = fn_entry_label f` by metis_tac[do_merge_jump_entry] >>
  `!l. fn_entry_label f = SOME l ==> l <> b.bb_label` by
    (gen_tac >> Cases_on `f.fn_blocks` >> simp[fn_entry_label_def, entry_block_def] >>
     metis_tac[can_bypass_jump_not_entry, NOT_CONS_NIL, HD]) >>
  mp_tac (Q.INST [`map_lbl` |-> `\l. if l = b.bb_label then a.bb_label else l`] map_reachable) >>
  simp[] >> disch_then irule >> rpt strip_tac >>
  irule bypass_edge_image_o2 >> metis_tac[]
QED

Triviality lit_of_transport:
  (!v i. fn_def_of f v i /\ i.inst_opcode = ASSIGN ==> fn_def_of g v i) ==>
  !op k. lit_of f op k ==> lit_of g op k
Proof
  strip_tac >> ho_match_mp_tac lit_of_ind >> metis_tac[lit_of_rules]
QED

Triviality cds_word_transport:
  (!v i. fn_def_of f v i /\ (i.inst_opcode = ASSIGN \/ i.inst_opcode = CALLDATASIZE) ==>
         fn_def_of g v i) ==>
  !op. cds_word f op ==> cds_word g op
Proof
  strip_tac >> ho_match_mp_tac cds_word_ind >> metis_tac[cds_word_rules]
QED

Triviality cds_short_transport:
  (!v i. fn_def_of f v i /\ i.inst_opcode <> PHI ==> fn_def_of g v i) /\
  (!op k. lit_of f op k ==> lit_of g op k) /\
  (!i c. (i.inst_opcode = LT \/ i.inst_opcode = GT) /\
         cds_operand local f i c ==> cds_operand local g i c) ==>
  !op. cds_short local f op ==> cds_short local g op
Proof
  strip_tac >> ho_match_mp_tac cds_short_ind >> rpt strip_tac >>
  rename1 `fn_def_of f v i` >>
  `fn_def_of g v i` by (first_x_assum irule >> simp[]) >>
  metis_tac[cds_short_rules]
QED

Theorem cds_check_transport:
  (!v i. fn_def_of f v i /\ i.inst_opcode <> PHI ==> fn_def_of g v i) /\
  (!i c. (i.inst_opcode = LT \/ i.inst_opcode = GT) /\
         cds_local f i c ==> cds_local g i c) ==>
  !op. cds_check local f op ==> cds_check local g op
Proof
  strip_tac >>
  `!v i. fn_def_of f v i /\ i.inst_opcode = ASSIGN ==> fn_def_of g v i` by
    (rpt strip_tac >> first_x_assum irule >> simp[]) >>
  `!v i. fn_def_of f v i /\ (i.inst_opcode = ASSIGN \/ i.inst_opcode = CALLDATASIZE) ==>
         fn_def_of g v i` by
    (rpt strip_tac >>
     qpat_x_assum `!v i. fn_def_of f v i /\ i.inst_opcode <> PHI ==> _` irule >> simp[]) >>
  `!op k. lit_of f op k ==> lit_of g op k` by
    metis_tac[lit_of_transport] >>
  `!op. cds_word f op ==> cds_word g op` by
    metis_tac[cds_word_transport] >>
  `!i c. (i.inst_opcode = LT \/ i.inst_opcode = GT) /\
         cds_operand local f i c ==> cds_operand local g i c` by
    (Cases_on `local` >> simp[cds_operand_def] >> metis_tac[]) >>
  `!op. cds_short local f op ==> cds_short local g op` by
    (mp_tac cds_short_transport >> simp[] >> metis_tac[]) >>
  ho_match_mp_tac cds_check_ind >> rpt strip_tac >>
  rename1 `fn_def_of f v i` >>
  `fn_def_of g v i` by
    (qpat_x_assum `!v i. fn_def_of f v i /\ i.inst_opcode <> PHI ==> _` irule >> simp[]) >>
  metis_tac[cds_check_rules]
QED

Triviality merge_unique_output_nonphi:
  MEM a f.fn_blocks /\ MEM b f.fn_blocks /\
  (!i. MEM i (fn_insts f) /\ MEM v i.inst_outputs ==> i = inst) /\
  inst.inst_opcode <> PHI /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) ==>
  !i. MEM i (fn_insts g) /\ MEM v i.inst_outputs ==> i = inst
Proof
  strip_tac >>
  `EVERY (\bb. EVERY (\i. MEM v i.inst_outputs ==> i = inst) bb.bb_instructions)
         g.fn_blocks` by
    (gvs[] >> irule chain_merge_every_inst >>
     fs[EVERY_MEM, fn_insts_def, fn_insts_blocks_mem] >> rpt strip_tac >>
     gvs[subst_label_inst_def] >> metis_tac[]) >>
  fs[EVERY_MEM, fn_insts_def, fn_insts_blocks_mem] >> metis_tac[]
QED

Theorem merge_nonphi_definition:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  fn_def_of f v inst /\ inst.inst_opcode <> PHI /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) ==> fn_def_of g v inst
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `wf_function g` by (gvs[] >> irule chain_merge_wf >> metis_tac[]) >>
  qpat_x_assum `fn_def_of f v inst` (strip_assume_tac o REWRITE_RULE [fn_def_of_def]) >>
  pure_rewrite_tac[fn_def_of_def] >>
  `MEM bb f.fn_blocks /\ l = bb.bb_label` by metis_tac[lookup_block_member_label] >>
  `!i. MEM i (fn_insts g) /\ MEM v i.inst_outputs ==> i = inst` by
    (rpt strip_tac >> irule merge_unique_output_nonphi >> metis_tac[]) >>
  simp[] >>
  `MEM v inst.inst_outputs` by simp[] >>
  drule_all chain_merge_output_witness >>
  disch_then (qx_choose_then `out` (qx_choose_then `iout` strip_assume_tac)) >>
  `iout = inst` by
    (qpat_x_assum `!i. MEM i (fn_insts g) /\ _ ==> _` irule >>
     simp[fn_insts_def, fn_insts_blocks_mem] >> metis_tac[]) >>
  `lookup_block out.bb_label g.fn_blocks = SOME out` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `reachable g
    (if bb.bb_label = b.bb_label then a.bb_label else bb.bb_label)` by
    (irule merge_reachable_image >> metis_tac[]) >>
  qexistsl [`out.bb_label`, `out`] >> gvs[]
QED

Triviality bypass_unique_output_nonphi:
  MEM a f.fn_blocks /\
  (!i. MEM i (fn_insts f) /\ MEM v i.inst_outputs ==> i = inst) /\
  inst.inst_opcode <> PHI /\ ~is_terminator inst.inst_opcode /\
  do_merge_jump f a b lm = SOME (g,lm') ==>
  !i. MEM i (fn_insts g) /\ MEM v i.inst_outputs ==> i = inst
Proof
  strip_tac >>
  `EVERY (\bb. EVERY (\i. MEM v i.inst_outputs ==> i = inst) bb.bb_instructions)
         g.fn_blocks` by
    (irule do_merge_jump_every_inst >> qexistsl [`a`, `b`, `f`, `lm`, `lm'`] >>
     fs[EVERY_MEM, fn_insts_def, fn_insts_blocks_mem] >> rpt strip_tac
     >- (rename1 `MEM v i.inst_outputs ==> i = inst` >>
         Cases_on `is_terminator i.inst_opcode` >>
         fs[canon_jnz_inst_shape, subst_label_inst_def] >> metis_tac[]) >>
     gvs[update_phi_bypass_outputs, update_phi_bypass_def] >>
     metis_tac[]) >>
  fs[EVERY_MEM, fn_insts_def, fn_insts_blocks_mem] >> metis_tac[]
QED

Theorem bypass_nonphi_definition:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  fn_def_of f v inst /\ inst.inst_opcode <> PHI ==> fn_def_of g v inst
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `wf_function g` by metis_tac[do_merge_jump_wf] >>
  fs[fn_def_of_def] >>
  `MEM bb f.fn_blocks /\ l = bb.bb_label` by metis_tac[lookup_block_member_label] >>
  `MEM v inst.inst_outputs` by simp[] >>
  `~is_terminator inst.inst_opcode` by
    metis_tac[fn_inst_wf_def, terminator_no_outputs, MEM] >>
  `bb.bb_label <> b.bb_label` by
    (strip_tac >> `bb = b` by gvs[] >>
     metis_tac[bypassed_block_no_outputs, MEM]) >>
  `!i. MEM i (fn_insts g) /\ MEM v i.inst_outputs ==> i = inst` by
    (rpt strip_tac >> irule bypass_unique_output_nonphi >> metis_tac[]) >>
  simp[] >>
  drule_all do_merge_jump_output_block >>
  disch_then (qx_choose_then `out` strip_assume_tac) >>
  qpat_x_assum `MEM inst bb.bb_instructions`
    (qx_choose_then `n:num` strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  `MEM v (EL n out.bb_instructions).inst_outputs` by metis_tac[] >>
  `MEM (EL n out.bb_instructions) out.bb_instructions` by simp[EL_MEM] >>
  `EL n out.bb_instructions = inst` by
    (qpat_x_assum `!i. MEM i (fn_insts g) /\ _ ==> _` irule >>
     simp[fn_insts_def, fn_insts_blocks_mem] >> metis_tac[]) >>
  `lookup_block out.bb_label g.fn_blocks = SOME out` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `reachable g out.bb_label` by (irule bypass_reachable_retained >> metis_tac[]) >>
  metis_tac[]
QED

Theorem bypass_cds_local:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  (i.inst_opcode = LT \/ i.inst_opcode = GT) /\ cds_local f i c ==>
  cds_local g i c
Proof
  strip_tac >> fs[cds_local_def] >>
  `MEM bb f.fn_blocks /\ l = bb.bb_label /\ MEM b f.fn_blocks` by
    metis_tac[lookup_block_member_label] >>
  `MEM v ci.inst_outputs` by fs[fn_def_of_def] >>
  `bb.bb_label <> b.bb_label` by
    (strip_tac >> `bb = b` by gvs[] >>
     `MEM ci b.bb_instructions` by gvs[] >>
     metis_tac[bypassed_block_no_outputs, MEM]) >>
  `fn_def_of g v ci` by (irule bypass_nonphi_definition >> simp[] >> metis_tac[]) >>
  `wf_function g` by metis_tac[do_merge_jump_wf] >>
  drule_all do_merge_jump_output_block >>
  disch_then (qx_choose_then `out` strip_assume_tac) >>
  drule_all do_merge_jump_block_map >>
  disch_then (qx_choose_then `old` (qx_choose_then `target` strip_assume_tac)) >>
  `old = bb` by
    (`lookup_block old.bb_label f.fn_blocks = SOME old` by
       (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >> gvs[]) >>
  qpat_x_assum `old = bb` SUBST_ALL_TAC >>
  qmatch_asmsub_abbrev_tac `out.bb_instructions = MAP edit bb.bb_instructions` >>
  `!k. k.inst_opcode <> PHI /\ ~is_terminator k.inst_opcode ==> edit k = k` by
    rw[Abbr `edit`, update_phi_bypass_def, combinTheory.I_DEF] >>
  `lookup_block out.bb_label g.fn_blocks = SOME out` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `edit i = i /\ edit ci = ci` by
    (conj_tac >> first_x_assum irule >> simp[is_terminator_def]) >>
  qexistsl [`out.bb_label`, `out`, `MAP edit pre`, `MAP edit post`] >>
  simp[] >> qexists_tac `ci` >> simp[MEM_MAP] >>
  qexists_tac `ci` >> simp[]
QED

Theorem merge_cds_local:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI /\ cds_local f i c ==>
  cds_local g i c
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ a.bb_label <> b.bb_label` by
    metis_tac[lookup_block_member_label, can_merge_blocks_distinct] >>
  fs[cds_local_def] >>
  `l = bb.bb_label` by metis_tac[lookup_block_member_label] >>
  `fn_def_of g v ci` by (irule merge_nonphi_definition >> simp[] >> metis_tac[]) >>
  qabbrev_tac `mid_blocks = replace_block a.bb_label (merge_blocks a b)
                     (remove_block b.bb_label f.fn_blocks)` >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) mid_blocks)` by
    (simp[Abbr `mid_blocks`] >> irule chain_merge_base_labels >> fs[wf_function_def]) >>
  `lookup_block a.bb_label mid_blocks = SOME (merge_blocks a b)` by
    (simp[Abbr `mid_blocks`] >> irule lookup_block_replace_eq >>
     simp[merge_blocks_def, lookup_block_remove_neq] >> metis_tac[]) >>
  sg `?mid pre' post'. lookup_block mid.bb_label mid_blocks = SOME mid /\
                  mid.bb_instructions = pre' ++ [i] ++ post' /\ MEM ci pre'`
  >- (Cases_on `l = b.bb_label`
      >- (`bb = b` by metis_tac[optionTheory.SOME_11] >>
          qexistsl [`merge_blocks a b`, `FRONT a.bb_instructions ++ pre`, `post`] >>
          gvs[merge_blocks_def, APPEND_ASSOC]) >>
      Cases_on `l = a.bb_label`
      >- (`bb = a` by metis_tac[optionTheory.SOME_11] >>
          `is_terminator (LAST a.bb_instructions).inst_opcode` by
            metis_tac[wf_function_def, bb_well_formed_def] >>
          `post <> []` by (strip_tac >> gvs[is_terminator_def]) >>
          qexistsl [`merge_blocks a b`, `pre`, `FRONT post ++ b.bb_instructions`] >>
          gvs[merge_blocks_def, FRONT_APPEND_NOT_NIL, APPEND_ASSOC]) >>
      qexistsl [`bb`, `pre`, `post`] >>
      gvs[Abbr `mid_blocks`, lookup_block_replace_neq, lookup_block_remove_neq, merge_blocks_def]) >>
  qabbrev_tac `edit = \j. if j.inst_opcode = PHI then subst_label_inst b.bb_label a.bb_label j
                        else j` >>
  qabbrev_tac `retag_block = \bb. if MEM bb.bb_label (bb_succs (merge_blocks a b)) then
                         bb with bb_instructions := MAP edit bb.bb_instructions else bb` >>
  `g.fn_blocks = MAP retag_block mid_blocks` by
    (simp[Abbr `retag_block`, Abbr `edit`, update_succ_phi_labels_exact]) >>
  `!bb. (retag_block bb).bb_label = bb.bb_label` by rw[Abbr `retag_block`] >>
  `lookup_block mid.bb_label g.fn_blocks = SOME (retag_block mid)` by
    simp[lookup_block_map] >>
  qexistsl [`mid.bb_label`, `retag_block mid`] >> simp[] >>
  rw[Abbr `retag_block`]
  >- (qexistsl [`MAP edit pre'`, `MAP edit post'`, `ci`] >>
      fs[Abbr `edit`, MEM_MAP] >> qexists_tac `ci` >> simp[]) >>
  qexistsl [`pre'`, `post'`, `ci`] >> fs[]
QED
