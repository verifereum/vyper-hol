Theory o2ScfgTrialRoundPhi
Ancestors
  o2ScfgTrialPhi o2ScfgTrialBypassShape o2ScfgTrialRoundShape simplifyCfgReferences simplifyCfgPhiShape simplifyCfgGraphShape
  simplifyCfgShape simplifyCfgDefs simplifyCfgInvariant simplifyCfgStruct
  simplifyCfgWfssa simplifyCfgChainDataflow cfgTransformProps cfgTransform
  ctxLookupAgreeHelpers fmpStepStructural venomWf venomInst
  o2UnitShapeDefs unitShapeDefs list rich_list

Triviality bypass_inst_o2_successors:
  o2_label_positions_ok i ==>
  (MEM lbl (get_successors
    (if ~is_terminator i.inst_opcode then i
     else canon_jnz_inst (subst_label_inst old new i))) <=>
   ?l. MEM l (get_successors i) /\ lbl = (if l = old then new else l))
Proof
  strip_tac >> Cases_on `i.inst_opcode = JNZ`
  >- (irule bypass_source_successors_exact >>
      fs[o2_label_positions_ok_def]) >>
  Cases_on `is_terminator i.inst_opcode` >> simp[]
  >- (`canon_jnz_inst (subst_label_inst old new i) = subst_label_inst old new i` by
        (spose_not_then (mp_tac o MATCH_MP canon_jnz_inst_changed) >>
         simp[subst_label_inst_def]) >>
      simp[subst_label_inst_successors_mem]) >>
  simp[get_successors_def]
QED

Theorem bypass_block_successors_o2:
  EVERY inst_wf bb.bb_instructions /\
  EVERY o2_label_positions_ok bb.bb_instructions ==>
  (MEM lbl (bb_succs
    (bb with bb_instructions := MAP (\i.
      if ~is_terminator i.inst_opcode then i
      else canon_jnz_inst (subst_label_inst old new i)) bb.bb_instructions)) <=>
   ?l. MEM l (bb_succs bb) /\ lbl = (if l = old then new else l))
Proof
  strip_tac >> qmatch_goalsub_abbrev_tac `MAP tr bb.bb_instructions` >>
  Cases_on `bb.bb_instructions` >> simp[bb_succs_def] >>
  qspecl_then [`h::t`, `tr`] mp_tac LAST_MAP >>
  (impl_tac >- simp[]) >> pure_rewrite_tac[MAP] >>
  disch_then SUBST1_TAC >> simp[MEM_nub, Abbr `tr`] >>
  irule bypass_inst_o2_successors >>
  metis_tac[EVERY_MEM, LAST_MEM, NOT_CONS_NIL]
QED

Theorem do_merge_jump_pred_labels_o2:
  ALL_DISTINCT (fn_labels f) /\
  EVERY (\bb. bb_well_formed bb) f.fn_blocks /\
  EVERY inst_wf (fn_insts f) /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  MEM x (fn_labels g) /\ MEM l (pred_labels f x) ==>
  MEM (if l = b.bb_label then a.bb_label else l) (pred_labels g x)
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by
    metis_tac[lookup_block_member_label] >>
  `EVERY inst_wf a.bb_instructions /\
   EVERY o2_label_positions_ok a.bb_instructions` by
    metis_tac[ctxLookupAgreeHelpersTheory.EVERY_fn_block] >>
  `a.bb_label <> b.bb_label` by
    (strip_tac >> `a = b` by gvs[] >>
     gvs[can_bypass_jump_def, num_succs_def]) >>
  `x <> b.bb_label` by
    (drule do_merge_jump_labels >> strip_tac >> gvs[MEM_FILTER]) >>
  qpat_x_assum `MEM l (pred_labels f x)`
    (strip_assume_tac o REWRITE_RULE [pred_labels_mem]) >>
  rename1 `MEM src f.fn_blocks` >>
  `src.bb_label = a.bb_label ==> src = a` by
    metis_tac[member_lookup_block_eq] >>
  `src.bb_label = b.bb_label ==> src = b` by
    metis_tac[member_lookup_block_eq] >>
  qpat_x_assum `do_merge_jump f a b lm = _` mp_tac >>
  simp[do_merge_jump_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  rename1 `lookup_block target_lbl f.fn_blocks = SOME target` >>
  `target.bb_label = target_lbl` by metis_tac[lookup_block_member_label] >>
  qmatch_goalsub_abbrev_tac `replace_block a.bb_label source
    (replace_block target_lbl dest rest)` >>
  `source.bb_label = a.bb_label /\ dest.bb_label = target_lbl` by
    simp[Abbr `source`, Abbr `dest`] >>
  `bb_succs dest = bb_succs target` by
    simp[Abbr `dest`, bb_succs_update_phi_bypass_map] >>
  `!lbl. MEM lbl (bb_succs source) <=>
    ?k. MEM k (bb_succs a) /\ lbl = (if k = b.bb_label then target_lbl else k)` by
    (simp[Abbr `source`] >> Cases_on `target_lbl = a.bb_label` >>
     simp[bb_succs_update_phi_bypass_map, bypass_block_successors_o2]) >>
  `MEM source (replace_block a.bb_label source
    (replace_block target_lbl dest rest))` by
    (simp[replace_block_def, Abbr `rest`, remove_block_def, MEM_MAP, MEM_FILTER] >>
     qexists_tac `if a.bb_label = target_lbl then dest else a` >>
     Cases_on `a.bb_label = target_lbl` >> simp[] >>
     qexists_tac `a` >> simp[]) >>
  simp[pred_labels_mem] >>
  Cases_on `src.bb_label = b.bb_label`
  >- (gvs[] >> qexists_tac `source` >> simp[] >>
      metis_tac[can_bypass_jump_def, MEM]) >>
  Cases_on `src.bb_label = a.bb_label`
  >- (gvs[] >> qexists_tac `source` >> simp[] >> metis_tac[]) >>
  Cases_on `src.bb_label = target_lbl`
  >- (`src = target` by (irule member_lookup_block_eq >> metis_tac[]) >>
      qexists_tac `dest` >>
      simp[replace_block_def, Abbr `rest`, remove_block_def, MEM_MAP, MEM_FILTER] >>
      conj_tac >- (qexists_tac `dest` >> simp[] >>
        conj_tac >- metis_tac[] >> qexists_tac `src` >> simp[]) >> metis_tac[]) >>
  qexists_tac `src` >>
  simp[replace_block_def, Abbr `rest`, remove_block_def, MEM_MAP, MEM_FILTER] >>
  qexists_tac `src` >> simp[] >> qexists_tac `src` >> simp[]
QED

Theorem do_merge_jump_phi_preds_o2:
  ALL_DISTINCT (fn_labels f) /\
  EVERY (\bb. bb_well_formed bb) f.fn_blocks /\
  EVERY inst_wf (fn_insts f) /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  (!bb i l. MEM bb f.fn_blocks /\ MEM i bb.bb_instructions /\
    i.inst_opcode = PHI /\ MEM (Label l) i.inst_operands ==>
    MEM l (pred_labels f bb.bb_label)) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\
  can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') ==>
  !bb i l. MEM bb g.fn_blocks /\ MEM i bb.bb_instructions /\
    i.inst_opcode = PHI /\ MEM (Label l) i.inst_operands ==>
    MEM l (pred_labels g bb.bb_label)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `a.bb_label <> b.bb_label` by
    metis_tac[can_bypass_jump_source_distinct] >>
  drule_all do_merge_jump_phi_origin >>
  disch_then (qx_choose_then `orig` (qx_choose_then `oi` strip_assume_tac)) >>
  `inst_wf oi` by
    metis_tac[ctxLookupAgreeHelpersTheory.EVERY_fn_block, EVERY_MEM] >>
  `phi_well_formed oi.inst_operands` by gvs[inst_wf_def] >>
  `MEM bb.bb_label (fn_labels g)` by
    (simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `!k. MEM (Label k) oi.inst_operands ==>
    MEM (if k = b.bb_label then a.bb_label else k)
      (pred_labels g bb.bb_label)` by
    (rpt strip_tac >> irule do_merge_jump_pred_labels_o2 >> metis_tac[]) >>
  Cases_on `MEM orig.bb_label (bb_succs b)` >> gvs[]
  >- (qpat_x_assum `MEM (Label l) _` mp_tac >>
      simp[update_phi_bypass_label] >>
      Cases_on `MEM (Label a.bb_label) oi.inst_operands` >> simp[] >>
      rpt strip_tac >> metis_tac[]) >>
  `l <> b.bb_label` by
    (strip_tac >>
     `MEM b.bb_label (pred_labels f orig.bb_label)` by metis_tac[] >>
     drule_all pred_labels_lookup_edge >> simp[]) >>
  metis_tac[]
QED

Triviality pred_labels_cfg_edge:
  MEM l (pred_labels f x) <=> fn_cfg_edge f l x
Proof
  simp[pred_labels_mem, fn_cfg_edge_def]
QED

Theorem chain_merge_phi_labels_preds:
  wf_function f /\ fn_inst_wf f /\ fn_phi_labels_preds f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = (f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
    (bb_succs (merge_blocks a b))) ==>
  fn_phi_labels_preds g
Proof
  pure_rewrite_tac[fn_phi_labels_preds_def, GSYM pred_labels_cfg_edge] >>
  strip_tac >>
  mp_tac (Q.INST [`f` |-> `f`, `a` |-> `a`, `b` |-> `b`, `g` |-> `g`] chain_merge_phi_preds) >>
  impl_tac
  >- (fs[wf_function_def, GSYM EVERY_MEM, fn_inst_wf_fn_insts, ETA_AX] >> first_assum ACCEPT_TAC) >>
  simp[]
QED

Theorem do_merge_jump_phi_labels_preds_o2:
  wf_function f /\ fn_inst_wf f /\ fn_phi_labels_preds f /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') ==>
  fn_phi_labels_preds g
Proof
  pure_rewrite_tac[fn_phi_labels_preds_def, GSYM pred_labels_cfg_edge] >>
  strip_tac >>
  mp_tac (Q.INST [`f` |-> `f`, `a` |-> `a`, `b` |-> `b`, `g` |-> `g`] do_merge_jump_phi_preds_o2) >>
  impl_tac
  >- (fs[wf_function_def, GSYM EVERY_MEM, fn_inst_wf_fn_insts, ETA_AX] >> first_assum ACCEPT_TAC) >>
  simp[]
QED

Triviality collapse_dfs_o2_round_shape:
  !f lm vis lbl.
    wf_function f /\ fn_inst_wf f /\ fn_phi_labels_preds f /\
    EVERY o2_label_positions_ok (fn_insts f) ==>
    wf_function (FST (collapse_dfs f lm vis lbl)) /\
    fn_inst_wf (FST (collapse_dfs f lm vis lbl)) /\
    fn_phi_labels_preds (FST (collapse_dfs f lm vis lbl)) /\
    EVERY o2_label_positions_ok (fn_insts (FST (collapse_dfs f lm vis lbl)))
Proof
  mp_tac (BETA_RULE (Q.INST [`Q` |-> `\f. wf_function f /\ fn_inst_wf f /\
    fn_phi_labels_preds f /\ EVERY o2_label_positions_ok (fn_insts f)`]
    collapse_dfs_preserves_predicate)) >>
  impl_tac >- (conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `MEM a f.fn_blocks` by metis_tac[lookup_block_member_label] >>
      metis_tac[do_merge_jump_wf, do_merge_jump_fn_inst_wf,
                do_merge_jump_phi_labels_preds_o2, do_merge_jump_o2_label_positions_ok]) >>
  rpt gen_tac >> strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ a.bb_label = lbl /\ b.bb_label = next`
    by metis_tac[lookup_block_member_label] >>
  gvs[] >> rpt conj_tac
  >- (irule chain_merge_wf >> simp[])
  >- (irule chain_merge_fn_inst_wf >> simp[])
  >- (irule chain_merge_phi_labels_preds >> metis_tac[]) >>
  irule chain_merge_o2_label_positions_ok >> metis_tac[]) >>
  simp[]
QED

Theorem simplify_cfg_round_with_labels_o2_label_positions_ok:
  wf_function f /\ fn_inst_wf f /\ EVERY o2_label_positions_ok (fn_insts f) ==>
  EVERY o2_label_positions_ok (fn_insts (FST (simplify_cfg_round_with_labels f)))
Proof
  strip_tac >> simp[simplify_cfg_round_with_labels_def] >>
  Cases_on `fn_entry_label f` >> simp[] >>
  qabbrev_tac `pre = fix_all_phis (remove_unreachable_blocks f)` >>
  `wf_function (remove_unreachable_blocks f) /\
   fn_inst_wf (remove_unreachable_blocks f) /\
   EVERY o2_label_positions_ok (fn_insts (remove_unreachable_blocks f))` by
    metis_tac[remove_unreachable_blocks_wf, remove_unreachable_blocks_fn_inst_wf,
              remove_unreachable_blocks_o2_label_positions_ok] >>
  `wf_function pre /\ fn_inst_wf pre /\ fn_phi_labels_preds pre /\
    EVERY o2_label_positions_ok (fn_insts pre)` by
    (simp[Abbr `pre`] >> metis_tac[fix_all_phis_wf, fix_all_phis_fn_inst_wf,
       fix_all_phis_phi_labels_preds, fix_all_phis_o2_label_positions_ok]) >>
  Cases_on `collapse_dfs pre [] [] x` >> PairCases_on `r` >> simp[] >>
  rename1 `collapse_dfs pre [] [] x = (post,lm,vis)` >>
  drule collapse_dfs_o2_round_shape >>
  disch_then (qspecl_then [`[]`, `[]`, `x`] mp_tac) >> simp[] >>
  strip_tac >>
  `EVERY (\entry. ~MEM (FST entry) (fn_labels post)) lm` by
    (irule simplifyCfgWfssaTheory.collapse_dfs_sources_absent >>
     metis_tac[wf_function_def]) >>
  `subst_block_labels_fn lm post = post` by
    (irule simplifyCfgReferencesTheory.phi_preds_subst_block_labels_identity >>
     fs[wf_function_def, EVERY_MEM, fn_phi_labels_preds_def,
        GSYM pred_labels_cfg_edge, pairTheory.FORALL_PROD] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[] >> irule fix_all_phis_o2_label_positions_ok >>
  metis_tac[remove_unreachable_blocks_fn_inst_wf,
            remove_unreachable_blocks_o2_label_positions_ok]
QED
