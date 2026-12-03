Theory functionInlinerSiteReplayAdvanceBlock
Ancestors
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteRun functionInlinerSiteLayout
  functionInlinerSiteRel functionInlinerSiteStep functionInlinerSiteInv functionInlinerContract
  functionInlinerDefs cfgTransform venomInst venomInstProofs venomState venomWf
  venomExecSemantics venomExecProofs venomExecProps o1LowerDloadShared ptrDiscipline
  o1PassContract lowerDloadPtrRawReachable unitShapeDefs frameCfgBoundary contextCodegenRel
  list finite_map pred_set string

Triviality inl_enters_available:
  inl_available ren s t /\ enters_block fn s sp /\ enters_block fn' t tp /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME sb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME tb /\
  MAP (\i. i.inst_outputs) (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
    MAP (\i. MAP ren i.inst_outputs) (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions) ==>
  inl_available ren sp tp
Proof
  simp[enters_block_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  drule_all inl_phis_available >> simp[inl_available_def, lookup_var_def]
QED

Triviality inl_enters_others_available:
  enters_block fn' t tp /\ EVERY (\g. inl_available g.if_var g.if_state t) rest ==>
  EVERY (\g. inl_available g.if_var g.if_state tp) rest
Proof
  simp[enters_block_def, AllCaseEqs(), EVERY_MEM, inl_available_def,
       lookup_var_def, optionTheory.IS_SOME_EXISTS, FLOOKUP_DEF] >>
  rpt strip_tac >> gvs[] >>
  drule eval_phis_preserves_labels >> drule eval_phis_vars_grow >>
  simp[SUBSET_DEF] >> metis_tac[]
QED

Theorem inl_replay_block_phi_source:
  fn_inst_wf fn /\ inliner_phi_labels_closed fn /\ lookup_block l fn.fn_blocks = SOME bb ==>
  EVERY (\i. MEM i (fn_insts fn) /\
      (i.inst_opcode = PHI ==> phi_well_formed i.inst_operands /\
        EVERY (\op. !lab. op = Label lab ==> MEM lab (fn_labels fn)) i.inst_operands))
    bb.bb_instructions
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  simp[EVERY_MEM] >> qx_gen_tac `i` >> disch_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `MEM i (fn_insts fn)` by
    (simp[fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  simp[] >> disch_tac >>
  drule_all cfgNormBaseTheory.inst_wf_phi_well_formed >>
  fs[EVERY_MEM, inliner_phi_labels_closed_def] >> metis_tac[]
QED

Triviality inl_retpc_available:
  inl_available ren s t ==> !w x. lookup_var w s = SOME x ==> ?y. lookup_var (ren w) t = SOME y
Proof
  simp[inl_available_def, optionTheory.IS_SOME_EXISTS] >> metis_tac[]
QED

Triviality inl_enters_relation_vars:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ f.if_state = s /\
  f.if_tvar = tn.t_var /\ f.if_occ = H /\ f.if_prov = G /\
  inl_R lo D tn sites dyn clone_ids
    ((f with <|if_state := sp;
       if_occ := phis_prov s.vs_prev_bb H bb.bb_instructions;
       if_prov := phis_prov s.vs_prev_bb G bb.bb_instructions;
       if_tvar := phis_taint s.vs_prev_bb (tn with t_var := f.if_tvar) bb.bb_instructions|>)::rest) tp ==>
  inl_R lo D (entry_taint_vars fn s tn) sites dyn clone_ids
    ((f with <|if_state := sp; if_occ := entry_prov fn s H;
        if_prov := entry_prov fn s G; if_tvar := (entry_taint_vars fn s tn).t_var|>)::rest) tp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `tn with t_var := f.if_tvar = tn` by simp[taint_component_equality] >>
  qpat_x_assum `inl_R _ _ _ _ _ _ _ _` mp_tac >>
  simp[entry_prov_def, entry_taint_vars_def, inl_R_def, LET_THM, ld_shared_agree_def] >>
  strip_tac >>
  qpat_assum `sp.vs_call_ctx = tp.vs_call_ctx` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  simp[]
QED

Triviality inl_enters_phis_post:
  enters_block fn s sp /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  ?post. eval_phis s bb.bb_instructions = OK post /\
         sp = post with vs_inst_idx := phi_prefix_length bb.bb_instructions
Proof
  simp[enters_block_def] >> strip_tac >> gvs[] >> metis_tac[]
QED

Triviality inl_enters_prev_curr:
  enters_block fn s sp ==> sp.vs_current_bb = s.vs_current_bb /\ sp.vs_prev_bb = s.vs_prev_bb
Proof
  simp[enters_block_def] >> strip_tac >> gvs[] >>
  metis_tac[eval_phis_preserves_current_bb, eval_phis_prev_bb]
QED

Triviality inl_caller_jump_source:
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  is_terminator i.inst_opcode /\ step_inst_base i f.if_state = OK (jump_to l f.if_state) /\
  ~(jump_to l f.if_state).vs_halted /\ enters_block f.if_fn (jump_to l f.if_state) sp /\
  lookup_block split f.if_fn.fn_blocks = SOME src /\ SUC idx < LENGTH src.bb_instructions /\
  f.if_state.vs_current_bb = split ==>
  MEM l (bb_succs <|bb_label := ret; bb_instructions := DROP (SUC idx) src.bb_instructions|>)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `i.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
  `step_inst 0 C i f.if_state = OK (jump_to l f.if_state)` by simp[step_inst_non_invoke] >>
  drule_all active_terminator_cfg_transition >> strip_tac >>
  `sp.vs_current_bb = l` by
    (drule inl_enters_prev_curr >> simp[jump_to_def]) >>
  fs[fn_cfg_edge_def] >>
  `bb = src` by
    (fs[wf_function_def, fn_labels_def] >>
     metis_tac[venomExecProofsTheory.MEM_lookup_block, optionTheory.SOME_11]) >>
  `DROP (SUC idx) src.bb_instructions <> [] /\ src.bb_instructions <> []` by
    (simp[DROP_EQ_NIL] >> Cases_on `src.bb_instructions` >> fs[]) >>
  `LAST (DROP (SUC idx) src.bb_instructions) = LAST src.bb_instructions` by
    simp[last_drop] >>
  qpat_x_assum `bb = src` SUBST_ALL_TAC >>
  simp[bb_succs_def] >>
  Cases_on `DROP (SUC idx) src.bb_instructions` >>
  Cases_on `src.bb_instructions` >> fs[bb_succs_def]
QED

Triviality inl_clone_phi_outputs:
  MAP inline_inst_fields ys = MAP (inline_inst_fields o clone_instruction p labels) xs ==>
  MAP (\i. i.inst_outputs) ys = MAP (\i. MAP (STRCAT p) i.inst_outputs) xs
Proof
  disch_then (mp_tac o Q.AP_TERM `MAP (SND o SND)`) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, inline_inst_fields_def, clone_instruction_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

Theorem inl_site_replay_clone_enters:
  inl_site_layout C C' id ist ist' site /\ inl_site_frame_position site f (g::gs) a /\
  fn_inst_wf f.if_fn /\ inliner_phi_labels_closed f.if_fn /\
  MEM l (fn_labels f.if_fn) /\
  (!v. STRCAT site.site_prefix v NOTIN FDOM g.if_state.vs_vars) /\
  enters_block f.if_fn (jump_to l f.if_state) sp /\
  inl_R lo D tn sites dyn clone_ids (f::g::gs) a.ia_state /\ f.if_tvar = tn.t_var /\
  EVERY (\h. inl_available h.if_var h.if_state a.ia_state) (f::g::gs) ==>
  ?tp.
    enters_block a.ia_fn (jump_to (STRCAT site.site_prefix l) a.ia_state) tp /\
    inl_site_frame_position site (f with if_state := sp) (g::gs) (a with ia_state := tp) /\
    inl_R lo D (entry_taint_vars f.if_fn (jump_to l f.if_state) tn) sites dyn clone_ids
      ((f with <|if_state := sp; if_occ := entry_prov f.if_fn (jump_to l f.if_state) f.if_occ;
        if_prov := entry_prov f.if_fn (jump_to l f.if_state) f.if_prov;
        if_tvar := (entry_taint_vars f.if_fn (jump_to l f.if_state) tn).t_var|>)::g::gs) tp /\
    inl_available f.if_var sp tp /\ EVERY (\h. inl_available h.if_var h.if_state tp) (g::gs)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `fj = f with if_state := jump_to l f.if_state` >>
  qabbrev_tac `tj = jump_to (STRCAT site.site_prefix l) a.ia_state` >>
  `inl_R lo D tn sites dyn clone_ids (fj::g::gs) tj` by
    (simp[Abbr`fj`, Abbr`tj`] >> irule inl_R_jump_to >> simp[]) >>
  `inl_available fj.if_var fj.if_state tj /\ EVERY (\h. inl_available h.if_var h.if_state tj) (g::gs)` by
    fs[Abbr`fj`, Abbr`tj`, jump_to_def, inl_available_def, lookup_var_def, EVERY_MEM] >>
  fs[inl_site_frame_position_def, inl_clone_pc_def] >>
  `?cb. lookup_block l f.if_fn.fn_blocks = SOME cb` by
    (qpat_assum `enters_block _ _ _` (mp_tac o PURE_REWRITE_RULE [enters_block_def]) >>
     simp[jump_to_def] >> metis_tac[]) >>
  `fj.if_state.vs_current_bb = l /\ tj.vs_current_bb = STRCAT site.site_prefix l /\
   fj.if_state.vs_prev_bb = SOME f.if_state.vs_current_bb /\
   tj.vs_prev_bb = SOME (STRCAT site.site_prefix f.if_state.vs_current_bb)` by
    simp[Abbr`fj`, Abbr`tj`, jump_to_def] >>
  drule_all inl_replay_block_phi_source >> strip_tac >>
  `?post. eval_phis fj.if_state cb.bb_instructions = OK post /\
          sp = post with vs_inst_idx := phi_prefix_length cb.bb_instructions` by
    (irule inl_enters_phis_post >> simp[Abbr`fj`] >> metis_tac[]) >>
  `fj.if_fn = f.if_fn /\ fj.if_var = f.if_var` by simp[Abbr`fj`] >>
  `!w x. lookup_var w fj.if_state = SOME x ==> ?y. lookup_var (fj.if_var w) tj = SOME y` by
    metis_tac[inl_retpc_available] >>
  `cb.bb_instructions <> []` by
    (fs[inl_site_layout_def, LET_THM, wf_function_def, bb_well_formed_def] >>
     metis_tac[lookup_block_MEM]) >>
  `site.site_index < LENGTH site.site_block.bb_instructions /\
   (EL site.site_index site.site_block.bb_instructions).inst_opcode = INVOKE` by
    (fs[inl_site_layout_def, LET_THM, get_instruction_def, AllCaseEqs()] >> metis_tac[]) >>
  fs[inl_site_layout_def, LET_THM] >>
  `~MEM (STRCAT site.site_prefix l) (fn_labels site.site_caller) /\
   STRCAT site.site_prefix l <> site.site_return` by metis_tac[] >>
  `?tp. enters_block site.site_target tj tp /\
       inl_clone_pc site.site_prefix sp tp /\
       inl_R lo D tn sites dyn clone_ids
         ((fj with <|if_state := sp; if_occ := phis_prov fj.if_state.vs_prev_bb fj.if_occ cb.bb_instructions;
           if_prov := phis_prov fj.if_state.vs_prev_bb fj.if_prov cb.bb_instructions;
           if_tvar := phis_taint fj.if_state.vs_prev_bb (tn with t_var := fj.if_tvar) cb.bb_instructions|>)::g::gs) tp` by
    (qpat_assum `sp = _` (PURE_ONCE_REWRITE_TAC o single) >>
     irule inl_site_clone_block >> simp[] >>
     conj_tac >-
       (qpat_assum `site.site_prefix = _` (PURE_ONCE_REWRITE_TAC o single o SYM) >> first_assum ACCEPT_TAC) >>
     qexistsl_tac [`b`, `site.site_caller`, `site.site_index`, `ist`, `ist'`, `id`, `site.site_block`] >>
     qpat_assum `fj.if_var = _` (RULE_ASSUM_TAC o PURE_ONCE_REWRITE_RULE o single) >>
     qpat_assum `f.if_var = _` (RULE_ASSUM_TAC o PURE_ONCE_REWRITE_RULE o single) >>
     qpat_assum `f.if_fn = _` (RULE_ASSUM_TAC o PURE_ONCE_REWRITE_RULE o single) >>
     qpat_assum `site.site_prefix = _` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     qpat_assum `site.site_return = _` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     simp[] >> metis_tac[]) >>
  qpat_assum `f.if_fn = _` (RULE_ASSUM_TAC o PURE_ONCE_REWRITE_RULE o single) >>
  drule_all inl_site_clone_phi_prefix >> strip_tac >>
  drule inl_clone_phi_outputs >> strip_tac >>
  `inl_available f.if_var sp tp` by
    (irule inl_enters_available >> qexistsl_tac [`site.site_callee`, `site.site_target`, `fj.if_state`, `cb`, `tj`, `tb`] >>
     qpat_assum `tj.vs_current_bb = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[Abbr`fj`] >> metis_tac[]) >>
  `EVERY (\h. inl_available h.if_var h.if_state tp) (g::gs)` by
    (irule inl_enters_others_available >> qexistsl_tac [`site.site_target`, `tj`] >> simp[]) >>
  `inl_R lo D (entry_taint_vars site.site_callee fj.if_state tn) sites dyn clone_ids
      ((fj with <|if_state := sp; if_occ := entry_prov site.site_callee fj.if_state fj.if_occ;
        if_prov := entry_prov site.site_callee fj.if_state fj.if_prov;
        if_tvar := (entry_taint_vars site.site_callee fj.if_state tn).t_var|>)::g::gs) tp` by
    (irule inl_enters_relation_vars >>
     `tn with t_var := f.if_tvar = tn` by simp[taint_component_equality] >>
     gvs[Abbr`fj`, jump_to_def, inl_frame_fupdcanon]) >>
  qexists_tac `tp` >> gvs[Abbr`fj`, Abbr`tj`, inl_clone_pc_def, inl_frame_fupdcanon]
QED

Triviality inl_caller_phi_outputs:
  MAP inline_inst_fields ys =
    MAP (\i. inline_inst_fields (if repair then subst_label_inst old fresh i else i)) xs ==>
  MAP (\i. i.inst_outputs) ys = MAP (\i. i.inst_outputs) xs
Proof
  disch_then (mp_tac o Q.AP_TERM `MAP (SND o SND)`) >>
  Cases_on `repair` >> simp[MAP_MAP_o, combinTheory.o_DEF, inline_inst_fields_def, subst_label_inst_def]
QED

Triviality inl_phis_pc_relation:
  inl_R lo D tn sites dyn clone_ids (f::rest) t ==>
  inl_R lo D tn sites dyn clone_ids ((f with if_state := f.if_state with vs_inst_idx := i)::rest)
    (t with vs_inst_idx := j)
Proof
  strip_tac >>
  `!s k. s with <|vs_prev_bb := s.vs_prev_bb; vs_current_bb := s.vs_current_bb; vs_inst_idx := k|> =
         s with vs_inst_idx := k` by simp[venom_state_component_equality] >>
  drule inl_R_set_pc >> metis_tac[]
QED

Theorem inl_replay_retained_phis:
  inl_R lo D tn sites dyn clone_ids [f] t /\ f.if_var = I /\ f.if_tvar = tn.t_var /\
  f.if_state.vs_prev_bb = SOME pred /\ MEM pred (fn_labels f.if_fn) /\
  t.vs_prev_bb = SOME (if repair /\ pred = old then fresh else pred) /\
  ~MEM fresh (fn_labels f.if_fn) /\ inl_available I f.if_state t /\
  fn_inst_wf f.if_fn /\ inliner_phi_labels_closed f.if_fn /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME sb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME tb /\
  MAP inline_inst_fields (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
    MAP (\i. inline_inst_fields (if repair then subst_label_inst old fresh i else i))
      (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions) /\
  enters_block f.if_fn f.if_state sp ==>
  ?tp.
    enters_block fn' t tp /\ sp.vs_current_bb = f.if_state.vs_current_bb /\
    t.vs_current_bb = tp.vs_current_bb /\ sp.vs_inst_idx = phi_prefix_length sb.bb_instructions /\
    tp.vs_inst_idx = sp.vs_inst_idx /\ inl_available I sp tp /\
    inl_R lo D (entry_taint_vars f.if_fn f.if_state tn) sites dyn clone_ids
      [f with <|if_state := sp; if_occ := entry_prov f.if_fn f.if_state f.if_occ;
        if_prov := entry_prov f.if_fn f.if_state f.if_prov;
        if_tvar := (entry_taint_vars f.if_fn f.if_state tn).t_var|>] tp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_replay_block_phi_source >> strip_tac >>
  drule_all inl_enters_phis_post >> strip_tac >>
  drule inl_retpc_available >> strip_tac >>
  `?target. eval_phis t tb.bb_instructions = OK target /\
      inl_R lo D tn sites dyn clone_ids [f with <|if_state := post;
        if_occ := phis_prov f.if_state.vs_prev_bb f.if_occ sb.bb_instructions;
        if_prov := phis_prov f.if_state.vs_prev_bb f.if_prov sb.bb_instructions;
        if_tvar := phis_taint f.if_state.vs_prev_bb (tn with t_var := f.if_tvar) sb.bb_instructions|>] target` by
    (irule inl_caller_phis >> simp[] >> conj_tac >- fs[] >>
     qexistsl_tac [`fresh`, `fn_labels f.if_fn`, `old`, `repair`] >> simp[]) >>
  drule inl_caller_phi_outputs >> strip_tac >>
  `phi_prefix_length tb.bb_instructions = phi_prefix_length sb.bb_instructions` by
    (qpat_assum `MAP _ _ = MAP _ _` (mp_tac o Q.AP_TERM `LENGTH`) >>
     simp[LENGTH_TAKE_EQ, phi_prefix_length_le]) >>
  qabbrev_tac `tp = target with vs_inst_idx := phi_prefix_length tb.bb_instructions` >>
  `enters_block fn' t tp` by (simp[Abbr`tp`, enters_block_def] >> metis_tac[]) >>
  `inl_available I sp tp` by
    (irule inl_enters_available >> qexistsl_tac [`f.if_fn`, `fn'`, `f.if_state`, `sb`, `t`, `tb`] >> simp[]) >>
  qexists_tac `tp` >> simp[] >>
  `sp.vs_current_bb = f.if_state.vs_current_bb /\ t.vs_current_bb = tp.vs_current_bb` by
    metis_tac[inl_enters_prev_curr] >>
  `post.vs_current_bb = f.if_state.vs_current_bb` by metis_tac[eval_phis_preserves_current_bb] >>
  simp[Abbr`tp`] >> irule inl_enters_relation_vars >> simp[] >>
  `tn with t_var := f.if_tvar = tn` by simp[taint_component_equality] >>
  drule_at (Pat `inl_R _ _ _ _ _ _ _ target`) inl_phis_pc_relation >>
  disch_then (qspecl_then [`phi_prefix_length sb.bb_instructions`, `phi_prefix_length sb.bb_instructions`] mp_tac) >>
  simp[inl_frame_fupdcanon]
QED

Triviality inl_replay_repair_pred:
  inl_site_layout C C' id ist ist' site /\ inl_site_frame_position site f [] a /\
  active_inst f.if_fn i f.if_state /\ is_terminator i.inst_opcode ==>
  a.ia_state.vs_current_bb =
    if f.if_fn = site.site_caller /\ f.if_state.vs_current_bb = site.site_block.bb_label
    then site.site_return else f.if_state.vs_current_bb
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `f.if_fn = site.site_caller` >> fs[inl_site_frame_position_def, inl_caller_pc_def, LET_THM] >>
  Cases_on `f.if_state.vs_current_bb = site.site_block.bb_label` >> gvs[] >>
  fs[inl_site_layout_def, LET_THM] >>
  `ALL_DISTINCT (fn_labels site.site_caller)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `bb = site.site_block` by metis_tac[optionTheory.SOME_11] >>
  `bb_well_formed (site.site_block)` by metis_tac[lookup_block_MEM, wf_function_def] >>
  `f.if_state.vs_inst_idx = PRE (LENGTH site.site_block.bb_instructions)` by
    (qpat_assum `bb_well_formed _`
       (assume_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [bb_well_formed_def]) >>
     first_x_assum (qspec_then `f.if_state.vs_inst_idx` irule) >>
     qpat_assum `get_instruction bb _ = SOME i`
       (mp_tac o PURE_REWRITE_RULE [get_instruction_def]) >>
     simp[AllCaseEqs()]) >>
  `site.site_index < f.if_state.vs_inst_idx` by decide_tac >> simp[]
QED

Triviality inl_replay_retained_phi_code:
  inl_site_layout C C' id ist ist' site /\ inl_site_frame_position site f [] a /\
  lookup_block l f.if_fn.fn_blocks = SOME sb /\ ~MEM "code_end" (fn_labels f.if_fn) ==>
  ?tb old fresh repair.
    lookup_block l a.ia_fn.fn_blocks = SOME tb /\ ~MEM fresh (fn_labels f.if_fn) /\
    (f.if_fn = site.site_caller ==>
      old = site.site_block.bb_label /\ fresh = site.site_return /\
      (repair <=> MEM sb.bb_label (bb_succs <|bb_label := site.site_return;
        bb_instructions := DROP (SUC site.site_index) site.site_block.bb_instructions|>))) /\
    (f.if_fn <> site.site_caller ==> ~repair /\ tb = sb) /\
    MAP inline_inst_fields (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
      MAP (\i. inline_inst_fields (if repair then subst_label_inst old fresh i else i))
        (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `f.if_fn = site.site_caller` >> fs[inl_site_frame_position_def]
  >- (fs[inl_site_layout_def, LET_THM] >>
      qpat_assum `f.if_fn = _` (RULE_ASSUM_TAC o PURE_ONCE_REWRITE_RULE o single) >>
      qpat_assum `site.site_prefix = _` (fn th =>
        qpat_assum `site.site_return = _` (assume_tac o PURE_ONCE_REWRITE_RULE [th])) >>
      drule_all inl_site_caller_phi_prefix >> strip_tac >>
      qexists_tac `tb` >>
      qpat_assum `site.site_return = return_block_label (inline_prefix _) _`
        (PURE_ONCE_REWRITE_TAC o single o SYM) >>
      simp[] >> IF_CASES_TAC >> simp[MAP_MAP_o, combinTheory.o_DEF] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  qexists_tac `"code_end"` >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]
QED

Theorem inl_site_replay_retained_enters:
  inl_site_layout C C' id ist ist' site /\ inl_site_frame_position site f [] a /\
  wf_function f.if_fn /\ fn_inst_wf f.if_fn /\ fn_shape_ok f.if_fn /\ inliner_phi_labels_closed f.if_fn /\
  active_inst f.if_fn i f.if_state /\ is_terminator i.inst_opcode /\
  step_inst_base i f.if_state = OK (jump_to l f.if_state) /\ ~f.if_state.vs_halted /\
  enters_block f.if_fn (jump_to l f.if_state) sp /\
  inl_R lo D tn sites dyn clone_ids [f] a.ia_state /\ f.if_tvar = tn.t_var /\
  inl_available f.if_var f.if_state a.ia_state ==>
  ?tp.
    enters_block a.ia_fn (jump_to l a.ia_state) tp /\
    inl_site_frame_position site (f with if_state := sp) [] (a with ia_state := tp) /\
    inl_R lo D (entry_taint_vars f.if_fn (jump_to l f.if_state) tn) sites dyn clone_ids
      [f with <|if_state := sp; if_occ := entry_prov f.if_fn (jump_to l f.if_state) f.if_occ;
        if_prov := entry_prov f.if_fn (jump_to l f.if_state) f.if_prov;
        if_tvar := (entry_taint_vars f.if_fn (jump_to l f.if_state) tn).t_var|>] tp /\
    inl_available f.if_var sp tp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_replay_repair_pred >> strip_tac >>
  `f.if_var = I` by fs[inl_site_frame_position_def] >>
  `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `MEM f.if_state.vs_current_bb (fn_labels f.if_fn)` by
    metis_tac[fn_labels_def, stackPlanGenTheory.lookup_block_mem_fn_labels] >>
  `~MEM "code_end" (fn_labels f.if_fn)` by
    (simp[fn_labels_def, MEM_MAP] >> strip_tac >>
     qpat_assum `fn_shape_ok _` (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [fn_shape_ok_def, EVERY_MEM]) >>
     strip_tac >> (metis_tac [reserved_label_def])) >>
  qabbrev_tac `fj = f with if_state := jump_to l f.if_state` >>
  qabbrev_tac `tj = jump_to l a.ia_state` >>
  `enters_block f.if_fn fj.if_state sp` by simp[Abbr`fj`] >>
  `?sb. lookup_block l f.if_fn.fn_blocks = SOME sb` by
    (qpat_assum `enters_block _ (jump_to _ _) _` (mp_tac o PURE_REWRITE_RULE [enters_block_def]) >>
     simp[jump_to_def] >> metis_tac[]) >>
  drule_all inl_replay_retained_phi_code >> strip_tac >>
  `inl_R lo D tn sites dyn clone_ids [fj] tj` by
    (simp[Abbr`fj`, Abbr`tj`] >> irule inl_R_jump_to >> simp[]) >>
  `inl_available I fj.if_state tj` by
    fs[Abbr`fj`, Abbr`tj`, jump_to_def, inl_available_def, lookup_var_def] >>
  `fj.if_state.vs_current_bb = l /\ tj.vs_current_bb = l /\ fj.if_var = I /\
   fj.if_fn = f.if_fn /\ fj.if_tvar = tn.t_var /\ fj.if_state.vs_prev_bb = SOME f.if_state.vs_current_bb` by
    simp[Abbr`fj`, Abbr`tj`, jump_to_def] >>
  `tj.vs_prev_bb = SOME (if repair /\ f.if_state.vs_current_bb = old then fresh else f.if_state.vs_current_bb)` by
    (fs[Abbr`tj`, jump_to_def] >> Cases_on `f.if_fn = site.site_caller` >> fs[] >>
     Cases_on `f.if_state.vs_current_bb = site.site_block.bb_label` >> simp[] >>
     `MEM sb.bb_label (bb_succs <|bb_label := site.site_return;
        bb_instructions := DROP (SUC site.site_index) site.site_block.bb_instructions|>)` by
       (imp_res_tac lookup_block_label >> irule inl_caller_jump_source >>
        conj_tac >- fs[inl_site_layout_def, LET_THM] >>
        qexistsl_tac [`f`, `i`, `sp`, `site.site_block.bb_label`] >>
        fs[inl_site_layout_def, LET_THM, jump_to_def]) >> fs[]) >>
  `fn_inst_wf fj.if_fn /\ inliner_phi_labels_closed fj.if_fn /\
   MEM f.if_state.vs_current_bb (fn_labels fj.if_fn) /\ ~MEM fresh (fn_labels fj.if_fn) /\
   lookup_block fj.if_state.vs_current_bb fj.if_fn.fn_blocks = SOME sb /\
   lookup_block tj.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
   enters_block fj.if_fn fj.if_state sp` by simp[] >>
  drule_all inl_replay_retained_phis >> strip_tac >>
  qexists_tac `tp` >> simp[] >>
  reverse conj_tac >- gvs[Abbr`fj`, inl_frame_fupdcanon] >>
  fs[inl_site_frame_position_def, inl_caller_pc_def, LET_THM] >>
  Cases_on `f.if_fn = site.site_caller` >> fs[] >>
  Cases_on `l = site.site_block.bb_label` >> simp[] >>
  `phi_prefix_length sb.bb_instructions <= site.site_index` suffices_by simp[] >>
  `sb = site.site_block` by fs[inl_site_layout_def, LET_THM] >>
  simp[] >> irule blockPrefixEquivTheory.phi_prefix_length_non_phi >>
  fs[inl_site_layout_def, LET_THM, get_instruction_def, AllCaseEqs()]
QED

(* Replay the selected edge and enter the actual target block, including its PHIs. *)
Theorem inl_advance_block_effect:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a suspended sites dyn /\
  active_inst fn i s /\ is_terminator i.inst_opcode /\ step_inst_base i s = OK post /\
  ~post.vs_halted /\ enters_block fn post sp ==>
  ?l k tp. post = jump_to l s /\ wf_function fn /\
    is_terminator a.ia_inst.inst_opcode /\
    step_inst_base a.ia_inst a.ia_state = OK (jump_to k a.ia_state) /\
    enters_block a.ia_fn (jump_to k a.ia_state) tp /\
    inl_site_frame_position site (f with if_state := sp) rest (a with ia_state := tp) /\
    inl_R lo D (entry_taint_vars fn post tn) sites dyn (inl_site_clone_ids site)
      ((f with <|if_state := sp; if_occ := entry_prov fn post H;
        if_prov := entry_prov fn post G; if_tvar := (entry_taint_vars fn post tn).t_var|>)::rest) tp /\
    inl_available f.if_var sp tp /\ EVERY (\g. inl_available g.if_var g.if_state tp) rest
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_shape_ok C /\ mem_inv raw_mem_ok C vs /\ inliner_site_fresh C ist` by fs[inliner_site_inv_def] >>
  `vs.vs_vars = FEMPTY` by
    fs[o1PassContractTheory.o1_run_state_ok_def, unitTransformDefsTheory.o1_initial_state_ok_def] >>
  `!g u v. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> f.if_var v` by
    (rpt gen_tac >> disch_tac >> irule inl_site_replay_disjoint >> metis_tac[]) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  drule o1LowerDloadOccurrenceTheory.occ_frame_reachable_projection >> strip_tac >>
  drule_all inl_advance_source_code >> strip_tac >>
  drule_all inl_advance_occurrence_env >> strip_tac >>
  `!op l r x. i.inst_opcode = JNZ /\ i.inst_operands = [op; Label l; Label r] /\
      eval_operand op f.if_state = SOME x ==>
      eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME x` by
    (rpt gen_tac >> strip_tac >> irule inl_replay_jump_condition >> simp[] >> metis_tac[]) >>
  `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
   step_inst_base i f.if_state = OK post` by simp[] >>
  drule_all inl_advance_replay_jump >> strip_tac >>
  rename1 `post = jump_to l f.if_state` >>
  qpat_x_assum `post = _` SUBST_ALL_TAC >>
  `fn_inst_wf f.if_fn /\ fn_shape_ok f.if_fn /\ inliner_phi_labels_closed f.if_fn /\
   enters_block f.if_fn (jump_to l f.if_state) sp /\ ~f.if_state.vs_halted` by fs[jump_to_def] >>
  Cases_on `rest` >> fs[]
  >- (drule_all inl_site_replay_retained_enters >> strip_tac >> qexistsl_tac [`l`, `l`, `tp`] >> simp[] >>
      qpat_x_assum `inl_R _ _ (entry_taint_vars _ _ _) _ _ _ _ _` mp_tac >> simp[]) >>
  rename1 `inl_site_frame_position site f (g::gs) a` >>
  `MEM l (fn_labels f.if_fn)` by
    (qpat_assum `enters_block _ (jump_to _ _) _`
       (mp_tac o PURE_REWRITE_RULE [enters_block_def]) >>
     simp[jump_to_def, AllCaseEqs(), fn_labels_def] >>
     metis_tac[stackPlanGenTheory.lookup_block_mem_fn_labels]) >>
  `f.if_var = STRCAT site.site_prefix /\ g.if_var = I` by fs[inl_site_frame_position_def] >>
  `!v. STRCAT site.site_prefix v NOTIN FDOM g.if_state.vs_vars` by metis_tac[combinTheory.I_THM] >>
  `EVERY (\h. inl_available h.if_var h.if_state a.ia_state) (f::g::gs)` by simp[] >>
  drule_all inl_site_replay_clone_enters >> strip_tac >>
  qexistsl_tac [`l`, `STRCAT site.site_prefix l`, `tp`] >> simp[] >>
  qpat_x_assum `EVERY _ (g::gs)` mp_tac >> simp[] >>
  qpat_x_assum `inl_R _ _ (entry_taint_vars _ _ _) _ _ _ _ _` mp_tac >> simp[]
QED
