Theory o2WalkLoadElimInstructions
Ancestors
  o2WalkLoadElimGeometry o2WalkLoadElimOperands cfgWf
  loadElimDefs loadElimOriginHelpers loadElimRoundStructure loadElimRoundWf
  loadElimRoundNames loadElimActionFreshness loadElimRoundUniqueness
  loadElimStaticPhiInputs loadElimStaticPointClosure loadElimPhiCapture
  loadElimKeyShapeInvariant loadElimTargetWrites codegenReadyCompute cfgCorrectnessProof
  cfgAnalysisProps cfgDefs venomWf venomWfProps venomInst venomExecProps
  unitShapeDefs unitLabelMapIdentity o2UnitShapeDefs stackPlanTypes
  copyPhiVarOrigin irSupply venomFnScheduleRunner passSharedDefs finite_map
  pred_set list arithmetic pair rich_list

Overload le_memory_op[local] =
  ``\op. MEM op [MLOAD; SLOAD; TLOAD; DLOAD; CALLDATALOAD; MSTORE; SSTORE; TSTORE]``

Overload le_instruction_origin[local] =
  ``\fn lbl i.
    (?bb. MEM bb fn.fn_blocks /\ bb.bb_label = lbl /\ MEM i bb.bb_instructions) \/
    (inst_shape_ok_at ShapeO2 i /\ MEM i.inst_opcode [PHI; ASSIGN; NOP] /\
     (!l. MEM (Label l) i.inst_operands ==> MEM l (fn_labels fn)) /\
     (i.inst_opcode = PHI ==>
        !a v. MEM (a,v) (phi_pairs i.inst_operands) ==> fn_cfg_edge fn a lbl) /\
     (!v. retpc_var fn v ==> ~MEM v i.inst_outputs /\ ~MEM (Var v) i.inst_operands))``

Theorem le_memory_output_nonretpc[local]:
  ssa_form fn /\ MEM i (fn_insts fn) /\ le_memory_op i.inst_opcode /\
  MEM v i.inst_outputs ==> ~retpc_var fn v
Proof
  strip_tac >> strip_tac >>
  fs[retpc_var_def] >> drule copy_phi_var_has_writer >>
  disch_then (qx_choose_then `writer` (map_every assume_tac o CONJUNCTS)) >>
  `writer = i` by (fs[fn_insts_MEM] >> metis_tac[ssa_form_output_unique]) >>
  gvs[MEM]
QED

Theorem le_action_name_nonretpc[local]:
  le_round_name_bound original fn su /\
  MEM pa (FST (collect_phi_actions su m ctx cfg result original fn)) ==>
  ~retpc_var original pa.pa_phi_out
Proof
  strip_tac >> strip_tac >>
  `~MEM pa.pa_phi_out (fn_all_vars original)` by
    (Cases_on `collect_phi_actions su m ctx cfg result original fn` >>
     PairCases_on `r` >> drule le_collected_action_freshness >> strip_tac >>
     fs[le_round_name_bound_def, SUBSET_DEF, IN_DISJOINT, MEM_MAP] >> metis_tac[]) >>
  fs[retpc_var_def, GSYM le_fn_ir_vars_eq] >>
  fs[fn_ir_vars_member] >>
  metis_tac[copy_phi_var_has_writer, fn_insts_MEM]
QED

Theorem le_walk_new_phi[local]:
  wf_function original /\ fn_inst_wf original /\ first_block_no_preds original /\
  fn_labels fn = fn_labels original /\ all_reachable original /\ ssa_form original /\
  le_round_name_bound original fn su /\ opaque_use_ok original /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts original) /\ le_configured_context snapshot /\
  MEM j (phis_for_block (FST (collect_phi_actions su m ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) lbl) ==>
  le_instruction_origin original lbl j
Proof
  strip_tac >> drule phis_for_block_member >> strip_tac >> gvs[] >>
  drule_all_then strip_assume_tac le_walk_collected_phi_operands >>
  drule_all_then assume_tac le_action_name_nonretpc >>
  drule collect_phi_actions_member >> strip_tac >>
  drule le_compute_phi_action_certificate >> strip_tac >>
  gvs[le_phi_pairs_generated] >>
  disj2_tac >>
  simp_tac bool_ss [inst_shape_ok_at_def, instruction_accessors] >>
  simp[is_read0_opcode_def, Once o2_label_positions_ok_def,
       le_phi_pairs_generated] >>
  simp[Once label_positions_ok_def] >>
  `!l v. MEM (l,v) pairs ==>
    MEM l (fn_labels original) /\ fn_cfg_edge original l pa.pa_join_lbl /\ ~retpc_var original v` by
    (rpt gen_tac >> disch_tac >>
     `MEM l (cfg_preds_of (cfg_analyze original) pa.pa_join_lbl)` by
       (`MEM l (MAP FST pairs)` by (simp[MEM_MAP] >> qexists `(l,v)` >> simp[]) >>
        metis_tac[]) >>
     `MEM l (fn_labels original)` by metis_tac[cfg_analyze_pred_labels] >>
     `fn_reachable original l` by (fs[all_reachable_def, fn_labels_def, MEM_MAP] >> metis_tac[]) >>
     simp[] >> conj_tac
     >- metis_tac[fn_cfg_edge_cfg_analyze, cfg_edge_symmetry_uncond] >>
     irule le_walk_boundary_operand >>
     fs[EVERY_MEM] >> metis_tac[pairTheory.FST, pairTheory.SND]) >>
  `!pairs. (!l v. MEM (l,v) pairs ==> MEM l (fn_labels original) /\ ~retpc_var original v) ==>
     (!l. MEM (Label l) (mk_phi_ops_from_pairs pairs) ==> MEM l (fn_labels original)) /\
     (!v. retpc_var original v ==> ~MEM (Var v) (mk_phi_ops_from_pairs pairs))` by
    (Induct >> simp[mk_phi_ops_from_pairs_def] >> gen_tac >> PairCases_on `h` >>
     simp[mk_phi_ops_from_pairs_def] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem le_walk_body_inst[local]:
  wf_function original /\ fn_inst_wf original /\ ssa_form original /\ all_reachable original /\
  opaque_use_ok original /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts original) /\
  le_configured_context snapshot /\ le_configured_context ctx /\
  lookup_block lbl original.fn_blocks = SOME bb /\ n < LENGTH bb.bb_instructions /\
  le_instruction_origin original lbl i /\
  (!pa. MEM pa selected ==> ~retpc_var original pa.pa_phi_out) ==>
  le_instruction_origin original lbl
    (load_elim_inst ctx selected (df_at NONE (load_analyze snapshot original) lbl n) i)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `j = load_elim_inst ctx selected (df_at NONE (load_analyze snapshot original) lbl n) i` >>
  Cases_on `j = i` >- (qpat_x_assum `j = i` SUBST_ALL_TAC >> first_assum ACCEPT_TAC) >>
  qpat_assum `Abbrev (j = _)` (mp_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  disch_then (fn eq => qpat_assum `j <> i` (mp_tac o MATCH_MP load_elim_inst_changed o CONJ eq)) >>
  strip_tac >>
  `le_memory_op i.inst_opcode` by
    gvs[le_configured_context_def, memory_config_def, transient_config_def,
        storage_config_def, dload_config_def, calldataload_config_def] >>
  `!v. MEM v i.inst_outputs ==> ~retpc_var original v` by
    (gen_tac >> disch_tac >>
     qpat_x_assum `le_instruction_origin original lbl i` strip_assume_tac
     >- (irule le_memory_output_nonretpc >> asm_simp_tac bool_ss [] >> qexists `i` >>
         asm_simp_tac bool_ss [fn_insts_MEM] >> metis_tac[]) >>
     gvs[]) >>
  `fn_reachable original lbl` by
    (fs[all_reachable_def] >> metis_tac[lookup_block_MEM, lookup_block_label]) >>
  disj2_tac >>
  gvs[mk_assign_inst_def, mk_nop_inst_def] >>
  simp_tac bool_ss [inst_shape_ok_at_def, instruction_accessors] >>
  simp[is_read0_opcode_def, Once o2_label_positions_ok_def] >>
  simp[Once label_positions_ok_def] >>
  metis_tac[le_walk_singleton_operand, LESS_IMP_LESS_OR_EQ, phi_action_lookup_member,
            is_label_operand_def]
QED

Theorem le_walk_round_origin[local]:
  wf_function original /\ fn_inst_wf original /\ first_block_no_preds original /\
  ssa_form original /\ all_reachable original /\ opaque_use_ok original /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts original) /\
  le_configured_context snapshot /\ le_configured_context ctx /\
  wf_function fn /\ fn_labels fn = fn_labels original /\ le_round_name_bound original fn su /\
  (!b j. MEM b fn.fn_blocks /\ MEM j b.bb_instructions ==>
         le_instruction_origin original b.bb_label j) ==>
  !b j. MEM b (FST (load_elim_one su ctx (cfg_analyze original)
                   (load_analyze snapshot original) original fn)).fn_blocks /\
        MEM j b.bb_instructions ==>
        le_instruction_origin original b.bb_label j
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `result = load_analyze snapshot original` >>
  qabbrev_tac `dst = FST (load_elim_one su ctx (cfg_analyze original) result original fn)` >>
  qabbrev_tac `collected = collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx (cfg_analyze original) result original fn` >>
  PairCases_on `collected` >>
  qpat_x_assum `Abbrev ((_,_,_) = collect_phi_actions _ _ _ _ _ _ _)`
    (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP le_round_blocks o SYM) >>
  qpat_assum `Abbrev (dst = FST _)`
    (fn th => PURE_REWRITE_TAC [SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >> strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >>
  `wf_function dst` by (simp[Abbr `dst`] >> metis_tac[le_round_preserves_wf_function]) >>
  `lookup_block b.bb_label dst.fn_blocks = SOME b /\
   lookup_block b.bb_label fn.fn_blocks = SOME bb` by
    (rpt conj_tac >> irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  drule_all_then strip_assume_tac le_round_current_label_lookup >>
  rename1 `lookup_block bb.bb_label original.fn_blocks = SOME orig` >>
  qabbrev_tac `lbl = b.bb_label` >>
  `lookup_block lbl original.fn_blocks = SOME orig` by fs[Abbr `lbl`] >>
  `MEM j (phis_for_block collected0 lbl) \/
   (?n. n < LENGTH bb.bb_instructions /\
        (j = EL n bb.bb_instructions \/
         ?k graph selected. k < LENGTH orig.bb_instructions /\ set selected SUBSET set collected0 /\
           j = load_elim_inst (ctx with lctx_dfg := graph) selected
                 (df_at NONE result lbl k) (EL n bb.bb_instructions)))` by
    (mp_tac (Q.INST [`actions` |-> `collected0`, `lbl` |-> `lbl`, `tb` |-> `b`,
       `g` |-> `cfg_analyze original`] le_round_member_coordinates) >>
     impl_tac >- (fs[Abbr `dst`] >> metis_tac[pairTheory.FST]) >> metis_tac[]) >>
  pop_assum strip_assume_tac
  >- (irule le_walk_new_phi >> simp[] >>
      qexistsl [`ctx`, `fn`, `MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)`,
                `snapshot`, `su`] >>
      fs[Abbr `result`] >> metis_tac[pairTheory.FST]) >>
  `MEM (EL n bb.bb_instructions) bb.bb_instructions` by metis_tac[EL_MEM] >>
  `bb.bb_label = lbl` by fs[] >>
  qpat_x_assum `!b j. _` (qspecl_then [`bb`, `EL n bb.bb_instructions`] mp_tac) >>
  asm_simp_tac bool_ss [] >> disch_then assume_tac >>
  qpat_x_assum `j = load_elim_inst _ _ _ _` SUBST_ALL_TAC >>
  simp[Abbr `result`] >>
  irule (SIMP_RULE (srw_ss ()) [] le_walk_body_inst) >>
  qpat_assum `le_instruction_origin original lbl (EL _ _)`
    (assume_tac o SIMP_RULE (srw_ss ()) []) >>
  fs[le_configured_context_def, SUBSET_DEF] >>
  metis_tac[le_action_name_nonretpc, pairTheory.FST]
QED

Theorem le_walk_round_retains[local]:
  le_configured_context ctx /\ MEM i (fn_insts fn) /\ ~le_memory_op i.inst_opcode ==>
  MEM i (fn_insts (FST (load_elim_one su ctx g result original fn)))
Proof
  simp[fn_insts_MEM] >> strip_tac >>
  Cases_on `collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx g result original fn` >> PairCases_on `r` >> drule le_round_blocks >>
  disch_then (fn blocks => qpat_assum `MEM bb fn.fn_blocks`
    (mp_tac o MATCH_MP LIST_REL_MEM_IMP o CONJ blocks)) >>
  disch_then (qx_choose_then `b` (strip_assume_tac o BETA_RULE)) >>
  qpat_assum `LIST_REL _ bb.bb_instructions _` (fn body =>
    qpat_assum `MEM i bb.bb_instructions` (mp_tac o MATCH_MP LIST_REL_MEM_IMP o CONJ body)) >>
  disch_then (qx_choose_then `j` (strip_assume_tac o BETA_RULE))
  >- metis_tac[MEM_APPEND] >>
  `load_elim_inst (ctx with lctx_dfg := graph) selected ll i = i` by
    (irule load_elim_inst_unchanged >>
     fs[le_configured_context_def, memory_config_def, transient_config_def,
        storage_config_def, dload_config_def, calldataload_config_def]) >>
  metis_tac[MEM_APPEND]
QED


Overload le_walk_stage[local] =
  ``\original fn su.
    (wf_function fn /\ fn_inst_wf fn /\ first_block_no_phi fn /\ ssa_form fn /\
     fn_labels fn = fn_labels original /\ cfg_analyze fn = cfg_analyze original /\
     le_round_name_bound original fn su) /\
    (!b j. MEM b fn.fn_blocks /\ MEM j b.bb_instructions ==>
           le_instruction_origin original b.bb_label j) /\
    (!i. MEM i (fn_insts original) /\ ~le_memory_op i.inst_opcode ==> MEM i (fn_insts fn))``

Theorem le_walk_stage_step[local]:
  (wf_function original /\ fn_inst_wf original /\ first_block_no_preds original /\
   ssa_form original /\ all_reachable original /\ opaque_use_ok original /\
   EVERY (inst_shape_ok_at ShapeO2) (fn_insts original) /\
   le_configured_context snapshot /\ le_configured_context ctx) /\
  le_walk_stage original fn su ==>
  le_walk_stage original
    (FST (load_elim_one su ctx (cfg_analyze original)
          (load_analyze snapshot original) original fn))
    (SND (load_elim_one su ctx (cfg_analyze original)
          (load_analyze snapshot original) original fn))
Proof
  BETA_TAC >> strip_tac >>
  conj_tac >- (match_mp_tac le_walk_round_geometry >> asm_simp_tac bool_ss []) >>
  conj_tac >- (match_mp_tac (BETA_RULE le_walk_round_origin) >> asm_simp_tac bool_ss []) >>
  rpt gen_tac >> strip_tac >>
  irule (BETA_RULE le_walk_round_retains) >> asm_simp_tac bool_ss [] >>
  metis_tac[]
QED

Theorem walk_load_elim_instructions:
  wf_function fn /\ fn_inst_wf fn /\ first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ssa_form fn /\ all_reachable fn /\ opaque_use_ok fn /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) ==>
  !dst. dst = FST (load_elim_function_supplied s fn) ==>
  (wf_function dst /\ fn_inst_wf dst /\ first_block_no_phi dst /\ ssa_form dst /\
   fn_labels dst = fn_labels fn /\ fn_cfg_edge dst = fn_cfg_edge fn /\
   fn_entry_label dst = fn_entry_label fn) /\
  (!b j. MEM b dst.fn_blocks /\ MEM j b.bb_instructions ==>
         le_instruction_origin fn b.bb_label j) /\
  (!i. MEM i (fn_insts fn) /\ ~le_memory_op i.inst_opcode ==> MEM i (fn_insts dst))
Proof
  strip_tac >>
  `le_round_name_bound fn fn s` by
    fs[le_round_name_bound_def, GSYM le_fn_ir_vars_eq, ir_supply_covers_fn_def,
       list_subset_def, SUBSET_DEF, EVERY_MEM] >>
  `le_walk_stage fn (FST (load_elim_function_supplied s fn))
                   (SND (load_elim_function_supplied s fn))` by
    (PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, UNCURRY] >> BETA_TAC >>
     ntac 5 (match_mp_tac (BETA_RULE le_walk_stage_step) >>
       conj_tac >- (asm_simp_tac (srw_ss ()) [le_configured_context_def, mk_load_context_def,
         config_addr_space_def, memory_config_def, transient_config_def, storage_config_def,
         dload_config_def, calldataload_config_def])) >>
     asm_simp_tac bool_ss [] >> metis_tac[]) >>
  strip_tac >> strip_tac >>
  qpat_x_assum `dst = FST _` (SUBST_ALL_TAC o SYM) >>
  `fn_cfg_edge dst = fn_cfg_edge fn` by
    (simp[FUN_EQ_THM] >> metis_tac[fn_cfg_edge_cfg_analyze]) >>
  `fn_entry_label dst = fn_entry_label fn` by
    (Cases_on `dst.fn_blocks` >> Cases_on `fn.fn_blocks` >>
     gvs[fn_labels_def, fn_entry_label_def, entry_block_def]) >>
  asm_simp_tac bool_ss []
QED

Theorem le_retpc_var_reflect:
  (!i. MEM i (fn_insts dst) ==>
    MEM i (fn_insts fn) \/
    (MEM i.inst_opcode [PHI; ASSIGN; NOP] /\
     !v. retpc_var fn v ==> ~MEM v i.inst_outputs /\ ~MEM (Var v) i.inst_operands)) ==>
  !v. retpc_var dst v ==> retpc_var fn v
Proof
  strip_tac >>
  `!origin g v. copy_phi_var origin g v ==>
      origin = RETPC_PARAM /\ g = dst ==> retpc_var fn v` suffices_by
    (simp[retpc_var_def] >> metis_tac[]) >>
  ho_match_mp_tac copy_phi_var_ind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac >> gvs[] >>
  `MEM inst (fn_insts fn)` by
    (qpat_assum `!i. MEM i (fn_insts dst) ==> _`
       (qspec_then `inst` (fn th => qpat_assum `MEM inst (fn_insts dst)` (mp_tac o MATCH_MP th))) >>
     disch_then (DISJ_CASES_THEN strip_assume_tac) >> fs[] >>
     qpat_assum `!v. retpc_var fn v ==> ~MEM v inst.inst_outputs /\ ~MEM (Var v) inst.inst_operands`
       (fn th => first_assum (strip_assume_tac o MATCH_MP th)) >> gvs[] >> metis_tac[listTheory.MEM]) >>
  fs[retpc_var_def]
  >- (irule copy_phi_var_seed >> qexists_tac `inst` >> simp[])
  >- (irule copy_phi_var_assign >> metis_tac[])
  >- (irule copy_phi_var_phi >> metis_tac[])
QED
