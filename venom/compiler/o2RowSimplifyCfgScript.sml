Theory o2RowSimplifyCfg
Ancestors
  o2PassContract o1PassContract venomPassDispatcher venomWf venomWfProps
  venomInst callLayoutDefs simplifyCfgDefs simplifyCfgParamPrefix simplifyCfgLiteralParamPrefix
  cfgTransform cfgTransformProps o1MakeSsaRows list simplifyCfgInvariant simplifyCfgShape irSupplyFreshProps irSupply
  o1ContractSimplifyCfg simplifyCfgOpaque simplifyCfgStruct simplifyCfgGraphShape venomExecProofs rich_list pair

Theorem o2_simplify_cfg_canonical_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_SimplifyCFG) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ canonical_param_prefix f ==>
    canonical_param_prefix out.fpo_function
Proof
  rpt strip_tac >> drule simplify_cfg_pass_step_function >> strip_tac >>
  simp[] >> irule simplify_cfg_fn_canonical_prefix >> fs[o1_fn_shape_at_def]
QED

Triviality parameter_pseudo:
  is_param_opcode op ==> is_pseudo op
Proof
  simp[is_param_opcode_iff] >> rpt strip_tac >> gvs[is_pseudo_def]
QED

Theorem o2_simplify_cfg_pseudos_prefix:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_SimplifyCFG) unit s f out /\
    fn_pseudos_prefix f /\ o1_fn_shape_at ShapeO2 unit.cu_context f /\
    EVERY (\bb. no_param_insts bb.bb_instructions) (TL f.fn_blocks) ==>
    fn_pseudos_prefix out.fpo_function
Proof
  rpt strip_tac >> drule simplify_cfg_pass_step_function >> strip_tac >> gvs[] >>
  fs[o1_fn_shape_at_def] >>
  Cases_on `f.fn_blocks` >> gvs[wf_function_def, fn_has_entry_def] >>
  rename1 `f.fn_blocks = b0::rest` >>
  `pseudos_prefix b0` by fs[fn_pseudos_prefix_def] >>
  qpat_x_assum `pseudos_prefix b0`
    (strip_assume_tac o REWRITE_RULE [pseudos_prefix_split]) >>
  `EVERY (\i. is_param_opcode i.inst_opcode) ps` by
    (gvs[first_block_no_phi_def, EVERY_APPEND, EVERY_MEM] >>
     metis_tac[is_pseudo_not_param]) >>
  `no_param_insts rs` by
    (fs[no_param_insts_def, EVERY_MEM] >>
     metis_tac[parameter_pseudo]) >>
  `~MEM b0.bb_label (MAP (\bb. bb.bb_label) rest)` by fs[fn_labels_def] >>
  qspecl_then [`LENGTH f.fn_blocks`, `f`] mp_tac
    (MATCH_MP (Q.INST [`entry` |-> `(b0:basic_block).bb_label`, `params` |-> `ps`] simplify_cfg_iter_literal_param_prefix)
       (ASSUME ``EVERY (\i. is_param_opcode i.inst_opcode) ps``)) >>
  simp[GSYM simplify_cfg_fn_with_labels_def, GSYM simplify_cfg_fn_def] >>
  impl_tac
  >- (simp[wf_function_def, fn_has_entry_def, no_phis_def, first_block_no_phi_def] >>
      qpat_x_assum `first_block_no_phi f` mp_tac >>
      simp[first_block_no_phi_def, EVERY_MEM, MEM_MAP] >> rpt strip_tac >> gvs[MEM_MAP] >>
      `bb.bb_label <> b0.bb_label` by metis_tac[] >> simp[] >>
      fs[EVERY_MEM]) >>
  simp[wf_function_def, fn_pseudos_prefix_def, EVERY_MEM] >>
  rpt strip_tac >>
  Cases_on `bb.bb_label = b0.bb_label`
  >- (first_x_assum (qspec_then `bb` mp_tac) >> simp[] >> strip_tac >>
      simp[pseudos_prefix_split] >> qexistsl_tac [`ps`, `body'`] >>
      gs[no_param_insts_def, no_phis_def, EVERY_APPEND, EVERY_MEM] >>
      metis_tac[is_pseudo_not_param, MEM_APPEND]) >>
  irule pseudos_prefix_no_params >>
  fs[no_param_insts_def] >>
  qpat_x_assum `!b. _ ==> (?xs. b.bb_instructions = _ /\ _) /\ _`
    (qspec_then `bb` mp_tac) >> simp[] >> metis_tac[]
QED

Triviality inst_vars_monotone:
  (!v. MEM v j.inst_outputs ==> MEM v i.inst_outputs) /\
  (!v. MEM (Var v) j.inst_operands ==> MEM (Var v) i.inst_operands) /\
  EVERY P (inst_ir_vars i) ==> EVERY P (inst_ir_vars j)
Proof
  simp[inst_ir_vars_def, inst_uses_def, EVERY_MEM, MEM_operand_vars_eq_Var,
       MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM] >> metis_tac[]
QED

Triviality scfg_canon_vars:
  EVERY P (inst_ir_vars i) ==> EVERY P (inst_ir_vars (canon_jnz_inst i))
Proof
  strip_tac >> Cases_on `canon_jnz_inst i = i` >> simp[] >>
  drule canon_jnz_inst_changed >> strip_tac >>
  fs[inst_ir_vars_def, inst_uses_def, EVERY_MEM, MEM_operand_vars_eq_Var,
     MEM_APPEND] >> metis_tac[]
QED

Triviality scfg_relabel_vars:
  EVERY P (inst_ir_vars i) ==> EVERY P (inst_ir_vars (subst_block_labels_inst lm i))
Proof
  strip_tac >> Cases_on `is_block_label_opcode i.inst_opcode` >>
  simp[subst_block_labels_inst_def] >>
  irule inst_vars_monotone >> qexists_tac `i` >>
  simp[subst_label_map_inst_def, MEM_MAP] >>
  rpt strip_tac >> metis_tac[GEN_ALL subst_label_map_op_var_iff]
QED

Triviality simplify_cfg_fn_var_property:
  EVERY P (fn_ir_vars f) ==> EVERY P (fn_ir_vars (simplify_cfg_fn f))
Proof
  simp[fn_ir_vars_def, blocks_ir_vars_flat, GSYM fn_insts_def, EVERY_FLAT,
       EVERY_MAP, combinTheory.o_DEF] >>
  strip_tac >> simp[simplify_cfg_fn_def] >>
  irule simplify_cfg_fn_with_labels_every >> simp[scfg_canon_vars, scfg_relabel_vars] >>
  rpt conj_tac >> rpt strip_tac >> irule inst_vars_monotone >>
  qexists_tac `i` >> simp[] >>
  simp[subst_label_inst_def, MEM_MAP, subst_label_op_var, update_phi_bypass_outputs] >>
  rpt strip_tac >>
  FIRST (map (fn th => drule_then ACCEPT_TAC (GEN_ALL th))
    [fix_phi_inst_var_subset, fix_phi_inst_outputs_subset, update_phi_bypass_var_subset])
QED

Theorem o2_simplify_cfg_no_alloca_names:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_SimplifyCFG) unit s f out /\
    EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars f) ==>
    EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars out.fpo_function)
Proof
  rpt strip_tac >> drule simplify_cfg_pass_step_function >> strip_tac >>
  metis_tac[simplify_cfg_fn_var_property]
QED

Overload block_params_only_at[local] = ``
  \entry b. b.bb_label <> entry ==> no_param_insts b.bb_instructions``

Overload params_only_at[local] = ``
  \entry f. wf_function f /\ first_block_no_preds f /\
    (HD f.fn_blocks).bb_label = entry /\
    EVERY (block_params_only_at entry) f.fn_blocks``

Triviality scfg_param_succ_phis:
  !succs bs. EVERY (block_params_only_at e) bs ==>
    EVERY (block_params_only_at e) (update_succ_phi_labels a b bs succs)
Proof
  simp[update_succ_phi_labels_def] >> Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >>
  Cases_on `lookup_block h bs` >> simp[] >>
  irule replace_block_every >> simp[] >>
  simp[no_param_insts_def, EVERY_MAP, EVERY_MEM, subst_label_inst_def, COND_RAND, COND_RATOR] >>
  fs[EVERY_MEM, no_param_insts_def] >> metis_tac[lookup_block_member_label]
QED

Triviality scfg_param_merge:
  params_only_at e f /\
  lookup_block lbl f.fn_blocks = SOME a /\
  lookup_block next f.fn_blocks = SOME b /\ can_merge_blocks f a b ==>
  params_only_at e (f with fn_blocks := update_succ_phi_labels next lbl
    (replace_block lbl (merge_blocks a b) (remove_block next f.fn_blocks))
    (bb_succs (merge_blocks a b)))
Proof
  simp[] >> strip_tac >>
  `a.bb_label = lbl /\ b.bb_label = next /\
   MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `f.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  `b.bb_label <> e` by metis_tac[can_merge_blocks_not_entry] >>
  `a.bb_instructions <> []` by
    metis_tac[wf_function_bb_well_formed, bb_well_formed_def] >>
  rpt conj_tac
  >- metis_tac[chain_merge_wf]
  >- metis_tac[chain_merge_first_block_no_preds]
  >- (qpat_x_assum `a.bb_label = lbl` (SUBST_ALL_TAC o SYM) >>
      qpat_x_assum `b.bb_label = next` (SUBST_ALL_TAC o SYM) >>
      drule_all simplifyCfgStructTheory.chain_merge_entry_label >> simp[]) >>
  irule scfg_param_succ_phis >> irule replace_block_every >>
  conj_tac
  >- (simp[merge_blocks_def, no_param_insts_def, EVERY_APPEND] >>
      fs[EVERY_MEM, no_param_insts_def] >> rpt strip_tac >>
      metis_tac[MEM_FRONT_NOT_NIL]) >>
  irule remove_block_every >> simp[]
QED

Triviality scfg_bypass_terminator_no_param:
  is_terminator i.inst_opcode ==>
  ~is_param_opcode (canon_jnz_inst (subst_label_inst a b i)).inst_opcode
Proof
  strip_tac >> irule (GEN_ALL terminator_no_param) >>
  simp[canon_jnz_inst_shape, subst_label_inst_def]
QED

Triviality scfg_param_bypass:
  params_only_at e f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') ==> params_only_at e g
Proof
  simp[] >> strip_tac >>
  `f.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  rpt conj_tac
  >- metis_tac[do_merge_jump_wf]
  >- metis_tac[do_merge_jump_first_block_no_preds]
  >- metis_tac[simplifyCfgGraphShapeTheory.do_merge_jump_entry_label] >>
  fs[do_merge_jump_def, AllCaseEqs()] >>
  drule lookup_block_member_label >>
  qpat_assum `lookup_block a.bb_label _ = _`
    (strip_assume_tac o MATCH_MP lookup_block_member_label) >>
  rpt strip_tac >> gvs[] >>
  irule replace_block_every >> reverse conj_tac
  >- (irule replace_block_every >> conj_tac
      >- (simp[no_param_insts_def, EVERY_MEM, MEM_MAP, update_phi_bypass_opcode] >>
          rpt strip_tac >> gvs[EVERY_MEM, no_param_insts_def, update_phi_bypass_opcode] >> metis_tac[]) >>
      irule remove_block_every >> simp[]) >>
  Cases_on `target.bb_label = a.bb_label` >>
  gvs[no_param_insts_def, EVERY_MAP, update_phi_bypass_opcode, combinTheory.o_DEF] >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM i a.bb_instructions` >>
  Cases_on `is_terminator i.inst_opcode` >>
  gvs[EVERY_MEM] >> metis_tac[GEN_ALL scfg_bypass_terminator_no_param]
QED

Triviality scfg_param_clean:
  params_only_at e f ==> params_only_at e (fix_all_phis (remove_unreachable_blocks f))
Proof
  simp[] >> strip_tac >>
  `f.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  drule simplifyCfgGraphShapeTheory.remove_unreachable_blocks_head >> strip_tac >>
  rpt conj_tac
  >- metis_tac[fix_all_phis_wf, remove_unreachable_blocks_wf]
  >- metis_tac[remove_unreachable_blocks_first_block_no_preds,
               fix_all_phis_first_block_no_preds, remove_unreachable_blocks_wf]
  >- simp[fix_all_phis_def, MAP_HD, fix_phis_in_block_def] >>
  qpat_x_assum `EVERY _ f.fn_blocks` mp_tac >>
  Cases_on `fn_entry_label f` >>
  simp[remove_unreachable_blocks_def, fix_all_phis_def, EVERY_MEM, MEM_MAP,
       MEM_FILTER, PULL_EXISTS, fix_phis_in_block_def] >>
  simp[no_param_insts_def, EVERY_APPEND, EVERY_MEM, MEM_FILTER, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs[is_param_opcode_iff] >> metis_tac[GEN_ALL (Q.INST [`P` |-> `\op. ~is_param_opcode op`] fix_phi_inst_opcode_property
    |> BETA_RULE |> SIMP_RULE (srw_ss()) [is_param_opcode_iff])]
QED

Triviality scfg_param_round:
  params_only_at e f ==> params_only_at e (simplify_cfg_round f)
Proof
  strip_tac >>
  namedCases_on `fn_entry_label f` ["", "entry_label"]
  >- simp[simplify_cfg_round_def, simplify_cfg_round_with_labels_def] >>
  qabbrev_tac `cleaned = fix_all_phis (remove_unreachable_blocks f)` >>
  `params_only_at e cleaned` by (simp[Abbr `cleaned`] >> irule scfg_param_clean >> simp[]) >>
  namedCases_on `collapse_dfs cleaned [] [] entry_label` ["merged labels seen"] >>
  `params_only_at e merged` by
    (mp_tac (Q.INST [`Q` |-> `params_only_at e`] collapse_dfs_preserves_predicate) >>
     impl_tac >- (rpt conj_tac >> rpt gen_tac >> strip_tac >>
       metis_tac[scfg_param_bypass, scfg_param_merge]) >>
     disch_then (qspecl_then [`cleaned`, `[]`, `[]`, `entry_label`] mp_tac) >> simp[]) >>
  `!l. MEM l (fn_labels merged) ==> ~MEM l (MAP FST labels)` by
    (match_mp_tac (GEN_ALL collapse_dfs_sources_absent) >>
     goal_assum (drule_at Any) >> fs[wf_function_def]) >>
  simp[simplify_cfg_round_def, simplify_cfg_round_with_labels_def] >>
  qpat_assum `Abbrev (cleaned = _)`
    (fn th => REWRITE_TAC[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp[] >> irule scfg_param_clean >>
  Cases_on `labels = []` >> gvs[] >>
  `merged.fn_blocks <> [] /\ fn_succs_closed merged` by
    fs[wf_function_def, fn_has_entry_def] >>
  rpt conj_tac
  >- metis_tac[subst_block_labels_fn_first_block_no_preds]
  >- (simp[GSYM subst_block_labels_fn_def] >> metis_tac[subst_block_labels_fn_wf])
  >- simp[subst_block_labels_fn_def, MAP_HD, subst_block_labels_block_def] >>
  simp[subst_block_labels_fn_def, EVERY_MAP, combinTheory.o_DEF, EVERY_MEM] >>
  rpt strip_tac >> fs[subst_block_labels_block_def, no_param_insts_def, EVERY_MEM, MEM_MAP,
                      subst_block_labels_inst_shape, PULL_EXISTS] >>
  rpt strip_tac >> gvs[subst_block_labels_inst_shape] >> metis_tac[]
QED

Triviality scfg_param_iter:
  !n f. params_only_at e f ==> params_only_at e (simplify_cfg_iter n f)
Proof
  Induct >> simp[simplify_cfg_iter_def, simplify_cfg_iter_with_labels_def] >>
  rpt gen_tac >> strip_tac >>
  namedCases_on `simplify_cfg_round_with_labels f` ["g labels"] >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  `params_only_at e g` by metis_tac[scfg_param_round, simplify_cfg_round_def, FST] >>
  first_x_assum (qspec_then `g` mp_tac) >>
  Cases_on `simplify_cfg_iter_with_labels n g` >> simp[simplify_cfg_iter_def]
QED

Theorem o2_simplify_cfg_no_late_params:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_SimplifyCFG) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\
    EVERY (\b. no_param_insts b.bb_instructions) (TL f.fn_blocks) ==>
    EVERY (\b. no_param_insts b.bb_instructions) (TL out.fpo_function.fn_blocks)
Proof
  rpt strip_tac >> drule simplify_cfg_pass_step_function >> strip_tac >> gvs[] >>
  `wf_function f /\ first_block_no_preds f` by fs[o1_fn_shape_at_def] >>
  `params_only_at (HD f.fn_blocks).bb_label f` by
    (Cases_on `f.fn_blocks` >>
     gvs[wf_function_def, fn_has_entry_def, fn_labels_def, EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  mp_tac (Q.INST [`e` |-> `(HD f.fn_blocks).bb_label`]
    (Q.SPECL [`LENGTH f.fn_blocks`, `f`] scfg_param_iter)) >>
  simp[GSYM simplify_cfg_fn_def, simplify_cfg_iter_def, GSYM simplify_cfg_fn_with_labels_def] >>
  strip_tac >> qabbrev_tac `g = simplify_cfg_fn f` >>
  Cases_on `g.fn_blocks` >>
  gvs[wf_function_def, fn_labels_def, EVERY_MEM, MEM_MAP] >> metis_tac[]
QED
