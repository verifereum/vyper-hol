(* SimplifyCFG preserves the literal parameter instructions in the entry prefix. *)
Theory simplifyCfgParamPrefix
Ancestors
  callLayoutDefs cfgTransform venomWf venomInst list rich_list
  simplifyCfgDefs simplifyCfgInvariant simplifyCfgStruct simplifyCfgShape
  simplifyCfgGraphShape o1ContractSimplifyCfgSrcStatic o1PassContract unitLabelMapIdentity
  o1ComposeSupport o1ContractSimplifyCfg
  venomCompilerWf venomPipelineRunner venomPassSchedule irSupply

(* The same prefix is tracked by entry label throughout merging and cleanup. *)
val block_prefix = ``\entry params bb.
  (?body. bb.bb_instructions =
      (if bb.bb_label = entry then params else []) ++ body /\
    no_param_insts body) /\
  (bb.bb_label = entry ==> no_phis bb)``;

val function_prefix = ``\entry params f.
  wf_function f /\ first_block_no_preds f /\
  (HD f.fn_blocks).bb_label = entry /\
  EVERY (^block_prefix entry params) f.fn_blocks``;

Theorem terminator_no_param[local]:
  is_terminator op ==> ~is_param_opcode op
Proof
  Cases_on `op` >> simp[is_terminator_def, is_param_opcode_def]
QED

Theorem block_prefix_map[local]:
  ^block_prefix entry params bb /\
  EVERY (\i. is_param_opcode i.inst_opcode) params /\
  (!i. is_param_opcode i.inst_opcode ==> edit i = i) /\
  (!i. ~is_param_opcode i.inst_opcode ==>
       ~is_param_opcode (edit i).inst_opcode) /\
  (!i. i.inst_opcode <> PHI ==> (edit i).inst_opcode <> PHI) ==>
  ^block_prefix entry params
    (bb with bb_instructions := MAP edit bb.bb_instructions)
Proof
  simp[no_phis_def, no_param_insts_def] >> strip_tac >>
  rename1 `bb.bb_instructions = _ ++ suffix` >>
  `MAP edit params = params` by
    (irule unitLabelMapIdentityTheory.MAP_eq_self >> fs[EVERY_MEM]) >>
  conj_tac
  >- (qexists_tac `MAP edit suffix` >>
      Cases_on `bb.bb_label = entry` >> simp[MAP_APPEND, EVERY_MAP] >>
      fs[EVERY_MEM]) >>
  fs[EVERY_MAP, EVERY_MEM] >> metis_tac[]
QED

Theorem block_prefix_merge[local]:
  ^block_prefix entry params a /\ ^block_prefix entry params b /\
  b.bb_label <> entry /\ bb_well_formed a /\ no_phis b /\
  EVERY (\i. is_param_opcode i.inst_opcode) params ==>
  ^block_prefix entry params (merge_blocks a b)
Proof
  strip_tac >>
  qpat_x_assum `^block_prefix entry params a` mp_tac >>
  qpat_x_assum `^block_prefix entry params b` mp_tac >>
  simp[] >> rpt strip_tac >>
  qabbrev_tac `pre = if a.bb_label = entry then params else []` >>
  rename1 `a.bb_instructions = pre ++ suffix` >>
  `suffix <> []` by
    (strip_tac >>
     `a.bb_instructions <> [] /\
      is_terminator (LAST a.bb_instructions).inst_opcode` by
       fs[bb_well_formed_def] >>
     `EVERY (\i. is_param_opcode i.inst_opcode) pre` by
       (simp[Abbr `pre`] >> CASE_TAC >> simp[]) >>
     `is_param_opcode (LAST a.bb_instructions).inst_opcode` by
       (fs[EVERY_MEM] >> metis_tac[LAST_MEM]) >>
     metis_tac[terminator_no_param]) >>
  `FRONT a.bb_instructions = pre ++ FRONT suffix` by
    simp[FRONT_APPEND_NOT_NIL] >>
  `!i. MEM i pre \/ MEM i (FRONT suffix) ==> MEM i a.bb_instructions` by
    (simp[MEM_APPEND] >> metis_tac[MEM_FRONT_NOT_NIL]) >>
  simp[merge_blocks_def] >>
  fs[no_param_insts_def, no_phis_def, EVERY_MEM, MEM_APPEND]
  >- (rpt strip_tac >> metis_tac[MEM_FRONT_NOT_NIL]) >>
  rpt strip_tac >> fs[merge_blocks_def] >> metis_tac[]
QED

Theorem fix_all_phis_prefix[local]:
  EVERY (^block_prefix entry params) f.fn_blocks ==>
  EVERY (^block_prefix entry params) (fix_all_phis f).fn_blocks
Proof
  simp[fix_all_phis_def, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  strip_tac >> gen_tac >> disch_tac >>
  rename1 `MEM bb f.fn_blocks` >>
  first_x_assum drule >>
  Cases_on `bb.bb_label = entry` >> simp[]
  >- metis_tac[fix_phis_in_block_no_phi_identity] >>
  qabbrev_tac `fixed = fix_phis_in_block (pred_labels f bb.bb_label) bb` >>
  `fixed.bb_label = bb.bb_label` by simp[Abbr `fixed`, fix_phis_in_block_def] >>
  simp[no_param_insts_def] >> strip_tac >> unabbrev_all_tac >>
  irule fix_phis_in_block_every >> simp[] >>
  rpt gen_tac >> disch_tac >>
  irule (Q.INST [`P` |-> `\op. ~is_param_opcode op`] fix_phi_inst_opcode_property |> BETA_RULE) >>
  gvs[is_param_opcode_def]
QED

Theorem remove_unreachable_prefix[local]:
  EVERY (^block_prefix entry params) f.fn_blocks ==>
  EVERY (^block_prefix entry params) (remove_unreachable_blocks f).fn_blocks
Proof
  Cases_on `fn_entry_label f` >>
  simp[remove_unreachable_blocks_def, EVERY_MEM, MEM_FILTER]
QED

Theorem subst_block_labels_prefix[local]:
  EVERY (\i. is_param_opcode i.inst_opcode) params /\
  EVERY (^block_prefix entry params) f.fn_blocks ==>
  EVERY (^block_prefix entry params) (subst_block_labels_fn lm f).fn_blocks
Proof
  simp[subst_block_labels_fn_def, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  strip_tac >> gen_tac >> disch_tac >>
  rename1 `MEM bb f.fn_blocks` >>
  `^block_prefix entry params
     (bb with bb_instructions := MAP (subst_block_labels_inst lm) bb.bb_instructions)`
    suffices_by simp[subst_block_labels_block_def] >>
  `^block_prefix entry params bb` by (first_x_assum drule >> simp[] >> metis_tac[]) >>
  `!i. (subst_block_labels_inst lm i).inst_opcode = i.inst_opcode` by
    (gen_tac >> simp[subst_block_labels_inst_def] >>
     CASE_TAC >> simp[subst_label_map_inst_def]) >>
  BETA_TAC >> irule (BETA_RULE block_prefix_map) >> fs[EVERY_MEM] >>
  rpt gen_tac >> strip_tac >> Cases_on `i.inst_opcode` >>
  gvs[is_param_opcode_def, subst_block_labels_inst_def, is_block_label_opcode_def,
      is_terminator_def]
QED

Theorem update_succ_param_prefix[local]:
  EVERY (\i. is_param_opcode i.inst_opcode) params ==>
  !succs bbs. EVERY (^block_prefix entry params) bbs ==>
    EVERY (^block_prefix entry params) (update_succ_phi_labels old new bbs succs)
Proof
  simp[update_succ_phi_labels_def] >> strip_tac >>
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum irule >>
  Cases_on `lookup_block h bbs` >> simp[] >>
  rename1 `lookup_block h bbs = SOME bb` >>
  irule replace_block_every >>
  `MEM bb bbs` by metis_tac[lookup_block_member_label] >>
  `^block_prefix entry params bb` by fs[EVERY_MEM] >>
  simp[] >> irule (SIMP_RULE (srw_ss()) [] block_prefix_map) >> fs[] >>
  rpt conj_tac >> gen_tac >> Cases_on `i.inst_opcode = PHI` >>
  simp[subst_label_inst_def, is_param_opcode_def]
QED

val bypass_terminator = ``\old new i.
  if ~is_terminator i.inst_opcode then i
  else canon_jnz_inst (subst_label_inst old new i)``;

Theorem bypass_block_prefix[local]:
  EVERY (\i. is_param_opcode i.inst_opcode) params /\
  ^block_prefix entry params bb ==>
  ^block_prefix entry params
    (bb with bb_instructions := MAP (^bypass_terminator old new) bb.bb_instructions)
Proof
  strip_tac >> irule block_prefix_map >> simp[] >>
  rpt conj_tac >> gen_tac >> Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  `is_terminator (subst_label_inst old new i).inst_opcode` by
    simp[subst_label_inst_def] >>
  `is_terminator (canon_jnz_inst (subst_label_inst old new i)).inst_opcode` by
    simp[canon_jnz_inst_shape] >>
  `!op. is_terminator op ==> op <> PHI` by
    (Cases >> simp[is_terminator_def]) >>
  metis_tac[terminator_no_param]
QED

Theorem bypass_phi_prefix[local]:
  EVERY (\i. is_param_opcode i.inst_opcode) params /\
  ^block_prefix entry params bb ==>
  ^block_prefix entry params
    (bb with bb_instructions := MAP (update_phi_bypass old new) bb.bb_instructions)
Proof
  strip_tac >> irule block_prefix_map >> simp[update_phi_bypass_opcode] >>
  gen_tac >> Cases_on `i.inst_opcode = PHI` >>
  simp[update_phi_bypass_def, is_param_opcode_def]
QED

Theorem chain_merge_prefix[local]:
  EVERY (\i. is_param_opcode i.inst_opcode) params /\
  ^function_prefix entry params f /\
  lookup_block lbl f.fn_blocks = SOME a /\
  lookup_block next f.fn_blocks = SOME b /\ can_merge_blocks f a b ==>
  ^function_prefix entry params
    (f with fn_blocks := update_succ_phi_labels next lbl
      (replace_block lbl (merge_blocks a b) (remove_block next f.fn_blocks))
      (bb_succs (merge_blocks a b)))
Proof
  simp[] >> strip_tac >>
  `a.bb_label = lbl /\ b.bb_label = next /\
   MEM a f.fn_blocks /\ MEM b f.fn_blocks` by
    metis_tac[lookup_block_member_label] >>
  `f.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  `b.bb_label <> entry` by
    metis_tac[can_merge_blocks_not_entry] >>
  `bb_well_formed a /\ no_phis b` by
    fs[wf_function_def, can_merge_blocks_def] >>
  rpt conj_tac
  >- metis_tac[chain_merge_wf]
  >- metis_tac[chain_merge_first_block_no_preds]
  >- (qpat_x_assum `a.bb_label = lbl` (SUBST_ALL_TAC o SYM) >>
      qpat_x_assum `b.bb_label = next` (SUBST_ALL_TAC o SYM) >>
      drule_all simplifyCfgStructTheory.chain_merge_entry_label >> simp[]) >>
  irule (BETA_RULE update_succ_param_prefix) >> simp[] >>
  irule replace_block_every >> conj_tac
  >- (BETA_TAC >> irule (BETA_RULE block_prefix_merge) >> fs[EVERY_MEM]) >>
  irule remove_block_every >> simp[]
QED

Theorem bypass_jump_prefix[local]:
  EVERY (\i. is_param_opcode i.inst_opcode) params /\
  ^function_prefix entry params f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') ==>
  ^function_prefix entry params g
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
      >- (BETA_TAC >> irule (BETA_RULE bypass_phi_prefix) >> fs[EVERY_MEM]) >>
      irule remove_block_every >> simp[]) >>
  qabbrev_tac `a' = a with bb_instructions :=
    MAP (^bypass_terminator b.bb_label target.bb_label) a.bb_instructions` >>
  `^block_prefix (HD f.fn_blocks).bb_label params a'` by
    (qunabbrev_tac `a'` >> BETA_TAC >> irule (BETA_RULE bypass_block_prefix) >>
     fs[EVERY_MEM]) >>
  Cases_on `target.bb_label = a.bb_label`
  >- (`^block_prefix (HD f.fn_blocks).bb_label params
        (a' with bb_instructions :=
          MAP (update_phi_bypass a.bb_label b.bb_label) a'.bb_instructions)`
        suffices_by simp[Abbr `a'`] >>
      BETA_TAC >> irule (BETA_RULE bypass_phi_prefix) >> fs[]) >>
  qpat_x_assum `^block_prefix (HD f.fn_blocks).bb_label params a'` mp_tac >>
  simp[Abbr `a'`]
QED

Theorem collapse_prefix[local]:
  EVERY (\i. is_param_opcode i.inst_opcode) params /\
  ^function_prefix entry params f ==>
  ^function_prefix entry params (FST (collapse_dfs f lm visited blk))
Proof
  strip_tac >>
  mp_tac (Q.INST [`Q` |-> `^function_prefix entry params`]
    collapse_dfs_preserves_predicate) >>
  impl_tac
  >- (conj_tac >> rpt gen_tac >> strip_tac
      >- (irule bypass_jump_prefix >> simp[] >> metis_tac[]) >>
      irule chain_merge_prefix >> simp[] >> metis_tac[]) >>
  disch_then (qspecl_then [`f`, `lm`, `visited`, `blk`] mp_tac) >> simp[]
QED

Theorem cleanup_prefix[local]:
  ^function_prefix entry params f ==>
  ^function_prefix entry params (fix_all_phis (remove_unreachable_blocks f))
Proof
  simp[] >> strip_tac >>
  `f.fn_blocks <> []` by fs[wf_function_def, fn_has_entry_def] >>
  drule simplifyCfgGraphShapeTheory.remove_unreachable_blocks_head >>
  strip_tac >>
  conj_tac >- metis_tac[fix_all_phis_wf, remove_unreachable_blocks_wf] >>
  conj_tac
  >- metis_tac[remove_unreachable_blocks_first_block_no_preds,
                fix_all_phis_first_block_no_preds, remove_unreachable_blocks_wf] >>
  conj_tac
  >- simp[fix_all_phis_def, MAP_HD, fix_phis_in_block_def] >>
  irule (BETA_RULE fix_all_phis_prefix) >> irule (BETA_RULE remove_unreachable_prefix) >> simp[]
QED

Theorem round_prefix[local]:
  EVERY (\i. is_param_opcode i.inst_opcode) params /\
  ^function_prefix entry params f ==>
  ^function_prefix entry params (simplify_cfg_round f)
Proof
  strip_tac >>
  Cases_on `fn_entry_label f`
  >- fs[simplify_cfg_round_def, simplify_cfg_round_with_labels_def] >>
  qabbrev_tac `cleaned = fix_all_phis (remove_unreachable_blocks f)` >>
  `^function_prefix entry params cleaned` by
    (unabbrev_all_tac >> irule cleanup_prefix >> simp[]) >>
  namedCases_on `collapse_dfs cleaned [] [] x` ["merged labels seen"] >>
  `^function_prefix entry params merged` by
    (mp_tac (Q.INST [`f` |-> `cleaned`, `blk` |-> `x`, `lm` |-> `[]`,
       `visited` |-> `[]`] collapse_prefix) >> fs[]) >>
  `!l. MEM l (fn_labels merged) ==> ~MEM l (MAP FST labels)` by
    (match_mp_tac (GEN_ALL collapse_dfs_sources_absent) >>
     goal_assum (drule_at Any) >> fs[wf_function_def]) >>
  qunabbrev_tac `cleaned` >>
  simp[simplify_cfg_round_def, simplify_cfg_round_with_labels_def] >>
  irule (BETA_RULE cleanup_prefix) >>
  Cases_on `labels = []` >> fs[] >>
  `merged.fn_blocks <> [] /\ fn_succs_closed merged` by
    fs[wf_function_def, fn_has_entry_def] >>
  conj_tac >- metis_tac[subst_block_labels_fn_first_block_no_preds] >>
  conj_tac
  >- metis_tac[subst_block_labels_fn_wf] >>
  conj_tac
  >- simp[subst_block_labels_fn_def, MAP_HD, subst_block_labels_block_def] >>
  irule (BETA_RULE subst_block_labels_prefix) >> simp[]
QED

Theorem iter_prefix[local]:
  EVERY (\i. is_param_opcode i.inst_opcode) params ==>
  !n f. ^function_prefix entry params f ==>
    ^function_prefix entry params (FST (simplify_cfg_iter_with_labels n f))
Proof
  strip_tac >> Induct >> simp[simplify_cfg_iter_with_labels_def] >>
  rpt gen_tac >> disch_tac >>
  namedCases_on `simplify_cfg_round_with_labels f` ["g labels"] >>
  Cases_on `g.fn_blocks = f.fn_blocks` >>
  simp[simplify_cfg_iter_with_labels_def] >>
  `^function_prefix entry params g` by
    (mp_tac (Q.INST [`f` |-> `f`, `entry` |-> `entry`,
       `params` |-> `params`] round_prefix) >> fs[simplify_cfg_round_def]) >>
  first_x_assum drule >>
  Cases_on `simplify_cfg_iter_with_labels n g` >>
  simp[simplify_cfg_iter_with_labels_def]
QED

Theorem param_insts_are_params[local]:
  !xs k. param_insts_from k xs ==> EVERY (\i. is_param_opcode i.inst_opcode) xs
Proof
  Induct >> simp[param_insts_from_def, param_inst_at_def] >> metis_tac[]
QED

Theorem block_prefix_tail[local]:
  ~MEM entry (MAP (\bb. bb.bb_label) bbs) /\
  EVERY (^block_prefix entry params) bbs ==>
  EVERY (\bb. no_param_insts bb.bb_instructions) bbs
Proof
  simp[EVERY_MEM, MEM_MAP] >> strip_tac >> gen_tac >> disch_tac >>
  rename1 `MEM bb bbs` >>
  `bb.bb_label <> entry` by metis_tac[] >>
  qpat_x_assum `!bb. MEM bb bbs ==> _` (qspec_then `bb` mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem simplify_cfg_fn_canonical_prefix[local]:
  wf_function f /\ first_block_no_preds f /\ first_block_no_phi f /\
  canonical_param_prefix f ==> canonical_param_prefix (simplify_cfg_fn f)
Proof
  strip_tac >>
  qpat_x_assum `canonical_param_prefix f` (mp_tac o REWRITE_RULE [canonical_param_prefix_iff]) >>
  disch_then (qx_choosel_then [`bb`, `bbs`, `users`, `fmp`, `retpc`, `input_body`]
    (CONJUNCTS_THEN ASSUME_TAC)) >>
  qabbrev_tac `params = users ++ fmp ++ retpc` >>
  `EVERY (\i. is_param_opcode i.inst_opcode) params` by
    metis_tac[param_insts_are_params] >>
  `^function_prefix bb.bb_label params f` by
    (fs[wf_function_def, fn_labels_def, first_block_no_phi_def, no_phis_def] >>
     simp[EVERY_MEM, MEM_MAP] >> rpt strip_tac >> gvs[] >>
     `bb'.bb_label <> bb.bb_label` by (fs[MEM_MAP] >> metis_tac[]) >>
     fs[EVERY_MEM]) >>
  qabbrev_tac `g = simplify_cfg_fn f` >>
  `^function_prefix bb.bb_label params g` by
    (simp[Abbr `g`, simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def] >>
     irule (BETA_RULE iter_prefix) >> fs[]) >>
  Cases_on `g.fn_blocks` >- gvs[wf_function_def, fn_has_entry_def] >>
  `h.bb_label = bb.bb_label` by fs[] >>
  `^block_prefix bb.bb_label params h /\ EVERY (^block_prefix bb.bb_label params) t` by
    fs[] >>
  `?output_body. h.bb_instructions = params ++ output_body /\
     no_param_insts output_body` by fs[] >>
  `EVERY (\bb. no_param_insts bb.bb_instructions) t` by
    (match_mp_tac (Q.INST [`entry` |-> `bb.bb_label`, `params` |-> `params`]
       block_prefix_tail) >> fs[wf_function_def, fn_labels_def]) >>
  simp[canonical_param_prefix_iff] >>
  qexistsl_tac [`users`, `fmp`, `retpc`, `output_body`] >>
  fs[Abbr `params`, APPEND_ASSOC]
QED

Theorem run_pre_walk_simplify_cfg_canonical_param_prefix:
  o1_ctx_shape unit.cu_context /\ ALL_DISTINCT (unit_label_namespace unit) /\
  EVERY canonical_param_prefix unit.cu_context.ctx_functions /\
  run_pipeline_stage rpolicy (PS_MapFunctions (CFP_Simple VP_SimplifyCFG))
    unit (init_ir_supply unit) = SOME (out,supply) ==>
  EVERY canonical_param_prefix out.cu_context.ctx_functions
Proof
  strip_tac >>
  fs[run_pipeline_stage_def] >>
  qpat_assum `run_mapped_functions _ _ _ _ = _`
    (mp_then (Pat `run_mapped_functions _ _ _ _ = _`) mp_tac mapped_pass_stage) >>
  simp[o1_contract_simplify_cfg_pre_walk, init_ir_supply_inst_ok] >>
  strip_tac >> drule simplify_cfg_stage_functions >>
  simp[EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  strip_tac >> rpt gen_tac >> disch_tac >>
  irule simplify_cfg_fn_canonical_prefix >>
  fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >> metis_tac[]
QED
