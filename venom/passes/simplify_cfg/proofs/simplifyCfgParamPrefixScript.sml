(* SimplifyCFG preserves the entry block’s parameter layout. *)
Theory simplifyCfgParamPrefix
Ancestors
  callLayoutDefs paramLayout o2PassContract cfgTransform cfgTransformProps venomWf venomInst list rich_list
  simplifyCfgDefs simplifyCfgInvariant simplifyCfgStruct simplifyCfgShape
  simplifyCfgGraphShape simplifyCfgCorrectness o1ContractSimplifyCfgSrcStatic o1PassContract unitLabelMapIdentity
  o1ComposeSupport o1ContractSimplifyCfg
  venomCompilerWf venomPipelineRunner venomPassSchedule irSupply
  venomPipelineRunnerProps venomFnScheduleRunnerProps o1FnScheduleDecompHelpers simplifyCfgLabelProps
  unitLabelMap venomFnScheduleRunner venomPassDispatcher unitShapeDefs mappedFnProperty

(* The same prefix is tracked by entry label throughout merging and cleanup. *)
val block_prefix = ``\entry params bb.
  FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions =
    (if bb.bb_label = entry then params else []) /\
  (bb.bb_label = entry ==>
    no_param_insts
      (dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA)
        bb.bb_instructions) /\ no_phis bb)``;

val function_prefix = ``\entry params f.
  wf_function f /\ first_block_no_preds f /\
  (HD f.fn_blocks).bb_label = entry /\
  EVERY (^block_prefix entry params) f.fn_blocks``;

Theorem terminator_no_param:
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
  (!i. i.inst_opcode <> PHI ==> (edit i).inst_opcode <> PHI) /\
  (!i. (edit i).inst_opcode <> INVOKE /\ (edit i).inst_opcode <> DALLOCA <=>
        i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) ==>
  ^block_prefix entry params
    (bb with bb_instructions := MAP edit bb.bb_instructions)
Proof
  simp[] >> strip_tac >>
  `!xs. FILTER (\i. is_param_opcode i.inst_opcode) (MAP edit xs) =
        FILTER (\i. is_param_opcode i.inst_opcode) xs` by
    (Induct_on `xs` >- simp[] >>
     gen_tac >> Cases_on `is_param_opcode h.inst_opcode`
     >- (`edit h = h` by metis_tac[] >> simp[]) >>
     `~is_param_opcode (edit h).inst_opcode` by metis_tac[] >> simp[]) >>
  `!xs. dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) (MAP edit xs) =
    MAP edit (dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) xs)` by
    (Induct >> simp[dropWhile_def] >> rw[]) >>
  simp[] >> strip_tac >> fs[no_param_insts_def, no_phis_def, EVERY_MAP, EVERY_MEM, MEM_MAP] >>
  metis_tac[]
QED

Theorem block_prefix_merge[local]:
  ^block_prefix entry params a /\ ^block_prefix entry params b /\
  b.bb_label <> entry /\ bb_well_formed a /\ no_phis b /\
  EVERY (\i. is_param_opcode i.inst_opcode) params ==>
  ^block_prefix entry params (merge_blocks a b)
Proof
  simp[] >> strip_tac >>
  `a.bb_instructions <> [] /\ is_terminator (LAST a.bb_instructions).inst_opcode` by
    fs[bb_well_formed_def] >>
  `a.bb_instructions = FRONT a.bb_instructions ++ [LAST a.bb_instructions]` by
    metis_tac[APPEND_FRONT_LAST] >>
  `~is_param_opcode (LAST a.bb_instructions).inst_opcode` by
    metis_tac[terminator_no_param] >>
  `FILTER (\i. is_param_opcode i.inst_opcode) (FRONT a.bb_instructions) =
     FILTER (\i. is_param_opcode i.inst_opcode) a.bb_instructions` by
    (qpat_x_assum `a.bb_instructions = _ ++ _`
       (fn th => CONV_TAC (RAND_CONV (RAND_CONV (REWR_CONV th)))) >>
     simp[FILTER_APPEND_DISTRIB]) >>
  simp[merge_blocks_def, FILTER_APPEND_DISTRIB] >> strip_tac >>
  qabbrev_tac `P = \i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA` >>
  `no_param_insts (dropWhile P (FRONT a.bb_instructions ++ [LAST a.bb_instructions]))` by
    metis_tac[] >>
  qpat_x_assum `a.bb_instructions = _ ++ _` (K ALL_TAC) >>
  `no_param_insts b.bb_instructions` by fs[no_param_insts_def, FILTER_EQ_NIL] >>
  conj_tac
  >- (Cases_on `EVERY P (FRONT a.bb_instructions)`
      >- (fs[dropWhile_APPEND_EVERY, no_param_insts_def, EVERY_MEM] >> metis_tac[MEM_dropWhile_IMP]) >>
      `EXISTS ($~ o P) (FRONT a.bb_instructions)` by
        (qpat_x_assum `~EVERY P _` mp_tac >> simp_tac bool_ss [EVERY_NOT_EXISTS, combinTheory.o_DEF]) >>
      fs[dropWhile_APPEND_EXISTS, no_param_insts_def, EVERY_APPEND]) >>
  fs[no_phis_def, EVERY_MEM, MEM_APPEND] >> metis_tac[MEM_FRONT_NOT_NIL]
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
  simp[FILTER_EQ_NIL] >> strip_tac >> unabbrev_all_tac >>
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
  BETA_TAC >> irule (BETA_RULE block_prefix_map) >>
  fs[EVERY_MEM, subst_block_labels_inst_shape] >>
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
  `!op. is_terminator op ==> op <> INVOKE /\ op <> DALLOCA` by
    (Cases >> simp[is_terminator_def]) >>
  metis_tac[terminator_no_param, is_terminator_not_phi]
QED

Theorem bypass_phi_prefix[local]:
  EVERY (\i. is_param_opcode i.inst_opcode) params /\
  ^block_prefix entry params bb ==>
  ^block_prefix entry params
    (bb with bb_instructions := MAP (update_phi_bypass old new) bb.bb_instructions)
Proof
  strip_tac >> irule block_prefix_map >> simp[update_phi_bypass_opcode] >>
  rpt conj_tac >> gen_tac >> Cases_on `i.inst_opcode = PHI` >>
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
      >- (`^block_prefix (HD f.fn_blocks).bb_label params
            (target with bb_instructions := MAP (update_phi_bypass a.bb_label b.bb_label)
                target.bb_instructions)` suffices_by (simp[] >> Cases_on `target.bb_label = (HD f.fn_blocks).bb_label` >> simp[]) >>
          irule bypass_phi_prefix >> fs[EVERY_MEM] >> metis_tac[]) >>
      irule remove_block_every >> simp[]) >>
  qabbrev_tac `a' = a with bb_instructions :=
    MAP (^bypass_terminator b.bb_label target.bb_label) a.bb_instructions` >>
  `^block_prefix (HD f.fn_blocks).bb_label params a'` by
    (qunabbrev_tac `a'` >> BETA_TAC >> irule (BETA_RULE bypass_block_prefix) >>
     fs[EVERY_MEM] >> Cases_on `a.bb_label = (HD f.fn_blocks).bb_label` >> fs[] >> metis_tac[]) >>
  Cases_on `target.bb_label = a.bb_label`
  >- (`^block_prefix (HD f.fn_blocks).bb_label params
        (a' with bb_instructions :=
          MAP (update_phi_bypass a.bb_label b.bb_label) a'.bb_instructions)`
        suffices_by (simp[Abbr `a'`] >> Cases_on `a.bb_label = (HD f.fn_blocks).bb_label` >> simp[]) >>
      BETA_TAC >> irule (BETA_RULE bypass_phi_prefix) >> fs[]) >>
  qpat_x_assum `^block_prefix (HD f.fn_blocks).bb_label params a'` mp_tac >>
  simp[Abbr `a'`] >> Cases_on `a.bb_label = (HD f.fn_blocks).bb_label` >> simp[]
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
  namedCases_on `fn_entry_label f` ["", "entry_label"]
  >- fs[simplify_cfg_round_def, simplify_cfg_round_with_labels_def] >>
  qabbrev_tac `cleaned = fix_all_phis (remove_unreachable_blocks f)` >>
  `^function_prefix entry params cleaned` by
    (unabbrev_all_tac >> irule cleanup_prefix >> simp[]) >>
  namedCases_on `collapse_dfs cleaned [] [] entry_label` ["merged labels seen"] >>
  `^function_prefix entry params merged` by
    (mp_tac (Q.INST [`f` |-> `cleaned`, `blk` |-> `entry_label`, `lm` |-> `[]`,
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

Theorem block_prefix_tail[local]:
  ~MEM entry (MAP (\bb. bb.bb_label) bbs) /\
  EVERY (^block_prefix entry params) bbs ==>
  EVERY (\bb. no_param_insts bb.bb_instructions) bbs
Proof
  simp[EVERY_MEM, MEM_MAP] >> strip_tac >> gen_tac >> disch_tac >>
  rename1 `MEM bb bbs` >>
  `bb.bb_label <> entry` by metis_tac[] >>
  qpat_x_assum `!bb. MEM bb bbs ==> _` (qspec_then `bb` mp_tac) >>
  simp[FILTER_EQ_NIL, no_param_insts_def] >> metis_tac[]
QED

Triviality simplify_cfg_fn_entry_params:
  wf_function f /\ first_block_no_preds f /\ first_block_no_phi f /\
  param_layout_ok f ==>
  wf_function (simplify_cfg_fn f) /\
  first_block_no_preds (simplify_cfg_fn f) /\
  first_block_no_phi (simplify_cfg_fn f) /\
  param_layout_ok (simplify_cfg_fn f) /\
  FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts (simplify_cfg_fn f)) =
  FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts f)
Proof
  strip_tac >>
  Cases_on `f.fn_blocks` >> fs[param_layout_ok_def] >>
  rename1 `f.fn_blocks = bb::bbs` >>
  qabbrev_tac `params = FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions` >>
  `EVERY (\i. is_param_opcode i.inst_opcode) params` by
    simp[Abbr`params`, EVERY_MEM, MEM_FILTER] >>
  `^function_prefix bb.bb_label params f` by
    (fs[wf_function_def, fn_labels_def, first_block_no_phi_def, no_phis_def] >>
     simp[EVERY_MEM, MEM_MAP] >> rpt strip_tac >> gvs[] >>
     rename1 `MEM later bbs` >>
     `later.bb_label <> bb.bb_label` by (fs[MEM_MAP] >> metis_tac[]) >>
     fs[EVERY_MEM, no_param_insts_def, FILTER_EQ_NIL] >> metis_tac[]) >>
  qabbrev_tac `g = simplify_cfg_fn f` >>
  `^function_prefix bb.bb_label params g` by
    (simp[Abbr`g`, simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def] >>
     irule (BETA_RULE iter_prefix) >> fs[]) >>
  namedCases_on `g.fn_blocks` ["", "output_entry remaining"]
  >- gvs[wf_function_def, fn_has_entry_def] >>
  `output_entry.bb_label = bb.bb_label` by fs[] >>
  `^block_prefix bb.bb_label params output_entry /\
    EVERY (^block_prefix bb.bb_label params) remaining` by fs[] >>
  `EVERY (\bb. no_param_insts bb.bb_instructions) remaining` by
    (match_mp_tac (Q.INST [`entry` |-> `bb.bb_label`, `params` |-> `params`]
       block_prefix_tail) >> fs[wf_function_def, fn_labels_def]) >>
  fs[param_layout_ok_def, first_block_no_phi_def, no_phis_def,
     fn_entry_insts_def, entry_block_def]
QED

Theorem simplify_cfg_fn_param_layout[local]:
  wf_function f /\ first_block_no_preds f /\ first_block_no_phi f /\
  param_layout_ok f ==>
  wf_function (simplify_cfg_fn f) /\
  first_block_no_preds (simplify_cfg_fn f) /\
  first_block_no_phi (simplify_cfg_fn f) /\
  param_layout_ok (simplify_cfg_fn f)
Proof
  metis_tac[simplify_cfg_fn_entry_params]
QED


Theorem param_insts_no_labels[local]:
  !xs k inst l. param_insts_from k xs /\ MEM inst xs ==>
    ~MEM (Label l) inst.inst_operands
Proof
  Induct >> simp[param_insts_from_def, param_inst_at_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem subst_label_map_entry_params[local]:
  canonical_entry_params_from k
    (FILTER (\i. is_param_opcode i.inst_opcode) xs) ==>
  FILTER (\i. is_param_opcode i.inst_opcode) (MAP (subst_label_map_inst lm) xs) =
    FILTER (\i. is_param_opcode i.inst_opcode) xs
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`k`, `FILTER (\i. is_param_opcode i.inst_opcode) xs`]
     canonical_entry_params_from_sound) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`arg_params`, `fmp_params`, `retpc_params`, `suffix_insts`]
    (map_every assume_tac o CONJUNCTS)) >>
  `!i. MEM i xs /\ is_param_opcode i.inst_opcode ==>
       !l. ~MEM (Label l) i.inst_operands` by
    (rpt strip_tac >>
     `MEM i (FILTER (\i. is_param_opcode i.inst_opcode) xs)` by simp[MEM_FILTER] >>
     `~MEM i suffix_insts` by (fs[no_param_insts_def, EVERY_MEM] >> metis_tac[]) >>
     `MEM i (arg_params ++ fmp_params ++ retpc_params)` by
       (qpat_x_assum `MEM i (FILTER _ _)` mp_tac >> simp[MEM_APPEND]) >>
     metis_tac[param_insts_no_labels]) >>
  `!i. is_param_opcode (subst_label_map_inst lm i).inst_opcode =
        is_param_opcode i.inst_opcode` by simp[subst_label_map_inst_def] >>
  qpat_x_assum `FILTER _ xs = _` (K ALL_TAC) >>
  simp[FILTER_MAP, combinTheory.o_DEF] >>
  irule MAP_eq_self >> simp[MEM_FILTER] >> metis_tac[subst_label_map_inst_id]
QED

Theorem subst_label_map_drop_barrier[local]:
  !xs. dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA)
      (MAP (subst_label_map_inst lm) xs) =
    MAP (subst_label_map_inst lm)
      (dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) xs)
Proof
  Induct >> simp[dropWhile_def, subst_label_map_inst_def] >> rw[subst_label_map_inst_def]
QED

Theorem subst_label_map_layout[local]:
  param_layout_ok f ==> param_layout_ok (subst_label_map_fn lm f)
Proof
  Cases_on `f.fn_blocks` >>
  simp[param_layout_ok_def, subst_label_map_fn_def, subst_label_map_block_def,
       EVERY_MAP, no_param_insts_def, subst_label_map_drop_barrier,
       subst_label_map_inst_def] >>
  metis_tac[subst_label_map_entry_params, subst_label_map_inst_def]
QED

Theorem subst_label_map_succs:
  (!l. MEM l (bb_succs bb) ==> ~MEM l (MAP FST lm)) ==>
  bb_succs (subst_label_map_block lm bb) = bb_succs bb
Proof
  Cases_on `bb.bb_instructions = []`
  >- simp[bb_succs_def, subst_label_map_block_def] >>
  strip_tac >>
  `get_successors (subst_label_map_inst lm (LAST bb.bb_instructions)) =
     get_successors (LAST bb.bb_instructions)` by
    (Cases_on `is_terminator (LAST bb.bb_instructions).inst_opcode`
     >- (`subst_block_labels_inst lm (LAST bb.bb_instructions) =
          LAST bb.bb_instructions` by
          (irule subst_block_labels_terminator_absent >> simp[] >>
           Cases_on `bb.bb_instructions` >> gvs[bb_succs_def, MEM_nub, MEM_REVERSE]) >>
         gvs[subst_block_labels_inst_def, is_block_label_opcode_def]) >>
     simp[get_successors_def, subst_label_map_inst_def]) >>
  Cases_on `bb.bb_instructions` >> gvs[bb_succs_def, subst_label_map_block_def] >>
  pure_rewrite_tac[GSYM MAP, LAST_MAP] >> simp[]
QED

Theorem subst_label_map_preserves_wf_function:
  wf_function f /\
  (!l. MEM l (fn_labels f) ==> ~MEM l (MAP FST lm)) ==>
  wf_function (subst_label_map_fn lm f)
Proof
  strip_tac >>
  `!bb. MEM bb f.fn_blocks ==>
     bb_succs (subst_label_map_block lm bb) = bb_succs bb` by
    (rpt strip_tac >> irule subst_label_map_succs >>
     fs[wf_function_def, fn_succs_closed_def] >> metis_tac[]) >>
  `!bb. MEM bb f.fn_blocks ==> bb_well_formed (subst_label_map_block lm bb)` by
    (rpt strip_tac >> simp[subst_label_map_block_def] >>
     irule bb_well_formed_map_opcode_preserving >>
     fs[wf_function_def, subst_label_map_inst_def]) >>
  fs[wf_function_def, fn_succs_closed_def, fn_inst_ids_distinct_def] >>
  simp[subst_label_map_fn_def, fn_has_entry_def, MEM_MAP, PULL_EXISTS,
       MAP_MAP_o, combinTheory.o_DEF, subst_label_map_block_def,
       subst_label_map_inst_def] >>
  fs[fn_has_entry_def, subst_label_map_block_def] >> metis_tac[]
QED

Theorem subst_label_map_entry_shape[local]:
  wf_function f /\ first_block_no_preds f /\ first_block_no_phi f /\
  (!l. MEM l (fn_labels f) ==> ~MEM l (MAP FST lm)) ==>
  wf_function (subst_label_map_fn lm f) /\
  first_block_no_preds (subst_label_map_fn lm f) /\
  first_block_no_phi (subst_label_map_fn lm f)
Proof
  strip_tac >> conj_tac >- metis_tac[subst_label_map_preserves_wf_function] >>
  `!bb. MEM bb f.fn_blocks ==>
     bb_succs (subst_label_map_block lm bb) = bb_succs bb` by
    (rpt strip_tac >> irule subst_label_map_succs >>
     fs[wf_function_def, fn_succs_closed_def] >> metis_tac[]) >>
  Cases_on `f.fn_blocks` >> fs[wf_function_def, fn_has_entry_def] >>
  simp[first_block_no_preds_def, first_block_no_phi_def, subst_label_map_fn_def,
    EVERY_MAP, subst_label_map_block_def, subst_label_map_inst_def] >>
  fs[first_block_no_preds_def, first_block_no_phi_def, EVERY_MEM] >>
  metis_tac[subst_label_map_block_def]
QED

val entry_shape = ``\f. wf_function f /\ first_block_no_preds f /\
                       first_block_no_phi f /\ param_layout_ok f``;

Theorem subst_label_map_shape[local]:
  ^entry_shape f /\
  (!l. MEM l (fn_labels f) ==> ~MEM l (MAP FST lm)) ==>
  ^entry_shape (subst_label_map_fn lm f)
Proof
  simp[] >> metis_tac[subst_label_map_entry_shape, subst_label_map_layout]
QED

Theorem run_simplify_cfg_one[local]:
  (!f. P f ==> ALL_DISTINCT (fn_labels f)) /\
  (!f. P f ==> P (simplify_cfg_fn f)) /\
  (!lm f. P f /\ (!l. MEM l (fn_labels f) ==> ~MEM l (MAP FST lm)) ==>
     P (subst_label_map_fn lm f)) /\
  ALL_DISTINCT (unit_label_namespace unit) /\
  EVERY P unit.cu_context.ctx_functions /\
  run_configured_fn_passes execute_configured_fn_pass rp [CFP_Simple VP_SimplifyCFG]
    name unit s = SOME (out,s') ==>
  ALL_DISTINCT (unit_label_namespace out) /\
  EVERY P out.cu_context.ctx_functions
Proof
  strip_tac >>
  drule run_configured_fn_passes_success >> strip_tac >>
  fs[unit_labels_wf_def] >>
  drule lookup_unique_function_member >> strip_tac >>
  `P fn` by fs[EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels fn)` by metis_tac[] >>
  Cases_on `simplify_cfg_fn_with_labels fn` >>
  fs[run_configured_fn_pass_fold_def, AllCaseEqs()] >>
  `P fn'` by
    (qpat_x_assum `!f. P f ==> P (simplify_cfg_fn f)` (qspec_then `fn` mp_tac) >>
     gvs[simplify_cfg_fn_def]) >>
  `label_map_transition (fn_labels fn) labels (fn_labels fn')` by
    (mp_tac (Q.INST [`func` |-> `fn`] simplify_cfg_fn_with_labels_transition) >>
     simp[]) >>
  drule replace_unique_function_MAP >> strip_tac >>
  fs[apply_unit_label_map_def, AllCaseEqs()] >>
  drule resolve_label_map_sources >> strip_tac >>
  qpat_x_assum `apply_resolved_unit_label_map _ _ = mapped` (SUBST_ALL_TAC o SYM) >>
  simp[apply_unit_data_relabels_context, apply_resolved_unit_label_map_def,
       EVERY_MAP, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  qx_gen_tac `original` >> disch_tac >>
  Cases_on `original.fn_name = name` >> simp[] >>
  qpat_x_assum `!lm f. P f /\ _ ==> P (subst_label_map_fn lm f)` irule >>
  `!l. MEM l (MAP FST labels) ==>
     MEM l (fn_labels fn) /\ ~MEM l (fn_labels fn')` by
    (fs[label_map_transition_def, EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  fs[EVERY_MEM] >>
  rpt strip_tac >> metis_tac[lookup_unique_function_unique, unit_distinct_function_labels]
QED

Theorem run_pre_walk_simplify_cfg_every:
  (!f. P f ==> ALL_DISTINCT (fn_labels f)) /\
  (!f. P f ==> P (simplify_cfg_fn f)) /\
  (!lm f. P f /\ (!l. MEM l (fn_labels f) ==> ~MEM l (MAP FST lm)) ==>
     P (subst_label_map_fn lm f)) /\
  ALL_DISTINCT (unit_label_namespace unit) /\
  EVERY P unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit s = SOME (out,s') ==>
  ALL_DISTINCT (unit_label_namespace out) /\
  EVERY P out.cu_context.ctx_functions
Proof
  strip_tac >>
  mp_tac (Q.INST [`holds` |->
    `\(u : compilation_unit) (a : ir_supply).
        ALL_DISTINCT (unit_label_namespace u) /\ EVERY P u.cu_context.ctx_functions`,
    `passes` |-> `[CFP_Simple VP_SimplifyCFG]`]
    run_pipeline_stage_mapped_invariant) >>
  simp[] >> impl_tac >-
    (rpt gen_tac >> strip_tac >>
     irule run_simplify_cfg_one >> simp[] >>
     qexistsl_tac [`name`, `rp`, `a`, `b`, `u`] >> simp[]) >>
  simp[]
QED

Theorem run_pre_walk_simplify_cfg_param_layout_ok:
  o1_ctx_shape_at sh unit.cu_context /\ ALL_DISTINCT (unit_label_namespace unit) /\
  EVERY param_layout_ok unit.cu_context.ctx_functions /\
  run_pipeline_stage rpolicy (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit (init_ir_supply unit) = SOME (out,supply) ==>
  EVERY param_layout_ok out.cu_context.ctx_functions
Proof
  strip_tac >>
  `EVERY ^entry_shape unit.cu_context.ctx_functions` by
    (Cases_on `sh` >>
     fs[o1_ctx_shape_at_def, o1_ctx_shape_def, o1_fn_shape_at_def,
        o1_fn_shape_def, EVERY_MEM] >> metis_tac[]) >>
  mp_tac (Q.INST [`P` |-> `^entry_shape`, `rp` |-> `rpolicy`,
     `s` |-> `init_ir_supply unit`, `s'` |-> `supply`]
    run_pre_walk_simplify_cfg_every) >>
  BETA_TAC >> simp[] >> impl_tac >-
    (conj_tac >- simp[wf_function_def] >>
     conj_tac >- metis_tac[simplify_cfg_fn_param_layout] >>
     metis_tac[subst_label_map_shape]) >>
  simp[EVERY_MEM]
QED

val scoped_entry_params = ``\scope params f.
  wf_function f /\ (scope f.fn_name ==>
    first_block_no_preds f /\ first_block_no_phi f /\ param_layout_ok f /\
    FILTER (\i. is_param_opcode i.inst_opcode) (fn_entry_insts f) = params f.fn_name)``;

Theorem run_pre_walk_simplify_cfg_scoped_entry_params:
  ALL_DISTINCT (unit_label_namespace unit) /\
  EVERY (^scoped_entry_params scope params) unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit s = SOME (out,s') ==>
  EVERY (^scoped_entry_params scope params) out.cu_context.ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `^scoped_entry_params scope params`]
    run_pre_walk_simplify_cfg_every)) >>
  simp[] >> impl_tac >-
    (conj_tac >- simp[wf_function_def] >>
     conj_tac
     >- (gen_tac >> strip_tac >>
         `(simplify_cfg_fn f).fn_name = f.fn_name` by
           metis_tac[simplify_cfg_fn_metadata, fn_identity_metadata_eq_def] >>
         simp[simplify_cfg_preserves_wf_function] >> strip_tac >>
         qpat_x_assum `scope _ ==> _` (strip_assume_tac o UNDISCH) >>
         drule_all_then strip_assume_tac simplify_cfg_fn_entry_params >> simp[]) >>
     rpt gen_tac >> strip_tac >>
     drule_all_then assume_tac subst_label_map_preserves_wf_function >>
     simp[] >>
     `(subst_label_map_fn lm f).fn_name = f.fn_name` by
       simp[subst_label_map_fn_def] >>
     simp[] >> strip_tac >>
     qpat_x_assum `scope _ ==> _` (strip_assume_tac o UNDISCH) >>
     drule_all_then strip_assume_tac subst_label_map_entry_shape >>
     drule_then assume_tac subst_label_map_layout >>
     Cases_on `f.fn_blocks` >>
     gvs[param_layout_ok_def, fn_entry_insts_def, entry_block_def, subst_label_map_fn_def,
         subst_label_map_block_def] >>
     rename1 `f.fn_blocks = entry::rest` >>
     mp_tac (Q.INST [`k` |-> `0`, `xs` |-> `entry.bb_instructions`]
       subst_label_map_entry_params) >> asm_simp_tac bool_ss []) >>
  simp[]
QED
