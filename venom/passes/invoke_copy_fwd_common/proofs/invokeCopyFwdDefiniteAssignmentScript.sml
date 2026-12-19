Theory invokeCopyFwdDefiniteAssignment
Ancestors
  invokeCopyFwdTransport invokeCopyFwdCommonDefs readonlyMemoryArgsOrigin
  dfgAnalysisProps venomWfProps venomWf venomExecProofs venomFnInstsProofs venomInst
  unitShapeDefs invokeCopyFwdOperandEdits readonlyInvokeCopyFwdPlan
  internalReturnCopyFwdDefs finite_map list rich_list arithmetic pred_set

Triviality unique_writer_input_on_all_paths:
  fn_inst_ids_distinct fn /\ fn_defs_reach_uses fn /\ MEM bb fn.fn_blocks /\
  (!i. MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> i = writer) /\
  writer.inst_opcode <> PHI /\ MEM (Var source) writer.inst_operands /\
  def_on_all_paths fn bb point v ==>
  def_on_all_paths fn bb point source
Proof
  strip_tac >> simp[def_on_all_paths_def] >> rpt strip_tac >>
  qpat_x_assum `def_on_all_paths fn bb point v`
    (mp_tac o Q.SPEC `path` o REWRITE_RULE [def_on_all_paths_def]) >>
  impl_tac >- metis_tac[] >>
  strip_tac
  >- (`def_inst = writer` by metis_tac[MEM_fn_insts] >>
      `def_on_all_paths fn def_bb (SOME writer) source` by
        (fs[fn_defs_reach_uses_def] >> metis_tac[]) >>
      `k < LENGTH path` by decide_tac >>
      drule_all is_fn_path_prefix_at >> strip_tac >>
      qpat_x_assum `def_on_all_paths fn def_bb _ source`
        (mp_tac o Q.SPEC `TAKE (SUC k) path` o REWRITE_RULE [def_on_all_paths_def]) >>
      impl_tac >- metis_tac[] >>
      strip_tac
      >- (rename1 `MEM source earlier_def.inst_outputs` >>
          rename1 `MEM earlier_def earlier_bb.bb_instructions` >>
          rename1 `earlier_bb.bb_label = EL earlier (TAKE _ _)` >>
          disj1_tac >> qexistsl_tac [`earlier`, `earlier_bb`, `earlier_def`] >>
          fs[EL_TAKE]) >>
      disj1_tac >>
      qexistsl_tac [`k`, `def_bb`, `EL i def_bb.bb_instructions`] >> simp[EL_MEM]) >>
  `EL i bb.bb_instructions = writer` by metis_tac[MEM_fn_insts, EL_MEM] >>
  `def_on_all_paths fn bb (SOME writer) source` by
    (fs[fn_defs_reach_uses_def] >> metis_tac[EL_MEM]) >>
  qpat_x_assum `def_on_all_paths fn bb _ source`
    (mp_tac o Q.SPEC `path` o REWRITE_RULE [def_on_all_paths_def]) >>
  impl_tac >- metis_tac[] >>
  simp[] >> strip_tac
  >- (disj1_tac >> metis_tac[]) >>
  rename1 `EL j bb.bb_instructions = writer` >>
  `j = i` by metis_tac[inst_ids_el_eq] >>
  disj2_tac >> Cases_on `point` >> fs[] >> metis_tac[LESS_TRANS]
QED

Triviality icf_non_multi_defined_writer:
  v NOTIN icf_multi_defined_vars fn /\
  dfg_get_def (dfg_build_function fn) v = SOME writer /\
  MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==>
  i = writer
Proof
  strip_tac >> drule dfg_build_function_correct >> strip_tac >>
  `?defs. FLOOKUP (fn_var_defs fn) v = SOME defs /\
          MEM i defs /\ MEM writer defs` by metis_tac[fn_var_defs_mem, optionTheory.SOME_11] >>
  pop_assum strip_assume_tac >>
  fs[icf_multi_defined_vars_def] >>
  Cases_on `defs` >> gvs[] >> Cases_on `t` >> gvs[]
QED

Triviality icf_assign_root_property:
  !md dfg visited v root.
    (!x y. x NOTIN md /\ icf_assign_predecessor dfg x = SOME y /\ P x ==> P y) /\
    icf_assign_root md dfg visited v = SOME root /\ P v ==> P root
Proof
  recInduct icf_assign_root_ind >> rpt strip_tac >>
  qpat_x_assum `icf_assign_root _ _ _ _ = SOME _` mp_tac >>
  once_rewrite_tac[icf_assign_root_observation] >>
  Cases_on `v IN md` >> asm_simp_tac bool_ss [optionTheory.NOT_NONE_SOME] >>
  Cases_on `v IN visited` >> asm_simp_tac bool_ss [optionTheory.SOME_11]
  >- metis_tac[] >>
  Cases_on `icf_assign_predecessor dfg v` >>
  asm_simp_tac bool_ss [optionTheory.option_case_def, optionTheory.SOME_11]
  >- metis_tac[] >>
  strip_tac >> rename1 `icf_assign_predecessor dfg v = SOME source` >>
  `P source` by metis_tac[] >>
  qpat_x_assum `!inst op ops src. _ ==> !end. _` irule >>
  gvs[icf_assign_predecessor_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem icf_assign_root_def_on_all_paths:
  fn_inst_ids_distinct fn /\ fn_defs_reach_uses fn /\ MEM bb fn.fn_blocks /\
  icf_assign_root (icf_multi_defined_vars fn) (dfg_build_function fn) visited v =
    SOME root /\ def_on_all_paths fn bb point v ==>
  def_on_all_paths fn bb point root
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`icf_multi_defined_vars fn`, `dfg_build_function fn`,
    `visited`, `v`, `root`] (Q.INST [`P` |-> `def_on_all_paths fn bb point`]
      icf_assign_root_property)) >>
  simp[icf_assign_predecessor_def, AllCaseEqs()] >> impl_tac
  >- (rpt strip_tac >>
      rename1 `dfg_get_def (dfg_build_function fn) src = SOME writer` >>
      irule unique_writer_input_on_all_paths >> simp[] >>
      qexistsl_tac [`src`, `writer`] >> simp[] >>
      metis_tac[icf_non_multi_defined_writer]) >>
  simp[]
QED

Theorem icf_assign_root_copy_phi_var:
  icf_assign_root md (dfg_build_function fn) visited v = SOME root /\
  copy_phi_var origin fn root ==>
  copy_phi_var origin fn v
Proof
  strip_tac >> CCONTR_TAC >>
  mp_tac (BETA_RULE (Q.SPECL [`md`, `dfg_build_function fn`, `visited`, `v`, `root`]
    (Q.INST [`P` |-> `\x. ~copy_phi_var origin fn x`] icf_assign_root_property))) >>
  simp[icf_assign_predecessor_def, AllCaseEqs()] >>
  rpt strip_tac >>
  drule dfg_build_function_correct >> strip_tac >>
  metis_tac[cj 2 copy_phi_var_rules]
QED

Theorem icf_multi_defined_vars_same_outputs:
  MAP (\i. i.inst_outputs) (fn_insts f) =
  MAP (\i. i.inst_outputs) (fn_insts g) ==>
  icf_multi_defined_vars f = icf_multi_defined_vars g
Proof
  strip_tac >> simp[icf_multi_defined_vars_def, EXTENSION] >> gen_tac >>
  `!fn. LENGTH (case FLOOKUP (fn_var_defs fn) x of SOME defs => defs | NONE => []) =
        SUM (MAP (\ops. LENGTH (FILTER ($= x) ops))
          (MAP (\i. i.inst_outputs) (fn_insts fn)))` by
    simp[fn_var_defs_producers, LENGTH_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  `LENGTH (case FLOOKUP (fn_var_defs f) x of SOME defs => defs | NONE => []) =
   LENGTH (case FLOOKUP (fn_var_defs g) x of SOME defs => defs | NONE => [])` by
    (pop_assum (fn th => REWRITE_TAC [th]) >> asm_rewrite_tac[]) >>
  Cases_on `FLOOKUP (fn_var_defs f) x` >>
  Cases_on `FLOOKUP (fn_var_defs g) x` >> fs[]
QED

Triviality def_on_all_paths_later_inst:
  fn_inst_ids_distinct fn /\ MEM bb fn.fn_blocks /\
  i <= j /\ j < LENGTH bb.bb_instructions /\
  def_on_all_paths fn bb (SOME (EL i bb.bb_instructions)) v ==>
  def_on_all_paths fn bb (SOME (EL j bb.bb_instructions)) v
Proof
  strip_tac >>
  `i < LENGTH bb.bb_instructions` by decide_tac >>
  qpat_x_assum `def_on_all_paths _ _ _ _` mp_tac >>
  simp[def_on_all_paths_def] >> disch_tac >> rpt strip_tac >>
  first_x_assum (qspec_then `path` mp_tac) >> simp[] >> strip_tac
  >- (disj1_tac >> metis_tac[]) >>
  rename1 `EL use bb.bb_instructions = EL i bb.bb_instructions` >>
  `use = i` by metis_tac[inst_ids_el_eq] >>
  rename1 `MEM v (EL root_def bb.bb_instructions).inst_outputs` >>
  disj2_tac >> qexists_tac `root_def` >> simp[] >>
  qexists_tac `j` >> simp[] >> decide_tac
QED

Triviality fn_defs_reach_use_at:
  fn_defs_reach_uses fn /\ MEM bb fn.fn_blocks /\
  i < LENGTH bb.bb_instructions /\
  (EL i bb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL i bb.bb_instructions).inst_operands ==>
  def_on_all_paths fn bb (SOME (EL i bb.bb_instructions)) v
Proof
  simp[fn_defs_reach_uses_def] >> metis_tac[EL_MEM]
QED

Theorem icf_assign_root_available_at_later_inst:
  fn_inst_ids_distinct fn /\ fn_defs_reach_uses fn /\ MEM bb fn.fn_blocks /\
  i <= j /\ j < LENGTH bb.bb_instructions /\
  (EL i bb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL i bb.bb_instructions).inst_operands /\
  icf_assign_root (icf_multi_defined_vars fn) (dfg_build_function fn) visited v =
    SOME root ==>
  def_on_all_paths fn bb (SOME (EL j bb.bb_instructions)) root
Proof
  strip_tac >> `i < LENGTH bb.bb_instructions` by decide_tac >>
  drule_all_then assume_tac fn_defs_reach_use_at >>
  drule_all_then assume_tac icf_assign_root_def_on_all_paths >>
  metis_tac[def_on_all_paths_later_inst]
QED

Theorem ircf_edit_uses_available:
  fn_inst_ids_distinct fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ bb_well_formed bb /\
  ctx.icf_dfg = dfg_build_function fn /\
  ctx.icf_multi_defined = icf_multi_defined_vars fn /\
  ircf_try_forward ctx bb k = SOME xs ==>
  !j. j < LENGTH bb.bb_instructions ==>
    if (EL j xs).inst_opcode = PHI then EL j xs = EL j bb.bb_instructions
    else (EL j bb.bb_instructions).inst_opcode <> PHI ==>
      !v. MEM (Var v) (EL j xs).inst_operands ==>
          def_on_all_paths fn bb (SOME (EL j bb.bb_instructions)) v
Proof
  strip_tac >> drule_all_then strip_assume_tac ircf_forwarded_operands >>
  rpt strip_tac >> IF_CASES_TAC >> simp[] >> rpt strip_tac >>
  `MEM (Var v) (EL j bb.bb_instructions).inst_operands \/ k < j /\ v = root` by
    metis_tac[]
  >- metis_tac[fn_defs_reach_use_at] >>
  irule icf_assign_root_available_at_later_inst >> simp[] >>
  qexistsl_tac [`k`, `src`, `{}`] >> simp[] >> metis_tac[]
QED

Theorem ricf_edit_uses_available:
  fn_inst_ids_distinct fn /\ fn_defs_reach_uses fn /\
  MEM bb fn.fn_blocks /\ bb_well_formed bb /\
  edit.rfe_ctx.icf_dfg = dfg_build_function fn /\
  edit.rfe_ctx.icf_multi_defined = icf_multi_defined_vars fn /\
  ricf_event_ok edit bb ==>
  !j. j < LENGTH bb.bb_instructions ==>
    if (EL j (ricf_event_apply edit bb).bb_instructions).inst_opcode = PHI then
      EL j (ricf_event_apply edit bb).bb_instructions = EL j bb.bb_instructions
    else (EL j bb.bb_instructions).inst_opcode <> PHI ==>
      !v. MEM (Var v) (EL j (ricf_event_apply edit bb).bb_instructions).inst_operands ==>
          def_on_all_paths fn bb (SOME (EL j bb.bb_instructions)) v
Proof
  strip_tac >> drule_all_then strip_assume_tac ricf_forwarded_operands >>
  rpt strip_tac >> IF_CASES_TAC >> simp[] >> rpt strip_tac >>
  `MEM (Var v) (EL j bb.bb_instructions).inst_operands \/
   edit.rfe_index < j /\ ricf_event_source edit bb = Var v` by metis_tac[]
  >- metis_tac[fn_defs_reach_use_at] >>
  qpat_x_assum `!v. ricf_event_source _ _ = Var v ==> _` drule >> strip_tac
  >- (irule def_on_all_paths_later_inst >> simp[] >>
      qexists_tac `edit.rfe_index` >> simp[] >>
      `edit.rfe_index <= j` by decide_tac >>
      irule fn_defs_reach_use_at >> simp[]) >>
  irule icf_assign_root_available_at_later_inst >> simp[] >>
  qexistsl_tac [`edit.rfe_index`, `src`, `{}`] >> simp[] >> metis_tac[]
QED

val block_output_positions = ``\old new.
  old.bb_label = new.bb_label /\
  MAP (\i. i.inst_outputs) old.bb_instructions =
    MAP (\i. i.inst_outputs) new.bb_instructions``

Triviality block_output_positions_el:
  MAP (\i. i.inst_outputs) old.bb_instructions =
    MAP (\i. i.inst_outputs) new.bb_instructions ==>
  LENGTH old.bb_instructions = LENGTH new.bb_instructions /\
  !i. i < LENGTH old.bb_instructions ==>
      (EL i old.bb_instructions).inst_outputs = (EL i new.bb_instructions).inst_outputs
Proof
  simp[LIST_EQ_REWRITE, EL_MAP] >> metis_tac[]
QED

Triviality same_cfg_def_on_all_paths:
  fn_inst_ids_distinct f /\ MEM bb f.fn_blocks /\
  LIST_REL ^block_output_positions f.fn_blocks g.fn_blocks /\
  ^block_output_positions bb cb /\
  (!path. is_fn_path f path = is_fn_path g path) /\ fn_entry_label f = fn_entry_label g /\
  (case index of NONE => T | SOME j => j < LENGTH bb.bb_instructions) /\
  def_on_all_paths f bb (OPTION_MAP (\j. EL j bb.bb_instructions) index) v ==>
  def_on_all_paths g cb (OPTION_MAP (\j. EL j cb.bb_instructions) index) v
Proof
  BETA_TAC >> strip_tac >> drule block_output_positions_el >> strip_tac >>
  simp[def_on_all_paths_def] >> rpt strip_tac >>
  qpat_x_assum `def_on_all_paths f bb _ v`
    (mp_tac o Q.SPEC `path` o REWRITE_RULE [def_on_all_paths_def]) >>
  impl_tac >- (RULE_ASSUM_TAC BETA_RULE >> metis_tac[]) >>
  strip_tac
  >- (drule_all LIST_REL_MEM_IMP >> BETA_TAC >> strip_tac >>
      rename1 `MEM mapped g.fn_blocks` >>
      `?pos. pos < LENGTH def_bb.bb_instructions /\
             EL pos def_bb.bb_instructions = def_inst` by metis_tac[MEM_EL] >>
      pop_assum strip_assume_tac >>
      drule block_output_positions_el >> strip_tac >>
      disj1_tac >> qexistsl_tac [`k`, `mapped`, `EL pos mapped.bb_instructions`] >>
      simp[EL_MEM] >> metis_tac[]) >>
  `MEM v (EL i cb.bb_instructions).inst_outputs` by metis_tac[] >>
  disj2_tac >> qexists_tac `i` >> simp[] >>
  Cases_on `index` >> gvs[] >>
  `j = x` by metis_tac[inst_ids_el_eq] >>
  qexists_tac `x` >> simp[]
QED

Theorem icf_definite_assignment_from_positional_edits:
  fn_inst_ids_distinct f /\ fn_defs_reach_uses f /\
  LIST_REL ^block_output_positions f.fn_blocks g.fn_blocks /\
  fn_cfg_edge f = fn_cfg_edge g /\ fn_entry_label f = fn_entry_label g /\
  (!bb cb j. MEM bb f.fn_blocks /\ MEM cb g.fn_blocks /\
    ^block_output_positions bb cb /\ j < LENGTH bb.bb_instructions ==>
    if (EL j cb.bb_instructions).inst_opcode = PHI then
      EL j cb.bb_instructions = EL j bb.bb_instructions
    else
      !v. MEM (Var v) (EL j cb.bb_instructions).inst_operands ==>
          def_on_all_paths f bb (SOME (EL j bb.bb_instructions)) v) ==>
  fn_defs_reach_uses g
Proof
  BETA_TAC >> strip_tac >>
  `!path. is_fn_path f path = is_fn_path g path` by
    (Induct >> simp[is_fn_path_def] >> Cases_on `path` >> fs[is_fn_path_def]) >>
  simp[fn_defs_reach_uses_def] >> rpt gen_tac >> strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> BETA_TAC >> strip_tac >>
  rename1 `MEM old f.fn_blocks` >>
  drule block_output_positions_el >> strip_tac >>
  `?j. j < LENGTH old.bb_instructions /\ EL j bb.bb_instructions = inst` by
    (fs[MEM_EL] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `MEM (EL j old.bb_instructions) old.bb_instructions` by simp[EL_MEM] >>
  Cases_on `inst.inst_opcode = PHI` >> simp[]
  >- (rpt strip_tac >>
      `EL j old.bb_instructions = inst` by metis_tac[] >>
      `?old_pred. MEM old_pred f.fn_blocks /\ ^block_output_positions old_pred pred_bb` by
        (mp_tac (Q.ISPECL [`f.fn_blocks`, `g.fn_blocks`, `^block_output_positions`, `pred_bb : basic_block`]
          LIST_REL_MEM_IMP_R) >> asm_simp_tac bool_ss []) >>
      pop_assum strip_assume_tac >>
      `def_on_all_paths f old_pred NONE v` by
        (RULE_ASSUM_TAC BETA_RULE >> fs[fn_defs_reach_uses_def] >> metis_tac[]) >>
      mp_tac (Q.INST [`index` |-> `NONE`, `bb` |-> `old_pred`, `cb` |-> `pred_bb`]
        same_cfg_def_on_all_paths) >>
      simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  `def_on_all_paths f old (SOME (EL j old.bb_instructions)) v` by metis_tac[] >>
  mp_tac (Q.INST [`index` |-> `SOME j`, `bb` |-> `old`, `cb` |-> `bb`]
    same_cfg_def_on_all_paths) >>
  simp[] >> metis_tac[]
QED

Theorem icf_replace_block_definite_assignment:
  wf_function fn /\ fn_defs_reach_uses fn /\
  fn.fn_blocks = pre ++ [bb] ++ post /\
  updated = fn with fn_blocks := pre ++ [next] ++ post /\
  MAP (\b. (b.bb_label,bb_succs b)) updated.fn_blocks =
    MAP (\b. (b.bb_label,bb_succs b)) fn.fn_blocks /\
  MAP (\i. i.inst_outputs) (fn_insts updated) =
    MAP (\i. i.inst_outputs) (fn_insts fn) /\
  (!j. j < LENGTH bb.bb_instructions ==>
    if (EL j next.bb_instructions).inst_opcode = PHI then
      EL j next.bb_instructions = EL j bb.bb_instructions
    else !v. MEM (Var v) (EL j next.bb_instructions).inst_operands ==>
      def_on_all_paths fn bb (SOME (EL j bb.bb_instructions)) v) ==>
  fn_defs_reach_uses updated /\
  icf_multi_defined_vars updated = icf_multi_defined_vars fn
Proof
  strip_tac >>
  `bb.bb_label = next.bb_label /\ bb_succs bb = bb_succs next` by
    (qpat_x_assum `MAP (\b. (b.bb_label,bb_succs b)) _ = _` mp_tac >>
     asm_rewrite_tac[] >> simp[MAP_APPEND, APPEND_11] >> metis_tac[]) >>
  `MAP (\i. i.inst_outputs) next.bb_instructions =
   MAP (\i. i.inst_outputs) bb.bb_instructions` by
    (qpat_x_assum `MAP (\i. i.inst_outputs) _ = _` mp_tac >>
     asm_simp_tac (srw_ss()) [fn_insts_def, fn_insts_blocks_flat,
       MAP_APPEND, FLAT_APPEND, APPEND_11]) >>
  `fn_cfg_edge fn = fn_cfg_edge updated` by
    (simp[FUN_EQ_THM, fn_cfg_edge_def] >> metis_tac[]) >>
  `fn_entry_label fn = fn_entry_label updated` by
    (Cases_on `pre` >> fs[fn_entry_label_def, entry_block_def]) >>
  `LIST_REL ^block_output_positions fn.fn_blocks updated.fn_blocks` by
    (simp[] >> irule LIST_REL_APPEND_suff >> simp[LIST_REL_refl]) >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    metis_tac[wf_function_def, fn_labels_def] >>
  conj_tac
  >- (irule icf_definite_assignment_from_positional_edits >> qexists_tac `fn` >>
      asm_simp_tac bool_ss [] >>
      BETA_TAC >> qx_genl_tac [`incoming`, `outgoing`, `j`] >> strip_tac >>
      `MEM incoming fn.fn_blocks` by metis_tac[] >>
      `!a b. MEM a fn.fn_blocks /\ MEM b fn.fn_blocks /\
             a.bb_label = b.bb_label ==> a = b` by
        metis_tac[MEM_lookup_block, optionTheory.SOME_11] >>
      Cases_on `outgoing = next`
      >- (`incoming = bb` by metis_tac[MEM_APPEND, MEM] >>
          qpat_x_assum `!k. k < LENGTH bb.bb_instructions ==> _` (qspec_then `j` mp_tac) >>
          asm_simp_tac bool_ss [] >> metis_tac[]) >>
      `MEM outgoing fn.fn_blocks` by (fs[MEM_APPEND] >> metis_tac[]) >>
      `incoming = outgoing` by metis_tac[] >>
      Cases_on `(EL j outgoing.bb_instructions).inst_opcode = PHI` >>
      asm_simp_tac bool_ss [] >> rpt strip_tac >>
      metis_tac[fn_defs_reach_use_at]) >>
  irule icf_multi_defined_vars_same_outputs >> simp[]
QED

val pre_ssa_available = ``\live ctx.
  fn_defs_reach_uses live /\ ctx.icf_multi_defined = icf_multi_defined_vars live /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts live)``

Theorem ircf_edit_pre_ssa_available:
  wf_function live /\ ctx.icf_dfg = dfg_build_function live /\
  ^pre_ssa_available live ctx /\ live.fn_blocks = pre ++ [bb] ++ post /\
  ircf_try_forward ctx bb k = SOME xs /\
  updated = live with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post /\
  MAP (\b. (b.bb_label,bb_succs b)) updated.fn_blocks =
    MAP (\b. (b.bb_label,bb_succs b)) live.fn_blocks /\
  MAP (\i. i.inst_outputs) (fn_insts updated) =
    MAP (\i. i.inst_outputs) (fn_insts live) ==>
  ^pre_ssa_available updated (ctx with icf_dfg := dfg_build_function updated)
Proof
  BETA_TAC >> strip_tac >>
  `MEM bb live.fn_blocks` by simp[] >>
  `bb_well_formed bb /\ fn_inst_ids_distinct live` by metis_tac[wf_function_def] >>
  mp_tac (Q.INST [`fn` |-> `live`, `ctx` |-> `ctx`, `bb` |-> `bb`,
                   `k` |-> `k`, `xs` |-> `xs`] ircf_edit_uses_available) >>
  asm_simp_tac bool_ss [] >> disch_tac >>
  drule_all_then strip_assume_tac ircf_forwarded_operands >>
  `EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
    (fs[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  `EVERY (\i. i.inst_opcode <> PHI) xs` by
    (fs[EVERY_EL] >> metis_tac[]) >>
  `fn_defs_reach_uses updated /\ icf_multi_defined_vars updated = icf_multi_defined_vars live` by
    (mp_tac (Q.INST [`fn` |-> `live`, `bb` |-> `bb`, `next` |-> `bb with bb_instructions := xs`,
      `pre` |-> `pre`, `post` |-> `post`, `updated` |-> `updated`]
      icf_replace_block_definite_assignment) >>
     asm_simp_tac (srw_ss()) [] >> disch_then irule >> rpt strip_tac >>
     fs[EVERY_EL] >> metis_tac[]) >>
  qpat_x_assum `updated = _` SUBST_ALL_TAC >>
  fs[fn_insts_def, fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND, EVERY_APPEND]
QED

Theorem ricf_edit_pre_ssa_available:
  wf_function live /\ edit.rfe_ctx.icf_dfg = dfg_build_function live /\
  ^pre_ssa_available live edit.rfe_ctx /\ live.fn_blocks = pre ++ [bb] ++ post /\
  ricf_event_ok edit bb /\
  updated = live with fn_blocks := pre ++ [ricf_event_apply edit bb] ++ post /\
  MAP (\b. (b.bb_label,bb_succs b)) updated.fn_blocks =
    MAP (\b. (b.bb_label,bb_succs b)) live.fn_blocks /\
  MAP (\i. i.inst_outputs) (fn_insts updated) =
    MAP (\i. i.inst_outputs) (fn_insts live) ==>
  ^pre_ssa_available updated (edit.rfe_ctx with icf_dfg := dfg_build_function updated)
Proof
  BETA_TAC >> strip_tac >>
  `MEM bb live.fn_blocks` by simp[] >>
  `bb_well_formed bb /\ fn_inst_ids_distinct live` by metis_tac[wf_function_def] >>
  mp_tac (Q.INST [`fn` |-> `live`, `edit` |-> `edit`, `bb` |-> `bb`] ricf_edit_uses_available) >>
  asm_simp_tac bool_ss [] >> disch_tac >>
  drule_all_then strip_assume_tac ricf_forwarded_operands >>
  `EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions` by
    (fs[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (ricf_event_apply edit bb).bb_instructions` by
    (fs[EVERY_EL] >> metis_tac[]) >>
  `fn_defs_reach_uses updated /\ icf_multi_defined_vars updated = icf_multi_defined_vars live` by
    (mp_tac (Q.INST [`fn` |-> `live`, `bb` |-> `bb`, `next` |-> `ricf_event_apply edit bb`,
      `pre` |-> `pre`, `post` |-> `post`, `updated` |-> `updated`]
      icf_replace_block_definite_assignment) >>
     asm_simp_tac (srw_ss()) [] >> disch_then irule >> rpt strip_tac >>
     fs[EVERY_EL] >> metis_tac[]) >>
  qpat_x_assum `updated = _` SUBST_ALL_TAC >>
  fs[fn_insts_def, fn_insts_blocks_flat, MAP_APPEND, FLAT_APPEND, EVERY_APPEND]
QED
