Theory o2RowCopyForwarding
Ancestors
  internalReturnCopyFwdDefs internalReturnCopyFwdPlan readonlyInvokeCopyFwdDefs
  readonlyInvokeCopyFwdPlan invokeCopyFwdCommonDefs dfgAnalysisProps allocaRemapSSA
  venomFnInstsProofs venomInstIdsProps venomInst venomWf fmpRestoreCheck
  passSharedDefs list rich_list pair pred_set indexedLists While
  o2PassContract o1PassContract o2UnitShapeDefs venomPassDispatcher venomPassSchedule
  cfgReachability cfgWf venomState venomWfProps venomExecProofs ssaBlockTransport
  invokeCopyFwdDefiniteAssignment invokeCopyFwdOperandEdits invokeCopyFwdTransport

Overload copy_row_add_ok[local] = ``
  \i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l]``

Overload copy_row_inst_edit[local] = ``
  \carry protected (i:instruction) j.
    j.inst_id = i.inst_id /\
    (j.inst_opcode = i.inst_opcode \/ i.inst_opcode = MCOPY /\ j.inst_opcode = NOP) /\
    get_successors j = get_successors i /\
    (carry ==>
       j.inst_outputs = i.inst_outputs /\
       (j.inst_opcode = SETFMP /\ (?v. i.inst_operands = [Var v] /\ protected v) ==>
         j.inst_operands = i.inst_operands) /\
       (copy_row_add_ok i ==> copy_row_add_ok j))``

Overload copy_row_fn_edit[local] = ``
  \carry protected f g.
    LIST_REL (copy_row_inst_edit carry protected) (fn_insts f) (fn_insts g) /\
    MAP (\bb. (bb.bb_label, bb_succs bb)) g.fn_blocks =
    MAP (\bb. (bb.bb_label, bb_succs bb)) f.fn_blocks /\
    (EVERY bb_well_formed f.fn_blocks ==> EVERY bb_well_formed g.fn_blocks)``

Triviality copy_row_fn_insts_append:
  fn_insts_blocks (bs ++ cs) = fn_insts_blocks bs ++ fn_insts_blocks cs
Proof
  Induct_on `bs` >> simp[fn_insts_blocks_def, APPEND_ASSOC]
QED

Triviality copy_row_inst_edit_trans:
  copy_row_inst_edit carry protected a b /\ copy_row_inst_edit carry protected b c ==>
  copy_row_inst_edit carry protected a c
Proof
  strip_tac >> gvs[] >> metis_tac[]
QED

Triviality copy_row_fn_edit_trans:
  copy_row_fn_edit carry protected f g /\ copy_row_fn_edit carry protected g h ==>
  copy_row_fn_edit carry protected f h
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- (irule (MATCH_MP
    (BETA_RULE (Q.INST [`R` |-> `copy_row_inst_edit carry protected`]
                 (INST_TYPE [alpha |-> ``:instruction``] LIST_REL_trans_same)))
    (Q.GENL [`a`, `b`, `c`] (BETA_RULE copy_row_inst_edit_trans))) >>
   goal_assum (drule_at Any) >> first_assum ACCEPT_TAC) >>
  fs[]
QED

Triviality copy_row_fn_edit_refl:
  copy_row_fn_edit carry protected f f
Proof
  simp[LIST_REL_refl]
QED

Triviality copy_row_block_succs:
  LIST_REL (copy_row_inst_edit carry protected) bb.bb_instructions next.bb_instructions ==>
  bb_succs next = bb_succs bb
Proof
  rewrite_tac [bb_succs_def, LIST_REL_EL_EQN] >>
  Cases_on `bb.bb_instructions` >> Cases_on `next.bb_instructions` >>
  simp[LAST_EL] >> strip_tac >>
  rename1 `LENGTH old_tail = LENGTH new_tail` >>
  first_x_assum (qspec_then `LENGTH old_tail` mp_tac) >> fs[]
QED

Triviality copy_row_opcode_geometry:
  copy_row_inst_edit carry protected i j ==>
  (is_terminator j.inst_opcode <=> is_terminator i.inst_opcode) /\
  (j.inst_opcode = PHI <=> i.inst_opcode = PHI)
Proof
  strip_tac >> gvs[is_terminator_def]
QED

Triviality copy_row_block_wf:
  LIST_REL (copy_row_inst_edit carry protected) bb.bb_instructions next.bb_instructions /\
  bb_well_formed bb ==> bb_well_formed next
Proof
  strip_tac >>
  qpat_x_assum `LIST_REL _ _ _` (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  `!i. i < LENGTH bb.bb_instructions ==>
     (is_terminator (EL i next.bb_instructions).inst_opcode <=>
      is_terminator (EL i bb.bb_instructions).inst_opcode) /\
     ((EL i next.bb_instructions).inst_opcode = PHI <=>
      (EL i bb.bb_instructions).inst_opcode = PHI)` by
    metis_tac[copy_row_opcode_geometry] >>
  `bb.bb_instructions <> [] /\ next.bb_instructions <> []` by
    (fs[bb_well_formed_def] >> metis_tac[LENGTH_NIL]) >>
  `PRE (LENGTH bb.bb_instructions) < LENGTH bb.bb_instructions` by
    (Cases_on `bb.bb_instructions` >> gvs[]) >>
  gvs[bb_well_formed_def, LAST_EL] >> metis_tac[]
QED

Triviality copy_row_block_edit:
  next.bb_label = bb.bb_label /\
  LIST_REL (copy_row_inst_edit carry protected) bb.bb_instructions next.bb_instructions ==>
  copy_row_fn_edit carry protected (f with fn_blocks := pre ++ [bb] ++ post)
    (f with fn_blocks := pre ++ [next] ++ post)
Proof
  BETA_TAC >> strip_tac >> drule (BETA_RULE copy_row_block_succs) >>
  drule LIST_REL_LENGTH >> strip_tac >> strip_tac >>
  simp[fn_insts_def, copy_row_fn_insts_append, fn_insts_blocks_def,
       LIST_REL_APPEND_EQ, LIST_REL_refl] >> fs[] >> strip_tac >> mp_tac (SPEC_ALL copy_row_block_wf) >> asm_simp_tac bool_ss []
QED

Triviality copy_row_edit_ids:
  LIST_REL (copy_row_inst_edit carry protected) xs ys ==>
  MAP (\i. i.inst_id) ys = MAP (\i. i.inst_id) xs
Proof
  simp[LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP] >> metis_tac[]
QED

Triviality copy_row_edit_outputs:
  LIST_REL (copy_row_inst_edit T protected) xs ys ==>
  MAP (\i. i.inst_outputs) ys = MAP (\i. i.inst_outputs) xs
Proof
  simp[LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP] >> metis_tac[]
QED

Triviality copy_row_edit_dalloca:
  LIST_REL (copy_row_inst_edit T protected) xs ys /\
  MEM i xs /\ i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs ==>
  ?j. MEM j ys /\ j.inst_opcode = DALLOCA /\ MEM v j.inst_outputs
Proof
  rw[] >> drule_all_then strip_assume_tac LIST_REL_MEM_IMP >> gvs[] >> metis_tac[]
QED

Overload copy_row_mcopy_outputs[local] = ``
  \xs. EVERY (\i. i.inst_opcode = MCOPY ==> i.inst_outputs = []) xs``

Triviality copy_row_edit_mcopy_outputs:
  LIST_REL (copy_row_inst_edit T protected) xs ys /\ copy_row_mcopy_outputs xs ==>
  copy_row_mcopy_outputs ys
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
  gvs[] >> metis_tac[]
QED

Triviality copy_row_edit_filter_defs:
  !xs ys.
    LIST_REL (copy_row_inst_edit T protected) xs ys ==>
    LIST_REL (copy_row_inst_edit T protected)
      (FILTER (\i. MEM v i.inst_outputs) xs)
      (FILTER (\i. MEM v i.inst_outputs) ys)
Proof
  Induct >- simp[] >> gen_tac >> Cases >> simp[] >>
  rpt strip_tac >> gvs[] >> IF_CASES_TAC >> gvs[]
QED

Triviality copy_row_edit_syntax:
  copy_row_fn_edit T (\v. ?i. MEM i (fn_insts f) /\
      i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs) f g /\
  pre_fmp_syntax_ok f ==> pre_fmp_syntax_ok g
Proof
  simp[pre_fmp_syntax_ok_def, EVERY_MEM] >> strip_tac >> gen_tac >> disch_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
  first_x_assum drule >> strip_tac >>
  gvs[pre_fmp_opcode_def] >>
  Cases_on `x.inst_operands` >> gvs[] >>
  rename1 `x.inst_operands = op::ops` >>
  Cases_on `ops` >> Cases_on `op` >> gvs[] >>
  rename1 `x.inst_operands = [Var v]` >>
  Cases_on `FILTER (\i. MEM v i.inst_outputs) (fn_insts f)` >> gvs[] >>
  rename1 `FILTER _ (fn_insts f) = allocation::rest` >>
  Cases_on `rest` >> gvs[] >>
  `?i. MEM i (fn_insts f) /\ i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs` by
    (`MEM allocation (FILTER (\i. MEM v i.inst_outputs) (fn_insts f))` by simp[] >>
     fs[MEM_FILTER] >> metis_tac[]) >>
  `inst.inst_operands = [Var v]` by metis_tac[] >>
  mp_tac (Q.SPECL [`fn_insts f`, `fn_insts g`]
    (Q.INST [`protected` |-> `\v. ?i. MEM i (fn_insts f) /\
         i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs`, `v` |-> `v`]
      copy_row_edit_filter_defs)) >>
  simp[] >> Cases_on `FILTER (\i. MEM v i.inst_outputs) (fn_insts g)` >> simp[] >>
  Cases_on `t` >> gvs[]
QED

Triviality copy_row_alias_excludes_dalloca:
  ssa_form live /\
  dfg_get_def (dfg_build_function live) root = SOME allocation /\
  icf_is_alloca allocation /\
  icf_collect_aliases md (dfg_build_function live) root = SOME aliases /\
  v IN aliases ==>
  ~(?i. MEM i (fn_insts live) /\ i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs)
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  drule icf_collect_aliases_ircf_alias >> strip_tac >> gvs[] >>
  qpat_x_assum `ircf_alias _ _ _` (mp_tac o ONCE_REWRITE_RULE [ircf_alias_cases]) >>
  strip_tac
  >- (drule dfg_build_function_correct >> strip_tac >>
      `i = allocation` by metis_tac[ssa_unique_output] >>
      gvs[icf_is_alloca_def]) >>
  `i = inst` by metis_tac[ssa_unique_output, MEM] >> gvs[]
QED

Triviality ircf_copy_row_successors:
  get_successors
    (i with inst_operands :=
       MAP (\op. case op of Var v => if v IN aliases then Var root else op | _ => op)
         i.inst_operands) = get_successors i
Proof
  simp[get_successors_def, MAP_MAP_o, combinTheory.o_DEF] >>
  IF_CASES_TAC >> simp[] >>
  AP_TERM_TAC >> AP_TERM_TAC >>
  irule MAP_CONG >> simp[] >> Cases >> rw[get_label_def]
QED

Triviality ircf_copy_row_step:
  ircf_try_forward ctx bb k = SOME xs /\
  ctx.icf_dfg = dfg_build_function live /\ (carry ==> ssa_form live) /\
  (carry ==> copy_row_mcopy_outputs bb.bb_instructions) /\
  (carry ==> !v. protected v ==>
    ?i. MEM i (fn_insts live) /\ i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs) ==>
  LIST_REL (copy_row_inst_edit carry protected) bb.bb_instructions xs
Proof
  strip_tac >>
  drule_then strip_assume_tac ircf_try_forward_prefix_and_copy >>
  drule_then strip_assume_tac ircf_try_forward_checks >>
  drule_then strip_assume_tac ircf_try_forward_update >>
  gvs[] >>
  `carry ==> !v. protected v ==> v NOTIN dst_aliases` by
    (rpt strip_tac >> fs[] >>
     qpat_x_assum `!v. protected v ==> _` drule >> strip_tac >>
     drule_all_then mp_tac copy_row_alias_excludes_dalloca >> simp[] >>
     metis_tac[]) >>
  simp[LIST_REL_EL_EQN, EL_MAPi] >> rpt gen_tac >> disch_tac >>
  Cases_on `n = k`
  >- (simp[mk_nop_inst_def, get_successors_def, is_terminator_def] >>
      strip_tac >> fs[EVERY_MEM] >> metis_tac[EL_MEM]) >>
  simp[] >> IF_CASES_TAC >> simp[ircf_copy_row_successors] >>
  strip_tac >>
  conj_tac
  >- (rpt strip_tac >> gvs[]) >>
  simp[MAP_EQ_CONS, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality ricf_copy_row_step:
  ricf_event_ok edit bb /\
  edit.rfe_ctx.icf_dfg = dfg_build_function live /\
  fn_inst_ids_distinct live /\ MEM bb live.fn_blocks /\
  (carry ==> copy_row_mcopy_outputs bb.bb_instructions) ==>
  LIST_REL (copy_row_inst_edit carry protected) bb.bb_instructions
    (ricf_event_apply edit bb).bb_instructions
Proof
  strip_tac >>
  drule_then strip_assume_tac ricf_event_copy_shape >>
  `ricf_block_edit bb (ricf_event_apply edit bb)` by
    (irule ricf_event_block_edit >> simp[] >> rpt strip_tac >>
     drule_all_then strip_assume_tac ricf_event_sites_function >>
     `MEM (EL i bb.bb_instructions) (fn_insts live)`
       by metis_tac[MEM_fn_insts, EL_MEM] >>
     metis_tac[fn_inst_ids_distinct_inj]) >>
  fs[ricf_block_edit_def, LIST_REL_EL_EQN] >>
  rpt gen_tac >> disch_tac >>
  `n < LENGTH bb.bb_instructions` by simp[] >>
  qpat_x_assum `LENGTH bb.bb_instructions = _` kall_tac >>
  Cases_on `n = edit.rfe_index`
  >- (gvs[ricf_event_copy_def] >>
      `carry ==> (EL edit.rfe_index bb.bb_instructions).inst_outputs = []` by
        (fs[EVERY_MEM] >> simp[EL_MEM]) >>
      simp[ricf_event_apply_def, ricf_apply_forward_def, EL_MAPi, mk_nop_inst_def,
           get_successors_def, is_terminator_def]) >>
  first_x_assum (qspec_then `n` mp_tac) >> simp[ricf_inst_edit_def] >> strip_tac >>
  Cases_on `(EL n bb.bb_instructions).inst_opcode = INVOKE`
  >- (simp[ricf_event_apply_def, ricf_apply_forward_def, EL_MAPi] >>
      IF_CASES_TAC >> simp[get_successors_def, is_terminator_def]) >>
  `(EL n bb.bb_instructions).inst_opcode = MCOPY \/
    EL n (ricf_event_apply edit bb).bb_instructions = EL n bb.bb_instructions`
    by metis_tac[] >>
  fs[] >>
  simp[ricf_event_apply_def, ricf_apply_forward_def, EL_MAPi] >>
  IF_CASES_TAC >> simp[get_successors_def, is_terminator_def]
QED

Overload copy_row_cfg[local] = ``
  \f. MAP (\bb. (bb.bb_label, bb_succs bb)) f.fn_blocks``

Triviality copy_row_cfg_labels_edges:
  copy_row_cfg g = copy_row_cfg f ==>
  fn_labels g = fn_labels f /\ fn_cfg_edge g = fn_cfg_edge f
Proof
  BETA_TAC >> strip_tac >>
  conj_tac
  >- (qpat_x_assum `MAP _ _ = _`
        (mp_tac o AP_TERM ``MAP (FST : string # string list -> string)``) >>
      simp[fn_labels_def, MAP_MAP_o, combinTheory.o_DEF]) >>
  `!h a b. fn_cfg_edge h a b <=>
     ?ss. MEM (a,ss) (copy_row_cfg h) /\ MEM b ss` by
    (simp[fn_cfg_edge_def, MEM_MAP] >> metis_tac[]) >>
  asm_simp_tac bool_ss [FUN_EQ_THM]
QED

Triviality copy_row_edit_wf:
  copy_row_fn_edit carry protected f g /\ wf_function f ==> wf_function g
Proof
  BETA_TAC >> strip_tac >>
  drule_then strip_assume_tac (BETA_RULE copy_row_cfg_labels_edges) >>
  fs[wf_function_def] >>
  rpt conj_tac
  >- (fs[fn_has_entry_def, fn_labels_def] >>
      metis_tac[MAP_EQ_NIL])
  >- fs[EVERY_MEM]
  >- (fs[fn_succs_closed_def] >> rpt strip_tac >>
      `fn_cfg_edge g bb.bb_label succ` by
        (pure_rewrite_tac [fn_cfg_edge_def] >> qexists_tac `bb` >> simp[]) >>
      metis_tac[fn_cfg_edge_def]) >>
  mp_tac (Q.INST [`xs` |-> `fn_insts f`, `ys` |-> `fn_insts g`] copy_row_edit_ids) >>
  BETA_TAC >> simp[] >>
  fs[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id]
QED

Triviality copy_row_cfg_entry:
  fn_labels g = fn_labels f ==> fn_entry_label g = fn_entry_label f
Proof
  fs[fn_labels_def, fn_entry_label_def, entry_block_def] >>
  Cases_on `g.fn_blocks` >> Cases_on `f.fn_blocks` >> gvs[]
QED

Triviality copy_row_same_cfg_reachable:
  MAP (\bb. (bb.bb_label, bb_succs bb)) g.fn_blocks =
  MAP (\bb. (bb.bb_label, bb_succs bb)) f.fn_blocks /\
  all_reachable f ==>
  all_reachable g
Proof
  strip_tac >> drule_then strip_assume_tac (BETA_RULE copy_row_cfg_labels_edges) >>
  drule_all_then assume_tac copy_row_cfg_entry >>

  irule cfg_preserves_all_reachable >> qexists_tac `f` >> simp[]
QED

Triviality copy_row_use_available:
  def_dominates_uses f /\ MEM bb f.fn_blocks /\
  i < LENGTH bb.bb_instructions /\ (EL i bb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL i bb.bb_instructions).inst_operands ==>
  def_available_at f bb (SOME (EL i bb.bb_instructions)) v
Proof
  simp[def_dominates_uses_def] >> strip_tac >>
  first_x_assum (qspecl_then [`bb`, `EL i bb.bb_instructions`] mp_tac) >>
  simp[EL_MEM]
QED

Overload copy_row_block_uses[local] = ``
  \f bb xs.
    (!i. i < LENGTH xs /\ (EL i xs).inst_opcode = PHI ==>
      EL i xs = EL i bb.bb_instructions) /\
    (!i v. i < LENGTH xs /\ (EL i xs).inst_opcode <> PHI /\
      MEM (Var v) (EL i xs).inst_operands ==>
      def_available_at f bb (SOME (EL i bb.bb_instructions)) v)``

Triviality copy_row_root_use_available:
  wf_function f /\ wf_ssa f /\ all_reachable f /\ MEM bb f.fn_blocks /\
  k <= n /\ n < LENGTH bb.bb_instructions /\
  (EL k bb.bb_instructions).inst_opcode <> PHI /\
  MEM (Var v) (EL k bb.bb_instructions).inst_operands /\
  icf_assign_root (icf_multi_defined_vars f) (dfg_build_function f) visited v = SOME root ==>
  def_available_at f bb (SOME (EL n bb.bb_instructions)) root
Proof
  strip_tac >>
  `fn_defs_reach_uses f` by metis_tac[wf_ssa_defs_reach_uses] >>
  `fn_inst_ids_distinct f` by metis_tac[wf_function_def] >>
  drule_all_then assume_tac icf_assign_root_available_at_later_inst >>
  irule def_on_all_paths_available >> fs[wf_ssa_def, all_reachable_def]
QED

Triviality copy_row_edit_uses:
  wf_function f /\ wf_ssa f /\ all_reachable f /\ MEM bb f.fn_blocks /\
  LIST_REL (copy_row_inst_edit T protected) bb.bb_instructions xs /\
  k < LENGTH bb.bb_instructions /\ (EL k bb.bb_instructions).inst_opcode = MCOPY /\
  (!i. i < LENGTH xs /\ (EL i xs).inst_opcode = PHI ==> EL i xs = EL i bb.bb_instructions) /\
  (!v. source = Var v ==>
    MEM (Var v) (EL k bb.bb_instructions).inst_operands \/
    ?src. MEM (Var src) (EL k bb.bb_instructions).inst_operands /\
      icf_assign_root (icf_multi_defined_vars f) (dfg_build_function f) {} src = SOME v) /\
  (!i v. i < LENGTH xs /\ MEM (Var v) (EL i xs).inst_operands ==>
    MEM (Var v) (EL i bb.bb_instructions).inst_operands \/ k < i /\ source = Var v) ==>
  copy_row_block_uses f bb xs
Proof
  BETA_TAC >> strip_tac >> conj_tac >- simp[] >>
  rpt strip_tac >>
  `i < LENGTH bb.bb_instructions` by metis_tac[LIST_REL_LENGTH] >>
  qpat_x_assum `!i v. _` (qspecl_then [`i`, `v`] mp_tac) >> simp[] >>
  strip_tac
  >- (irule copy_row_use_available >> fs[wf_ssa_def] >>
      fs[LIST_REL_EL_EQN] >>
      qpat_x_assum `!n. _ ==> (EL n xs).inst_id = _ /\ _` (qspec_then `i` mp_tac) >>
      simp[] >> strip_tac >> gvs[]) >>
  qpat_x_assum `!v. source = Var v ==> _` (qspec_then `v` mp_tac) >>
  simp[] >> strip_tac
  >- (irule copy_row_root_use_available >> simp[] >>
      qexistsl [`k`, `v`, `{v}`] >>
      fs[wf_ssa_def, icf_multi_defined_vars_ssa, Once icf_assign_root_def]) >>
  irule copy_row_root_use_available >> simp[] >>
  qexistsl [`k`, `src`, `{}`] >> simp[]
QED

Triviality ircf_copy_row_uses:
  ircf_try_forward ctx bb k = SOME xs /\
  ctx.icf_dfg = dfg_build_function f /\ ctx.icf_multi_defined = {} /\
  wf_function f /\ wf_ssa f /\ all_reachable f /\ MEM bb f.fn_blocks /\
  LIST_REL (copy_row_inst_edit T protected) bb.bb_instructions xs ==>
  copy_row_block_uses f bb xs
Proof
  BETA_TAC >> strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  drule_all_then strip_assume_tac ircf_forwarded_operands >>
  irule (Q.INST [`k` |-> `k`, `protected` |-> `protected`, `source` |-> `Var root`] copy_row_edit_uses) >>
  fs[wf_ssa_def, icf_multi_defined_vars_ssa] >> metis_tac[]
QED

Triviality ricf_copy_row_uses:
  ricf_event_ok edit bb /\ edit.rfe_ctx.icf_dfg = dfg_build_function f /\
  edit.rfe_ctx.icf_multi_defined = {} /\
  wf_function f /\ wf_ssa f /\ all_reachable f /\ MEM bb f.fn_blocks /\
  LIST_REL (copy_row_inst_edit T protected) bb.bb_instructions
    (ricf_event_apply edit bb).bb_instructions ==>
  copy_row_block_uses f bb (ricf_event_apply edit bb).bb_instructions
Proof
  BETA_TAC >> strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  drule_all_then strip_assume_tac ricf_forwarded_operands >>
  mp_tac (Q.INST [`k` |-> `edit.rfe_index`, `protected` |-> `protected`,
    `xs` |-> `(ricf_event_apply edit bb).bb_instructions`,
    `source` |-> `ricf_event_source edit bb`] copy_row_edit_uses) >>
  fs[wf_ssa_def, icf_multi_defined_vars_ssa] >> metis_tac[]
QED

Overload copy_row_ssa_block[local] = ``
  \f bb next.
    next.bb_label = bb.bb_label /\
    (!i v. MEM i bb.bb_instructions /\ MEM v i.inst_outputs ==>
      ?j. MEM j next.bb_instructions /\ MEM v j.inst_outputs) /\
    (!i. MEM i next.bb_instructions /\ i.inst_opcode = PHI ==> MEM i bb.bb_instructions) /\
    (!n v. n < LENGTH next.bb_instructions /\
      (EL n next.bb_instructions).inst_opcode <> PHI /\
      MEM (Var v) (EL n next.bb_instructions).inst_operands ==>
      (?db di. MEM db f.fn_blocks /\ MEM di db.bb_instructions /\
        MEM v di.inst_outputs /\ db.bb_label <> bb.bb_label /\
        fn_dominates f db.bb_label bb.bb_label) \/
      (?j. j < n /\ MEM v (EL j next.bb_instructions).inst_outputs))``

Triviality copy_row_ssa_block_transport:
  wf_function f /\ MEM bb f.fn_blocks /\ next.bb_label = bb.bb_label /\
  LIST_REL (copy_row_inst_edit T protected) bb.bb_instructions next.bb_instructions /\
  copy_row_block_uses f bb next.bb_instructions ==>
  copy_row_ssa_block f bb next
Proof
  simp[] >> strip_tac >> rpt conj_tac
  >- (rpt strip_tac >> drule_all LIST_REL_MEM_IMP >> simp[] >> metis_tac[])
  >- (rpt strip_tac >>
      qpat_x_assum `MEM i next.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      res_tac >> gvs[] >> drule LIST_REL_LENGTH >> strip_tac >> simp[EL_MEM]) >>
  rpt strip_tac >>
  qpat_x_assum `!i v. _` (qspecl_then [`n`,`v`] mp_tac) >> simp[] >>
  simp[def_available_at_def] >> strip_tac >>
  Cases_on `def_bb.bb_label = bb.bb_label`
  >- (`def_bb = bb` by metis_tac[same_label_same_block] >> gvs[] >>
      `j = n` by
        (drule LIST_REL_LENGTH >> strip_tac >>
         metis_tac[inst_ids_el_eq, wf_function_def]) >>
      fs[] >> disj2_tac >> qexists_tac `i` >>
      qpat_x_assum `LIST_REL _ _ _` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
      simp[] >> strip_tac >>
      first_x_assum (qspec_then `i` mp_tac) >> simp[] >>
      strip_tac >> gvs[]) >>
  metis_tac[]
QED

Triviality copy_row_update_dominance:
  f.fn_blocks = pre ++ [bb] ++ post /\
  g = f with fn_blocks := pre ++ [bb with bb_instructions := xs] ++ post /\
  copy_row_fn_edit T protected f g /\
  LIST_REL (copy_row_inst_edit T protected) bb.bb_instructions xs /\
  copy_row_block_uses f bb xs /\
  wf_function f /\ def_dominates_uses f /\ all_reachable f ==>
  def_dominates_uses g
Proof
  BETA_TAC >> strip_tac >>
  drule_then strip_assume_tac (BETA_RULE copy_row_cfg_labels_edges) >>
  drule_then assume_tac copy_row_cfg_entry >>
  irule block_transport_def_dominates_uses >> qexists_tac `f` >> simp[] >>
  `!b. MEM b f.fn_blocks ==> copy_row_ssa_block f b b` by
    (gen_tac >> disch_tac >>
     mp_tac (Q.INST [`bb` |-> `b`, `next` |-> `b`] copy_row_ssa_block_transport) >>
     simp[LIST_REL_refl] >> metis_tac[copy_row_use_available]) >>
  `MEM bb f.fn_blocks` by simp[MEM_APPEND] >>
  `copy_row_ssa_block f bb (bb with bb_instructions := xs)` by
    (mp_tac (Q.INST [`next` |-> `bb with bb_instructions := xs`]
      copy_row_ssa_block_transport) >>
     impl_tac >- gvs[] >>
     disch_then ACCEPT_TAC) >>
  qabbrev_tac `rel = copy_row_ssa_block f` >>
  `LIST_REL rel f.fn_blocks g.fn_blocks` suffices_by simp[Abbr `rel`] >>
  `!b. MEM b f.fn_blocks ==> rel b b` by
    (qpat_x_assum `!b. MEM b f.fn_blocks ==> copy_row_ssa_block f b b` mp_tac >>
     simp[Abbr `rel`]) >>
  `rel bb (bb with bb_instructions := xs)` by
    (simp_tac bool_ss [Abbr `rel`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `LIST_REL rel pre pre /\ LIST_REL rel post post` by
    (simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
     first_x_assum irule >> simp[MEM_APPEND, EL_MEM]) >>
  simp[LIST_REL_APPEND_EQ]
QED

Overload copy_row_live[local] = ``
  \carry protected (live:ir_function) ctx.
    ctx.icf_dfg = dfg_build_function live /\ fn_inst_ids_distinct live /\
    (carry ==>
      ssa_form live /\ copy_row_mcopy_outputs (fn_insts live) /\
      wf_function live /\ ctx.icf_multi_defined = {} /\
      (all_reachable live ==> def_dominates_uses live) /\
      (!v. protected v ==>
        ?i. MEM i (fn_insts live) /\ i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs))``

Triviality copy_row_live_next:
  copy_row_live carry protected f ctx /\ copy_row_fn_edit carry protected f g /\
  next.icf_dfg = dfg_build_function g /\ next.icf_multi_defined = ctx.icf_multi_defined /\
  (carry /\ all_reachable g ==> def_dominates_uses g) ==>
  copy_row_live carry protected g next
Proof
  BETA_TAC >> strip_tac >>
  `MAP (\i. i.inst_id) (fn_insts g) = MAP (\i. i.inst_id) (fn_insts f)` by
    (mp_tac (Q.INST [`xs` |-> `fn_insts f`, `ys` |-> `fn_insts g`] copy_row_edit_ids) >>
     BETA_TAC >> asm_simp_tac bool_ss []) >>
  `fn_inst_ids_distinct g` by fs[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id] >>
  simp[] >> strip_tac >> gvs[] >>
  drule_then assume_tac (SIMP_RULE (srw_ss()) [] copy_row_edit_outputs) >>
  fs[ssa_form_def] >>
  `wf_function g` by
    (mp_tac (Q.INST [`carry` |-> `T`, `protected` |-> `protected`] copy_row_edit_wf) >> simp[]) >>
  simp[] >>
  conj_tac >- metis_tac[SIMP_RULE (srw_ss()) [] copy_row_edit_mcopy_outputs] >>
  rpt strip_tac >> res_tac >> metis_tac[SIMP_RULE (srw_ss()) [] copy_row_edit_dalloca]
QED

Overload copy_row_edit_step[local] = ``
  \edit f pre post (changed,ctx,bb) k.
    if k >= LENGTH bb.bb_instructions then (changed,ctx,bb)
    else if (EL k bb.bb_instructions).inst_opcode <> MCOPY then (changed,ctx,bb)
    else
      case edit ctx (f with fn_blocks := pre ++ [bb] ++ post) bb k of
        NONE => (changed,ctx,bb)
      | SOME xs =>
          let next = bb with bb_instructions := xs in
          (T,ctx with icf_dfg := dfg_build_function
             (f with fn_blocks := pre ++ [next] ++ post),next)``

Overload copy_row_edit_ok[local] = ``
  \carry protected edit.
    !ctx live bb k xs.
      copy_row_live carry protected live ctx /\ MEM bb live.fn_blocks /\
      edit ctx live bb k = SOME xs ==>
      LIST_REL (copy_row_inst_edit carry protected) bb.bb_instructions xs /\
      (carry /\ all_reachable live ==> copy_row_block_uses live bb xs)``

Triviality copy_row_step_live:
  copy_row_edit_ok carry protected edit /\
  copy_row_live carry protected (f with fn_blocks := pre ++ [bb] ++ post) ctx /\
  copy_row_edit_step edit f pre post (c,ctx,bb) k = (c',ctx',bb') ==>
  copy_row_live carry protected (f with fn_blocks := pre ++ [bb'] ++ post) ctx' /\
  copy_row_fn_edit carry protected (f with fn_blocks := pre ++ [bb] ++ post)
    (f with fn_blocks := pre ++ [bb'] ++ post)
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `copy_row_edit_step _ _ _ _ _ _ = _` mp_tac >>
  simp[LET_THM, pairTheory.UNCURRY] >>
  IF_CASES_TAC >- (simp[] >> strip_tac >> gvs[LIST_REL_refl]) >>
  IF_CASES_TAC >- (simp[] >> strip_tac >> gvs[LIST_REL_refl]) >>
  Cases_on `edit ctx (f with fn_blocks := pre ++ [bb] ++ post) bb k`
  >- (simp[] >> strip_tac >> gvs[LIST_REL_refl]) >>
  simp[] >> strip_tac >> gvs[] >>
  qabbrev_tac `live = f with fn_blocks := pre ++ [bb] ++ post` >>
  `MEM bb live.fn_blocks` by simp[Abbr `live`] >>
  qpat_x_assum `!ctx live bb k xs. _`
    (qspecl_then [`ctx`, `live`, `bb`, `k`, `x`] mp_tac) >>
  simp_tac bool_ss [] >> impl_tac >- simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `copy_row_fn_edit carry protected live
      (f with fn_blocks := pre ++ [bb with bb_instructions := x] ++ post)` by
    (mp_tac (Q.INST [`next` |-> `bb with bb_instructions := x`] copy_row_block_edit) >>
     fs[Abbr `live`]) >>
  conj_tac
  >- (qabbrev_tac `updated = f with fn_blocks := pre ++ [bb with bb_instructions := x] ++ post` >>
      `carry /\ all_reachable updated ==> def_dominates_uses updated` by
        (strip_tac >>
         `all_reachable live` by metis_tac[copy_row_same_cfg_reachable] >>
         mp_tac (Q.INST [`f` |-> `live`, `g` |-> `updated`, `xs` |-> `x`]
           copy_row_update_dominance) >> gvs[Abbr `live`, Abbr `updated`]) >>
      mp_tac (Q.INST [`f` |-> `live`, `g` |-> `updated`,
        `next` |-> `ctx with icf_dfg := dfg_build_function updated`] copy_row_live_next) >>
      simp[] >> metis_tac[]) >>
  fs[Abbr `live`]
QED

Triviality copy_row_block_fold:
  !ks c ctx bb c' ctx' bb'.
    copy_row_edit_ok carry protected edit /\
    copy_row_live carry protected (f with fn_blocks := pre ++ [bb] ++ post) ctx /\
    FOLDL (copy_row_edit_step edit f pre post) (c,ctx,bb) ks = (c',ctx',bb') ==>
    copy_row_live carry protected (f with fn_blocks := pre ++ [bb'] ++ post) ctx' /\
    copy_row_fn_edit carry protected (f with fn_blocks := pre ++ [bb] ++ post)
      (f with fn_blocks := pre ++ [bb'] ++ post)
Proof
  Induct >- simp[LIST_REL_refl] >>
  pure_rewrite_tac[FOLDL] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `copy_row_edit_step edit f pre post (c,ctx,bb) h` >>
  PairCases_on `r` >>
  rename1 `copy_row_edit_step _ _ _ _ (_,_,_) _ = (changed,mid_ctx,mid)` >>
  `copy_row_live carry protected (f with fn_blocks := pre ++ [mid] ++ post) mid_ctx /\
    copy_row_fn_edit carry protected (f with fn_blocks := pre ++ [bb] ++ post)
      (f with fn_blocks := pre ++ [mid] ++ post)` by
    (mp_tac (Q.INST [`c'` |-> `changed`, `ctx'` |-> `mid_ctx`, `bb'` |-> `mid`,
                    `k` |-> `h`] copy_row_step_live) >>
     impl_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     BETA_TAC >> disch_then ACCEPT_TAC) >>
  first_x_assum (qspecl_then [`changed`, `mid_ctx`, `mid`, `c'`, `ctx'`, `bb'`] mp_tac) >>
  impl_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> strip_tac >> conj_tac >- simp[] >>
  mp_tac (Q.INST [`f` |-> `f with fn_blocks := pre ++ [bb] ++ post`,
                  `g` |-> `f with fn_blocks := pre ++ [mid] ++ post`,
                  `h` |-> `f with fn_blocks := pre ++ [bb'] ++ post`]
        copy_row_fn_edit_trans) >> BETA_TAC >> asm_simp_tac bool_ss []
QED

Overload copy_row_visit_block[local] = ``
  \edit ctx f pre post bb.
    FOLDL (copy_row_edit_step edit f pre post) (F,ctx,bb)
      (COUNT_LIST (LENGTH bb.bb_instructions))``

Overload copy_row_visit_fn[local] = ``
  \visit f.
    FOLDL (\(changed,ctx,pre) k.
      (\(c,next,bb). (changed \/ c,next,pre ++ [bb]))
        (visit ctx f pre (DROP (k + 1) f.fn_blocks) (EL k f.fn_blocks)))``

Overload copy_row_visit_ok[local] = ``
  \carry protected visit f.
    !ctx pre post bb c next bb'.
      copy_row_live carry protected (f with fn_blocks := pre ++ [bb] ++ post) ctx /\
      visit ctx f pre post bb = (c,next,bb') ==>
      copy_row_live carry protected (f with fn_blocks := pre ++ [bb'] ++ post) next /\
      copy_row_fn_edit carry protected (f with fn_blocks := pre ++ [bb] ++ post)
        (f with fn_blocks := pre ++ [bb'] ++ post)``

Triviality copy_row_fn_fold:
  !n changed ctx pre.
    copy_row_visit_ok carry protected visit f /\
    copy_row_live carry protected f init /\ n <= LENGTH f.fn_blocks /\
    copy_row_visit_fn visit f (F,init,[]) (COUNT_LIST n) = (changed,ctx,pre) ==>
    copy_row_live carry protected (f with fn_blocks := pre ++ DROP n f.fn_blocks) ctx /\
    copy_row_fn_edit carry protected f (f with fn_blocks := pre ++ DROP n f.fn_blocks)
Proof
  Induct
  >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      qpat_x_assum `copy_row_visit_fn _ _ _ _ = _` mp_tac >>
      simp_tac bool_ss [COUNT_LIST_SNOC, FOLDL, pairTheory.PAIR_EQ] >>
      strip_tac >>
      qpat_x_assum `[] = pre` (SUBST_ALL_TAC o SYM) >>
      qpat_x_assum `init = ctx` (SUBST_ALL_TAC o SYM) >>
      simp_tac (srw_ss()) [LIST_REL_refl] >>
      BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  pure_rewrite_tac[COUNT_LIST_SNOC, FOLDL_SNOC] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `copy_row_visit_fn visit f (F,init,[]) (COUNT_LIST n)` >>
  PairCases_on `r` >>
  rename1 `copy_row_visit_fn _ _ _ _ = (old_changed,old_ctx,old_pre)` >>
  `n < LENGTH f.fn_blocks /\ n <= LENGTH f.fn_blocks` by decide_tac >>
  first_x_assum (qspecl_then [`old_changed`, `old_ctx`, `old_pre`] mp_tac) >>
  impl_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac >>
               (REFL_TAC ORELSE first_assum ACCEPT_TAC)) >>
  drule_then (fn th => PURE_ONCE_REWRITE_TAC [th]) DROP_EL_CONS >>
  strip_tac >>
  Cases_on `visit old_ctx f old_pre (DROP (n + 1) f.fn_blocks) (EL n f.fn_blocks)` >>
  PairCases_on `r` >>
  rename1 `visit _ _ _ _ _ = (mark,next,bb)` >>
  qpat_assum `visit old_ctx f old_pre _ _ = _` (fn step =>
    qpat_x_assum `_ = (changed,ctx,pre)`
      (strip_assume_tac o SIMP_RULE bool_ss [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND, pairTheory.PAIR_EQ, step])) >>
  qpat_x_assum `!ctx pre post bb c next bb'. _`
    (qspecl_then [`old_ctx`, `old_pre`, `DROP (n + 1) f.fn_blocks`, `EL n f.fn_blocks`,
                  `mark`, `next`, `bb`] mp_tac) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND, arithmeticTheory.ADD1] >>
  impl_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  qpat_x_assum `old_pre ++ [bb] = pre` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `next = ctx` (SUBST_ALL_TAC o SYM) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
  conj_tac >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [
    `g` |-> `f with fn_blocks := old_pre ++ EL n f.fn_blocks :: DROP (n + 1) f.fn_blocks`,
    `h` |-> `f with fn_blocks := old_pre ++ bb :: DROP (n + 1) f.fn_blocks`]
      copy_row_fn_edit_trans) >>
  BETA_TAC >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Triviality copy_row_visit_ok_from_edit:
  copy_row_edit_ok carry protected edit ==>
  copy_row_visit_ok carry protected (copy_row_visit_block edit) f
Proof
  BETA_TAC >> disch_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`COUNT_LIST (LENGTH bb.bb_instructions)`, `F`, `ctx`, `bb`,
        `c`, `next`, `bb'`] copy_row_block_fold) >>
  impl_tac >- (BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> disch_then ACCEPT_TAC
QED

Overload ircf_copy_row_edit[local] = ``\ctx live bb k. ircf_try_forward ctx bb k``

Overload ricf_copy_row_edit[local] = ``
  \rule ctx live bb k.
    OPTION_MAP (\(src,sites).
      ricf_apply_forward bb.bb_instructions k
        (case src of SOME v => Var v | NONE => EL 1 (EL k bb.bb_instructions).inst_operands)
        sites)
      (ricf_try_forward rule ctx live bb k)``

Triviality ircf_copy_row_edit_ok:
  copy_row_edit_ok carry protected ircf_copy_row_edit
Proof
  simp[] >> rpt gen_tac >> strip_tac >>
  `carry ==> copy_row_mcopy_outputs bb.bb_instructions` by
    (strip_tac >> fs[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  mp_tac (SIMP_RULE (srw_ss()) [] ircf_copy_row_step) >>
  simp[] >> strip_tac >> strip_tac >> gvs[] >>
  mp_tac (Q.INST [`f` |-> `live`] ircf_copy_row_uses) >> simp[wf_ssa_def]
QED

Triviality ricf_copy_row_edit_ok:
  copy_row_edit_ok carry protected (ricf_copy_row_edit rule)
Proof
  simp[AllCaseEqs(), PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
  PairCases_on `z` >> fs[] >>
  `carry ==> copy_row_mcopy_outputs bb.bb_instructions` by
    (strip_tac >> fs[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  qabbrev_tac `e = <|rfe_ctx := ctx; rfe_rule := rule; rfe_live_fn := live;
           rfe_index := k; rfe_source := z0; rfe_sites := z1|>` >>
  `ricf_event_ok e bb /\ e.rfe_ctx = ctx` by simp[Abbr `e`, ricf_event_ok_def] >>
  `(ricf_event_apply e bb).bb_instructions =
       ricf_apply_forward bb.bb_instructions k
         (case z0 of NONE => EL 1 (EL k bb.bb_instructions).inst_operands | SOME v => Var v) z1` by
    simp[Abbr `e`, ricf_event_apply_def, ricf_event_source_def] >>
  mp_tac (Q.INST [`edit` |-> `e`] ricf_copy_row_step) >>
  simp[PULL_EXISTS] >> strip_tac >> simp[PULL_EXISTS] >>
  strip_tac >> gvs[PULL_EXISTS] >>
  mp_tac (Q.INST [`edit` |-> `e`, `f` |-> `live`] ricf_copy_row_uses) >>
  simp[wf_ssa_def, PULL_EXISTS]
QED

Triviality copy_row_visit_all:
  copy_row_visit_ok carry protected visit f /\ copy_row_live carry protected f init /\
  copy_row_visit_fn visit f (F,init,[]) (COUNT_LIST (LENGTH f.fn_blocks)) =
    (changed,ctx,bbs) ==>
  copy_row_live carry protected (f with fn_blocks := bbs) ctx /\
  copy_row_fn_edit carry protected f (f with fn_blocks := bbs)
Proof
  mp_tac (Q.SPECL [`LENGTH f.fn_blocks`, `changed`, `ctx`, `bbs`] copy_row_fn_fold) >>
  REWRITE_TAC [DROP_LENGTH_NIL, APPEND_NIL, arithmeticTheory.LESS_EQ_REFL]
QED

Triviality ircf_copy_row_visit:
  ircf_transform_block = copy_row_visit_block ircf_copy_row_edit
Proof
  simp[FUN_EQ_THM, ircf_transform_block_def, LET_THM]
QED

Triviality ricf_copy_row_visit:
  ricf_pass_block rule = copy_row_visit_block (ricf_copy_row_edit rule)
Proof
  simp[FUN_EQ_THM, ricf_pass_block_def, LET_THM] >> rpt gen_tac >>
  AP_THM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
  simp[FUN_EQ_THM, pairTheory.FORALL_PROD] >> rpt strip_tac >>
  Cases_on `ricf_try_forward rule ctx (f with fn_blocks := pre ++ [bb] ++ post) bb k` >>
  simp[] >> PairCases_on `x` >> simp[]
QED

Triviality copy_row_visit_edit_result:
  copy_row_edit_ok carry protected edit /\ copy_row_live carry protected f init /\
  copy_row_visit_fn (copy_row_visit_block edit) f (F,init,[]) (COUNT_LIST (LENGTH f.fn_blocks)) =
    (changed,ctx,bbs) ==>
  copy_row_live carry protected (f with fn_blocks := bbs) ctx /\
  copy_row_fn_edit carry protected f (f with fn_blocks := bbs)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`visit` |-> `copy_row_visit_block edit`] copy_row_visit_all) >>
  impl_tac
  >- (conj_tac >- (mp_tac copy_row_visit_ok_from_edit >> BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
                   impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC) >>
      BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> disch_then ACCEPT_TAC
QED

Triviality copy_row_live_result:
  copy_row_live carry protected g ctx /\ copy_row_fn_edit carry protected f g ==>
  copy_row_fn_edit carry protected f g /\ (carry /\ all_reachable f ==> wf_ssa g)
Proof
  BETA_TAC >> strip_tac >> simp[wf_ssa_def] >> strip_tac >>
  `all_reachable g` by metis_tac[copy_row_same_cfg_reachable] >>
  fs[]
QED

Triviality ircf_copy_row_fn_edit:
  copy_row_live carry protected f (icf_build_ctx meta fns rma f) ==>
  copy_row_fn_edit carry protected f (ircf_transform_function meta fns rma f) /\
  (carry /\ all_reachable f ==> wf_ssa (ircf_transform_function meta fns rma f))
Proof
  pure_rewrite_tac[ircf_transform_function_def, ircf_copy_row_visit, LET_THM] >> BETA_TAC >>
  Cases_on `copy_row_visit_fn (copy_row_visit_block ircf_copy_row_edit) f
              (F,icf_build_ctx meta fns rma f,[]) (COUNT_LIST (LENGTH f.fn_blocks))` >>
  PairCases_on `r` >>
  rename1 `copy_row_visit_fn _ _ _ _ = (changed,ctx,bbs)` >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [LET_THM, pairTheory.UNCURRY]) >>
  asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY, pairTheory.SND] >> disch_tac >>
  mp_tac (Q.INST [`edit` |-> `ircf_copy_row_edit`, `init` |-> `icf_build_ctx meta fns rma f`]
    copy_row_visit_edit_result) >>
  impl_tac
  >- (conj_tac >- (ACCEPT_TAC ircf_copy_row_edit_ok) >>
      BETA_TAC >> RULE_ASSUM_TAC (SIMP_RULE bool_ss [LET_THM, pairTheory.UNCURRY] o BETA_RULE) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY]) >>
  disch_then (mp_tac o MATCH_MP (BETA_RULE copy_row_live_result)) >>
  simp_tac bool_ss [LET_THM]
QED

Triviality ricf_copy_row_fn_step:
  copy_row_live carry protected f ctx /\ ricf_function_step rule ctx f = (c,next,g) ==>
  copy_row_live carry protected g next /\ copy_row_fn_edit carry protected f g
Proof
  pure_rewrite_tac[ricf_function_step_def, ricf_copy_row_visit, LET_THM] >> BETA_TAC >>
  Cases_on `copy_row_visit_fn (copy_row_visit_block (ricf_copy_row_edit rule)) f
             (F,ctx,[]) (COUNT_LIST (LENGTH f.fn_blocks))` >>
  PairCases_on `r` >>
  rename1 `copy_row_visit_fn _ _ _ _ = (changed,st,bbs)` >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [LET_THM, pairTheory.UNCURRY]) >>
  asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND,
    pairTheory.PAIR_EQ] >> strip_tac >>
  gvs[] >>
  mp_tac (Q.INST [`edit` |-> `ricf_copy_row_edit rule`, `init` |-> `ctx`,
                  `changed` |-> `c`, `ctx` |-> `next`] copy_row_visit_edit_result) >>
  impl_tac
  >- (conj_tac >- ACCEPT_TAC ricf_copy_row_edit_ok >>
      conj_tac
      >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      BETA_TAC >> asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY]) >>
  simp[]
QED

Triviality ricf_copy_row_fn_edit:
  copy_row_live carry protected f (icf_build_ctx meta fns rma f) ==>
  copy_row_fn_edit carry protected f (ricf_transform_function rule meta fns rma f) /\
  (carry /\ all_reachable f ==> wf_ssa (ricf_transform_function rule meta fns rma f))
Proof
  simp[ricf_transform_function_def] >> disch_tac >>
  qmatch_goalsub_abbrev_tac `OWHILE guard advance start` >>
  Cases_on `OWHILE guard advance start` >- fs[LIST_REL_refl, wf_ssa_def] >>
  PairCases_on `x` >> simp[] >>
  mp_tac (OWHILE_INV_IND
    |> INST_TYPE [alpha |-> ``:bool # icf_ctx # ir_function``]
    |> Q.INST [`P` |-> `\(c,ctx,g). copy_row_live carry protected g ctx /\ copy_row_fn_edit carry protected f g`]
    |> Q.SPECL [`guard`, `advance`, `start`]) >>
  impl_tac
  >- (conj_tac >- fs[Abbr `start`, LIST_REL_refl] >>
      simp[Abbr `advance`, pairTheory.FORALL_PROD] >>
      rpt gen_tac >> strip_tac >>
      rename1 `old_ctx.icf_dfg = dfg_build_function old_fn` >>
      Cases_on `ricf_function_step rule old_ctx old_fn` >> PairCases_on `r` >>
      rename1 `ricf_function_step rule old_ctx old_fn = (changed,ctx,g)` >>
      drule_all_then strip_assume_tac (SIMP_RULE (srw_ss()) [] ricf_copy_row_fn_step) >>
      simp[] >>
      mp_tac (Q.INST [`g` |-> `old_fn`, `h` |-> `g`] copy_row_fn_edit_trans) >> simp[]) >>
  disch_then (qspec_then `(x0,x1,x2)` mp_tac) >>
  simp_tac bool_ss [pairTheory.UNCURRY] >> simp[] >>
  strip_tac >>
  mp_tac (Q.INST [`g` |-> `x2`, `ctx` |-> `x1`] copy_row_live_result) >> simp[]
QED

Overload copy_row_protected[local] = ``
  \f v. ?i. MEM i (fn_insts f) /\ i.inst_opcode = DALLOCA /\ MEM v i.inst_outputs``

Triviality copy_row_live_init:
  o1_fn_shape_at ShapeO2 input_ctx f /\ wf_ssa f ==>
  copy_row_live T (copy_row_protected f) f (icf_build_ctx meta fns rma f)
Proof
  simp[icf_build_ctx_def, o1_fn_shape_at_def, wf_ssa_def, icf_multi_defined_vars_ssa] >>
  simp[wf_function_def] >>
  strip_tac >> simp[EVERY_MEM] >> rpt strip_tac >>
  drule fn_insts_mem_block >> strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  qpat_x_assum `inst_wf i` mp_tac >>
  asm_rewrite_tac[inst_wf_def, opcode_case_def] >> simp[]
QED

Triviality ircf_copy_row_step_edit:
  fn_pass_step rp (CFP_Simple VP_InternalReturnCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f ==>
  copy_row_fn_edit T (copy_row_protected f) f out.fpo_function /\
  (all_reachable f ==> wf_ssa out.fpo_function)
Proof
  strip_tac >> drule_all copy_row_live_init >>
  strip_tac >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  mp_tac (Q.INST [`carry` |-> `T`, `protected` |-> `copy_row_protected f`,
    `meta` |-> `icf_fn_meta_of unit.cu_context`,
    `fns` |-> `unit.cu_context.ctx_functions`,
    `rma` |-> `readonly_mem_analyze unit.cu_context`]
    ircf_copy_row_fn_edit) >> simp[]
QED

Triviality ricf_copy_row_step_edit:
  fn_pass_step rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f ==>
  copy_row_fn_edit T (copy_row_protected f) f out.fpo_function /\
  (all_reachable f ==> wf_ssa out.fpo_function)
Proof
  strip_tac >> drule_all copy_row_live_init >>
  strip_tac >>
  gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  mp_tac (Q.INST [`carry` |-> `T`, `protected` |-> `copy_row_protected f`,
    `meta` |-> `icf_fn_meta_of unit.cu_context`,
    `fns` |-> `unit.cu_context.ctx_functions`,
    `rma` |-> `readonly_mem_analyze unit.cu_context`]
    ricf_copy_row_fn_edit |> Q.INST [
      `rule` |-> `copyForwardingBlockDefs$icf_pin_block unit.cu_context.ctx_functions`]) >> simp[]
QED

Triviality copy_row_edit_add:
  copy_row_fn_edit T protected f g /\ EVERY copy_row_add_ok (fn_insts f) ==>
  EVERY copy_row_add_ok (fn_insts g)
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
  gvs[] >> metis_tac[]
QED

Triviality copy_row_edit_opcode:
  copy_row_fn_edit carry protected f g /\ op <> NOP /\
  EVERY (\i. i.inst_opcode <> op) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> op) (fn_insts g)
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >>
  gvs[] >> metis_tac[]
QED

Theorem ircf_transform_wf_cfg_opcodes:
  wf_function f ==>
  wf_function (ircf_transform_function meta fns rma f) /\
  copy_row_cfg (ircf_transform_function meta fns rma f) = copy_row_cfg f /\
  (!op. op <> NOP /\ EVERY (\i. i.inst_opcode <> op) (fn_insts f) ==>
        EVERY (\i. i.inst_opcode <> op) (fn_insts (ircf_transform_function meta fns rma f)))
Proof
  strip_tac >>
  `copy_row_fn_edit F (K F) f (ircf_transform_function meta fns rma f)` by
    (mp_tac (Q.INST [`carry` |-> `F`, `protected` |-> `K F`] ircf_copy_row_fn_edit) >>
     fs[wf_function_def, icf_build_ctx_def]) >>
  drule_all_then assume_tac (BETA_RULE copy_row_edit_wf) >>
  simp[] >> rpt strip_tac >>
  irule (Q.INST [`carry` |-> `F`, `protected` |-> `K F`, `f` |-> `f`] copy_row_edit_opcode) >>
  asm_simp_tac bool_ss [] >> qexists_tac `f` >> fs[]
QED

Theorem ricf_transform_wf_cfg_opcodes:
  wf_function f ==>
  wf_function (ricf_transform_function rule meta fns rma f) /\
  copy_row_cfg (ricf_transform_function rule meta fns rma f) = copy_row_cfg f /\
  (!op. op <> NOP /\ EVERY (\i. i.inst_opcode <> op) (fn_insts f) ==>
        EVERY (\i. i.inst_opcode <> op) (fn_insts (ricf_transform_function rule meta fns rma f)))
Proof
  strip_tac >>
  `copy_row_fn_edit F (K F) f (ricf_transform_function rule meta fns rma f)` by
    (mp_tac (Q.INST [`carry` |-> `F`, `protected` |-> `K F`] ricf_copy_row_fn_edit) >>
     fs[wf_function_def, icf_build_ctx_def]) >>
  drule_all_then assume_tac (BETA_RULE copy_row_edit_wf) >>
  simp[] >> rpt strip_tac >>
  irule (Q.INST [`carry` |-> `F`, `protected` |-> `K F`, `f` |-> `f`] copy_row_edit_opcode) >>
  asm_simp_tac bool_ss [] >> qexists_tac `f` >> fs[]
QED

Theorem o2_ircf_pre_fmp_syntax_ok:
  fn_pass_step rp (CFP_Simple VP_InternalReturnCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ pre_fmp_syntax_ok f ==>
  pre_fmp_syntax_ok out.fpo_function
Proof
  strip_tac >> drule_all ircf_copy_row_step_edit >> strip_tac >>
  irule copy_row_edit_syntax >> qexists_tac `f` >> fs[]
QED

Theorem o2_ricf_pre_fmp_syntax_ok:
  fn_pass_step rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ pre_fmp_syntax_ok f ==>
  pre_fmp_syntax_ok out.fpo_function
Proof
  strip_tac >> drule_all ricf_copy_row_step_edit >> strip_tac >>
  irule copy_row_edit_syntax >> qexists_tac `f` >> fs[]
QED

Theorem o2_ircf_no_label_second_add:
  fn_pass_step rp (CFP_Simple VP_InternalReturnCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\
  EVERY (\i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l]) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l])
    (fn_insts out.fpo_function)
Proof
  strip_tac >> drule_all ircf_copy_row_step_edit >> strip_tac >>
  irule copy_row_edit_add >> goal_assum (drule_at Any) >>
  qexists_tac `copy_row_protected f` >> fs[]
QED

Theorem o2_ricf_no_label_second_add:
  fn_pass_step rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\
  EVERY (\i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l]) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode = ADD ==> ~?a l. i.inst_operands = [a; Label l])
    (fn_insts out.fpo_function)
Proof
  strip_tac >> drule_all ricf_copy_row_step_edit >> strip_tac >>
  irule copy_row_edit_add >> goal_assum (drule_at Any) >>
  qexists_tac `copy_row_protected f` >> fs[]
QED

Theorem o2_ircf_opcode_absence:
  fn_pass_step rp (CFP_Simple VP_InternalReturnCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ op <> NOP /\
  EVERY (\i. i.inst_opcode <> op) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> op) (fn_insts out.fpo_function)
Proof
  strip_tac >>
  `wf_function f` by fs[o1_fn_shape_at_def] >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
  simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
  simp[fn_pass_output_def] >> strip_tac >> gvs[] >>
  metis_tac[ircf_transform_wf_cfg_opcodes]
QED

Theorem o2_ricf_opcode_absence:
  fn_pass_step rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ op <> NOP /\
  EVERY (\i. i.inst_opcode <> op) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> op) (fn_insts out.fpo_function)
Proof
  strip_tac >>
  `wf_function f` by fs[o1_fn_shape_at_def] >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
  simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
  simp[fn_pass_output_def] >> strip_tac >> gvs[] >>
  metis_tac[ricf_transform_wf_cfg_opcodes]
QED

Theorem o2_ircf_all_reachable:
  fn_pass_step rp (CFP_Simple VP_InternalReturnCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ all_reachable f ==>
  all_reachable out.fpo_function
Proof
  strip_tac >>
  `wf_function f` by fs[o1_fn_shape_at_def] >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
  simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
  simp[fn_pass_output_def] >> strip_tac >> gvs[] >>
  irule copy_row_same_cfg_reachable >> qexists_tac `f` >>
  metis_tac[BETA_RULE ircf_transform_wf_cfg_opcodes]
QED

Theorem o2_ricf_all_reachable:
  fn_pass_step rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ all_reachable f ==>
  all_reachable out.fpo_function
Proof
  strip_tac >>
  `wf_function f` by fs[o1_fn_shape_at_def] >>
  qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
  simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
  simp[fn_pass_output_def] >> strip_tac >> gvs[] >>
  irule copy_row_same_cfg_reachable >> qexists_tac `f` >>
  metis_tac[BETA_RULE ricf_transform_wf_cfg_opcodes]
QED

Theorem o2_ircf_wf_ssa:
  fn_pass_step rp (CFP_Simple VP_InternalReturnCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ all_reachable f ==>
  wf_ssa out.fpo_function
Proof
  strip_tac >> drule_all_then strip_assume_tac ircf_copy_row_step_edit >> simp[]
QED

Theorem o2_ricf_wf_ssa:
  fn_pass_step rp (CFP_Simple VP_ReadonlyInvokeArgCopyForwarding) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f /\ wf_ssa f /\ all_reachable f ==>
  wf_ssa out.fpo_function
Proof
  strip_tac >> drule_all_then strip_assume_tac ricf_copy_row_step_edit >> simp[]
QED
