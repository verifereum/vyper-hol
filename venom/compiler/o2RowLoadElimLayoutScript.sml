Theory o2RowLoadElimLayout
Ancestors
  o2RowPseudos o2WalkCertIntro o2FnRowCheck
  o2PassContract o1PassContract o2UnitShapeDefs
  venomPassSchedule venomPassDispatcher venomInst venomWf venomWfProps
  loadElimDefs loadElimRoundStructure loadElimInitialEntryActions
  loadElimRoundWf loadElimOriginHelpers loadElimKeyShapeInvariant
  passSharedDefs callLayoutDefs cfgDefs basePtrDefs dfgDefs memAliasDefs
  list rich_list pair

Overload load_layout_edit[local] = ``
  \ctx i j. i = j \/ ?graph selected ll.
    j = load_elim_inst (ctx with lctx_dfg := graph) selected ll i``

Triviality load_layout_edit_nonpseudo:
  le_configured_context ctx /\ load_layout_edit ctx i j /\ i <> j ==>
  ~is_pseudo i.inst_opcode /\ ~is_pseudo j.inst_opcode
Proof
  strip_tac >>
  `j <> i` by simp[] >>
  qpat_assum `j = load_elim_inst _ _ _ i` (mp_tac o SYM) >>
  disch_then (fn eq => qpat_assum `j <> i`
    (mp_tac o MATCH_MP load_elim_inst_changed o CONJ eq)) >>
  strip_tac >>
  qpat_x_assum `j = load_elim_inst _ _ _ i` kall_tac >>
  gvs[le_configured_context_def, memory_config_def, transient_config_def,
      storage_config_def, dload_config_def, calldataload_config_def,
      is_pseudo_def, mk_nop_inst_def, mk_assign_inst_def]
QED

Triviality load_tail_param_layout:
  le_configured_context ctx /\ LIST_REL (load_layout_edit ctx) src dst ==>
  (no_param_insts src ==> no_param_insts dst) /\
  (!k. canonical_entry_params_from k src ==> canonical_entry_params_from k dst)
Proof
  strip_tac >>
  `!xs:instruction list. FLAT (MAP (\j. [j]) xs) = xs` by (Induct >> simp[]) >>
  `LIST_REL (\i js.
      EVERY (\j. is_pseudo j.inst_opcode <=> is_pseudo i.inst_opcode) js /\
      (if is_param_opcode i.inst_opcode then
         ?j. js = [j] /\ j.inst_opcode = i.inst_opcode /\
             (!k. param_inst_at k i ==> param_inst_at k j)
       else no_param_insts js)) src (MAP (\j. [j]) dst)` by
    (simp[LIST_REL_MAP2, LIST_REL_EL_EQN] >>
     qpat_x_assum `LIST_REL _ src dst` (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
     simp[] >> qx_gen_tac `n` >> strip_tac >>
     qpat_x_assum `!n. _ ==> _` (qspec_then `n` mp_tac) >> simp[] >>
     qabbrev_tac `i = EL n src` >> qabbrev_tac `j = EL n dst` >>
     Cases_on `i = j` >- simp[no_param_insts_def] >>
     disch_tac >> drule_all load_layout_edit_nonpseudo >>
     strip_tac >>
     `~is_param_opcode i.inst_opcode /\ ~is_param_opcode j.inst_opcode` by
       (simp[is_param_opcode_iff] >> metis_tac[is_pseudo_def]) >>
     simp[no_param_insts_def]) >>
  conj_tac
  >- (mp_tac (Q.SPECL [`src`, `MAP (\j. [j]) dst`] prefix_rewrite_no_params) >> simp[]) >>
  gen_tac >>
  mp_tac (Q.SPECL [`src`, `MAP (\j. [j]) dst`, `k`] prefix_rewrite_canonical) >> simp[]
QED

Triviality load_edit_user_params:
  le_configured_context ctx /\ load_layout_edit ctx i j ==>
    FILTER (\i. i.inst_opcode = PARAM) [j] = FILTER (\i. i.inst_opcode = PARAM) [i]
Proof
  Cases_on `i = j` >- asm_rewrite_tac[] >>
  strip_tac >> `~is_pseudo i.inst_opcode /\ ~is_pseudo j.inst_opcode` by
    metis_tac[load_layout_edit_nonpseudo] >>
  Cases_on `i.inst_opcode = PARAM` >> Cases_on `j.inst_opcode = PARAM` >> gvs[is_pseudo_def]
QED

Triviality load_tail_user_params:
  !src dst. le_configured_context ctx /\ LIST_REL (load_layout_edit ctx) src dst ==>
    FILTER (\i. i.inst_opcode = PARAM) dst = FILTER (\i. i.inst_opcode = PARAM) src
Proof
  Induct >- simp[] >> gen_tac >> Cases >> simp[] >> rpt strip_tac >>
  imp_res_tac load_edit_user_params >> gvs[] >> rpt CASE_TAC >> gvs[]
QED

Triviality load_round_user_params:
  le_configured_context ctx ==>
  fn_user_param_insts (FST (load_elim_one su ctx g result original fn)) = fn_user_param_insts fn
Proof
  strip_tac >>
  Cases_on `collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx g result original fn` >> PairCases_on `r` >>
  rename1 `collect_phi_actions _ _ _ _ _ _ _ = (actions,next,blocks)` >>
  drule le_round_blocks >>
  qabbrev_tac `dst = FST (load_elim_one su ctx g result original fn)` >>
  Cases_on `fn.fn_blocks` >> Cases_on `dst.fn_blocks` >>
  simp[fn_user_param_insts_def, fn_entry_insts_def, entry_block_def] >>
  rpt strip_tac >> gvs[FILTER_APPEND] >>
  rename1 `fn.fn_blocks = entry::rest` >>
  `FILTER (\i. i.inst_opcode = PARAM) (phis_for_block actions entry.bb_label) = []` by
    (simp[FILTER_EQ_NIL, EVERY_MEM] >> rpt strip_tac >>
     drule phis_for_block_member >> strip_tac >> gvs[]) >>
  drule_all load_tail_user_params >> simp[]
QED

Theorem load_elim_step_user_params:
  fn_pass_step rp (CFP_Simple VP_LoadElimination) observed s fn out ==>
  fn_user_param_insts out.fpo_function = fn_user_param_insts fn
Proof
  strip_tac >>
  `out.fpo_function = FST (load_elim_function_supplied s fn)` by
    (Cases_on `load_elim_function_supplied s fn` >>
     gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
  simp[] >>
  PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, UNCURRY] >> BETA_TAC >>
  ntac 5 (irule EQ_TRANS >> irule_at Any load_round_user_params >>
    simp[le_configured_context_def, mk_load_context_def, config_addr_space_def,
      memory_config_def, transient_config_def, storage_config_def,
      dload_config_def, calldataload_config_def]) >> simp[]
QED

Triviality load_elim_round_canonical_layout:
  wf_function original /\ fn_labels fn = fn_labels original /\
  canonical_param_prefix fn /\ le_configured_context ctx ==>
  canonical_param_prefix
    (FST (load_elim_one su ctx (cfg_analyze original) (load_analyze snapshot original)
      original fn))
Proof
  strip_tac >>
  qabbrev_tac `dst = FST (load_elim_one su ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)` >>
  Cases_on `collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx (cfg_analyze original) (load_analyze snapshot original) original fn` >>
  PairCases_on `r` >>
  rename1 `collect_phi_actions _ _ _ _ _ _ _ = (actions,next,blocks)` >>
  drule le_round_blocks >> strip_tac >>
  `LIST_REL (\a b. b.bb_label = a.bb_label /\
      ?tail. b.bb_instructions = phis_for_block actions a.bb_label ++ tail /\
        LIST_REL (load_layout_edit ctx) a.bb_instructions tail)
      fn.fn_blocks dst.fn_blocks` by fs[Abbr `dst`] >>
  Cases_on `fn.fn_blocks` >> Cases_on `dst.fn_blocks` >>
  fs[canonical_param_prefix_def] >>
  rename1 `fn.fn_blocks = src_entry::src_rest` >>
  `fn_entry_label original = SOME src_entry.bb_label` by
    (Cases_on `original.fn_blocks` >>
     fs[fn_labels_def, fn_entry_label_def, entry_block_def]) >>
  `phis_for_block actions src_entry.bb_label = []` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `original` |-> `original`, `su` |-> `su`,
      `max_id` |-> `MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)`,
      `ctx` |-> `ctx`, `snapshot` |-> `snapshot`, `lbl` |-> `src_entry.bb_label`]
      le_entry_phis_empty) >> simp[]) >>
  conj_tac
  >- (drule_all load_tail_param_layout >> fs[]) >>
  fs[EVERY_MEM] >> rpt strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[] >>
  drule_all load_tail_param_layout >>
  simp[no_param_insts_def, EVERY_APPEND, EVERY_MEM] >>
  strip_tac >> rpt strip_tac >>
  drule phis_for_block_member >> strip_tac >> gvs[is_param_opcode_iff]
QED

Theorem o2_load_elim_canonical_and_no_alloca:
  !rp observed s fn out.
    o2_fn_row 43 fn /\
    fn_pass_step rp (CFP_Simple VP_LoadElimination) observed s fn out /\
    o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
    canonical_param_prefix out.fpo_function /\
    EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts out.fpo_function)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all walk_step_input_shape >> strip_tac >>
  `wf_function fn` by fs[o1_fn_shape_at_def] >>
  `out.fpo_function = FST (load_elim_function_supplied s fn)` by
    (Cases_on `load_elim_function_supplied s fn` >>
     gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
  simp[] >>
  PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, UNCURRY] >> BETA_TAC >>
  conj_tac
  >- (ntac 5 (irule load_elim_round_canonical_layout >>
        simp[le_configured_context_def, mk_load_context_def, config_addr_space_def,
          memory_config_def, transient_config_def, storage_config_def,
          dload_config_def, calldataload_config_def]) >>
      fs[o2_fn_row_def]) >>
  ntac 5 (irule load_elim_round_opcode_absence >> simp[]) >>
  fs[o2_fn_row_def]
QED

Triviality load_round_pseudos_prefix:
  fn_pseudos_prefix fn /\ le_configured_context ctx ==>
  fn_pseudos_prefix (FST (load_elim_one su ctx g result original fn))
Proof
  strip_tac >>
  Cases_on `collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx g result original fn` >> PairCases_on `r` >>
  drule le_round_blocks >> strip_tac >>
  simp[fn_pseudos_prefix_def] >> gen_tac >> strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  rename1 `MEM src fn.fn_blocks` >>
  `pseudos_prefix src` by fs[fn_pseudos_prefix_def] >>
  fs[pseudos_prefix_def, LIST_REL_EL_EQN] >>
  rename1 `bb.bb_instructions = phis_for_block acts src.bb_label ++ tail` >>
  qabbrev_tac `phis = phis_for_block acts src.bb_label` >>
  `!n. n < LENGTH phis ==> is_pseudo (EL n phis).inst_opcode` by
    (rpt strip_tac >>
     `MEM (EL n phis) phis` by simp[EL_MEM] >>
     fs[Abbr `phis`] >> drule phis_for_block_member >> simp[is_pseudo_def] >>
     disch_then (qx_choose_then `p` strip_assume_tac) >> simp[is_pseudo_def]) >>
  `!n. n < LENGTH tail ==>
    (is_pseudo (EL n tail).inst_opcode <=> is_pseudo (EL n src.bb_instructions).inst_opcode)` by
    (gen_tac >> strip_tac >>
     Cases_on `EL n src.bb_instructions = EL n tail` >> simp[] >>
     `load_layout_edit ctx (EL n src.bb_instructions) (EL n tail)` by simp[] >>
     mp_tac (Q.INST [`i` |-> `EL n src.bb_instructions`, `j` |-> `EL n tail`]
       load_layout_edit_nonpseudo) >> simp[]) >>
  qx_genl_tac [`a`, `b`] >> strip_tac >>
  Cases_on `a < LENGTH phis` >- simp[EL_APPEND1] >>
  `LENGTH phis <= b` by decide_tac >>
  fs[EL_APPEND2] >>
  `a - LENGTH phis < b - LENGTH phis` by decide_tac >>
  `b - LENGTH phis < LENGTH tail` by decide_tac >>
  metis_tac[arithmeticTheory.LESS_TRANS]
QED

Theorem o2_load_elim_pseudos_prefix:
  !k rp observed s fn out.
    MEM k [16; 43] /\ o2_fn_row k fn /\
    fn_pass_step rp (CFP_Simple VP_LoadElimination) observed s fn out /\
    o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
    fn_pseudos_prefix out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  `out.fpo_function = FST (load_elim_function_supplied s fn)` by
    (Cases_on `load_elim_function_supplied s fn` >>
     gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
  simp[] >>
  PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, UNCURRY] >> BETA_TAC >>
  ntac 5 (irule load_round_pseudos_prefix >>
    simp[le_configured_context_def, mk_load_context_def, config_addr_space_def,
      memory_config_def, transient_config_def, storage_config_def,
      dload_config_def, calldataload_config_def]) >>
  fs[o2_fn_row_def]
QED

Triviality load_round_label_add:
  EVERY (\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l]) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l])
    (fn_insts (FST (load_elim_one su ctx g result original fn)))
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  `MEM i (fn_insts fn)` by (drule le_round_unchanged_opcode_origin >> simp[]) >>
  metis_tac[]
QED

Theorem o2_load_elim_no_label_second_add:
  !k rp observed s fn out.
    MEM k [16; 25; 43] /\ o2_fn_row k fn /\
    fn_pass_step rp (CFP_Simple VP_LoadElimination) observed s fn out /\
    o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
    EVERY (\i. i.inst_opcode = ADD ==> ~?op l. i.inst_operands = [op; Label l])
      (fn_insts out.fpo_function)
Proof
  rpt gen_tac >> strip_tac >>
  `out.fpo_function = FST (load_elim_function_supplied s fn)` by
    (Cases_on `load_elim_function_supplied s fn` >>
     gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def]) >>
  simp[] >>
  PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, UNCURRY] >> BETA_TAC >>
  ntac 5 (match_mp_tac (SIMP_RULE (srw_ss()) [] load_round_label_add)) >> fs[o2_fn_row_def]
QED
