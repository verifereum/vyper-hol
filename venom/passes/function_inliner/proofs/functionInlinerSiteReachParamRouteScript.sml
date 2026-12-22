Theory functionInlinerSiteReachParamRoute
Ancestors
  functionInlinerSiteReachCalls functionInlinerSiteReachSync fmpStageOpBase
  o2FunctionInlinerContract o2PassContract o1PassContract o1ContractSimplifyCfgSrcFrame
  contextRawReachable ctxLookupAgreeHelpers
  callLayoutDefs paramLayout fnPlanLineageDemand fnFrameBoundaryEntryParams contextActiveInstProps
  contextCodegenRel venomInst venomWf venomExecSemantics venomExecProofs stackPlanGen
  functionInlinerDefs functionInlinerSiteRun functionInlinerSiteGuard
  functionInlinerContract lowerDloadPtrRawReachable fnEntryStep allocaFrontierBound
  symFrameBoundaryNumeric[qualified,ignore_grammar]
  words list rich_list arithmetic

Theorem inl_reach_param_target_fetch:
  inl_site_layout C C' id ist ist' site /\
  lookup_block lbl site.site_callee.fn_blocks = SOME cb /\
  get_instruction cb k = SOME i /\ is_param_opcode i.inst_opcode /\
  EVERY (\j. j.inst_opcode <> RET /\ j.inst_opcode <> RETFMP) (TAKE k cb.bb_instructions) /\
  n = LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) (TAKE k cb.bb_instructions)) /\
  get_instruction site.site_block site.site_index = SOME call /\
  n < LENGTH (rotate_invoke_ops call.inst_operands) /\
  t.vs_current_bb = STRCAT site.site_prefix lbl /\ t.vs_inst_idx = k /\
  active_inst site.site_target j t ==>
  j.inst_opcode = ASSIGN /\
  j.inst_operands = [EL n (rotate_invoke_ops call.inst_operands)] /\
  j.inst_outputs = MAP (STRCAT site.site_prefix) i.inst_outputs
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  fs[inl_site_layout_def, LET_THM] >>
  `MEM cb site.site_callee.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `cb.bb_label = lbl` by metis_tac[lookup_block_label] >>
  `MEM lbl (fn_labels site.site_callee)` by (fs[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `bb_well_formed cb` by metis_tac[wf_function_bb_well_formed] >>
  `EL site.site_index site.site_block.bb_instructions = call` by
    (qpat_x_assum `get_instruction site.site_block _ = SOME call` mp_tac >>
     simp[get_instruction_def, AllCaseEqs()]) >>
  `call.inst_opcode = INVOKE` by metis_tac[optionTheory.SOME_11] >>
  `?tb. lookup_block t.vs_current_bb site.site_target.fn_blocks = SOME tb /\
        get_instruction tb t.vs_inst_idx = SOME j` by
    metis_tac[active_inst_block_lookup, wf_function_def] >>
  `~MEM (STRCAT site.site_prefix lbl) (fn_labels site.site_caller) /\
   STRCAT site.site_prefix lbl <> site.site_return` by metis_tac[] >>
  `?tb jj. lookup_block (STRCAT site.site_prefix lbl) site.site_target.fn_blocks = SOME tb /\
            get_instruction tb k = SOME jj /\ jj.inst_opcode = ASSIGN /\
            jj.inst_operands = [EL n (rotate_invoke_ops call.inst_operands)] /\
            jj.inst_outputs = MAP (STRCAT site.site_prefix) i.inst_outputs` by
    (irule inl_site_clone_param >> simp[] >>
     qexistsl_tac [`b`,`site.site_callee`,`site.site_caller`,`cb`,`site.site_index`,
                   `ist`,`ist'`,`id`,`site.site_block`] >>
     fs[] >> metis_tac[]) >>
  rename1 `lookup_block (STRCAT site.site_prefix lbl) site.site_target.fn_blocks = SOME rb` >>
  `lookup_block (STRCAT site.site_prefix lbl) site.site_target.fn_blocks = SOME tb` by metis_tac[] >>
  `rb = tb` by metis_tac[optionTheory.SOME_11] >>
  gvs[]
QED

Theorem param_layout_endpoint[local]:
  EVERY (\j. j.inst_opcode <> RETPC_PARAM) pre /\
  (suf = [] \/ ?j. suf = [j] /\ j.inst_opcode = RETPC_PARAM) /\
  k < LENGTH (pre ++ suf) /\ i = EL k (pre ++ suf) ==>
  (i.inst_opcode = RETPC_PARAM ==> SUC k = LENGTH (pre ++ suf)) /\
  (i.inst_opcode = PARAM ==> SUC k < LENGTH (pre ++ suf) \/ suf = [])
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `LENGTH suf <= 1` by (qpat_x_assum `suf = [] \/ _` mp_tac >> strip_tac >> gvs[]) >>
  Cases_on `k < LENGTH pre`
  >- (`i.inst_opcode <> RETPC_PARAM` by
       (`MEM i pre` by metis_tac[EL_APPEND1, EL_MEM] >>
        qpat_x_assum `EVERY _ pre` (qspec_then `i` mp_tac o REWRITE_RULE[EVERY_MEM]) >> simp[]) >>
      Cases_on `suf` >> simp[] >> decide_tac) >>
  `k = LENGTH pre` by (fs[LENGTH_APPEND] >> decide_tac) >>
  qpat_x_assum `suf = [] \/ _` (DISJ_CASES_THEN strip_assume_tac) >>
  gvs[EL_APPEND_EQN]
QED

Theorem inl_reach_param_source_fetch:
  param_layout_ok fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  get_instruction bb k = SOME i /\ is_param_opcode i.inst_opcode /\
  n = LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) (TAKE k bb.bb_instructions)) /\
  m = LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) (fn_entry_insts fn)) ==>
  i.inst_operands = [Lit (n2w n)] /\ (?v. i.inst_outputs = [v]) /\ n < m /\
  (i.inst_opcode = RETPC_PARAM ==> SUC n = m) /\
  (i.inst_opcode = PARAM ==> SUC n < m \/ fn_retpc_param fn = NONE)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `fn.fn_blocks` >> fs[param_layout_ok_def] >>
  rename1 `fn.fn_blocks = entry::rest` >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `MEM bb (entry::rest)` by metis_tac[lookup_block_MEM] >>
  `bb = entry` by
    (CCONTR_TAC >> `MEM bb rest` by fs[MEM] >>
     `MEM i bb.bb_instructions` by metis_tac[EL_MEM] >>
     fs[EVERY_MEM, no_param_insts_def] >> metis_tac[]) >>
  `fn_entry_insts fn = bb.bb_instructions` by
    fs[fn_entry_insts_def, entry_block_def] >>
  qabbrev_tac `ps = FILTER (\j. is_param_opcode j.inst_opcode) bb.bb_instructions` >>
  `canonical_entry_params_from 0 ps` by metis_tac[] >>
  `m = LENGTH ps` by metis_tac[] >>
  `ps = FILTER (\j. is_param_opcode j.inst_opcode) (TAKE k bb.bb_instructions) ++
     i::FILTER (\j. is_param_opcode j.inst_opcode) (DROP (SUC k) bb.bb_instructions)` by
    (`bb.bb_instructions = TAKE k bb.bb_instructions ++ i::DROP (SUC k) bb.bb_instructions` by
       metis_tac[TAKE_DROP, DROP_CONS_EL] >>
     qpat_x_assum `bb.bb_instructions = TAKE _ _ ++ _`
       (mp_tac o Q.AP_TERM `FILTER (\j. is_param_opcode j.inst_opcode)`) >>
     simp_tac bool_ss [Abbr`ps`, FILTER_APPEND_DISTRIB, FILTER,
       ASSUME ``is_param_opcode i.inst_opcode``]) >>
  `n < LENGTH ps /\ i = EL n ps` by
    (qpat_x_assum `ps = _ ++ _` mp_tac >>
     simp_tac bool_ss [LENGTH_APPEND, LENGTH, EL_APPEND_EQN] >>
     strip_tac >> fs[] >> decide_tac) >>
  `EVERY (\j. is_param_opcode j.inst_opcode) ps` by
    simp[Abbr`ps`, EVERY_MEM, MEM_FILTER] >>
  drule_then (qx_choosel_then [`users`,`fmp`,`retpc`,`body0`]
    (MAP_EVERY assume_tac o CONJUNCTS)) canonical_entry_params_from_sound >>
  `body0 = []` by
    (qpat_x_assum `EVERY (\j. is_param_opcode j.inst_opcode) ps` mp_tac >>
     qpat_x_assum `ps = users ++ fmp ++ retpc ++ body0` (fn th => REWRITE_TAC[th]) >>
     simp[EVERY_APPEND] >>
     Cases_on `body0` >> fs[no_param_insts_def]) >>
  `ps = (users ++ fmp) ++ retpc` by fs[APPEND_ASSOC] >>
  `param_inst_at n i` by metis_tac[param_insts_from_el, ADD_CLAUSES] >>
  `OPTION_TO_LIST (fn_retpc_param fn) = retpc` by
    (`!xs. FIND (\i. i.inst_opcode = RETPC_PARAM)
       (FILTER (\i. is_param_opcode i.inst_opcode) xs) =
       FIND (\i. i.inst_opcode = RETPC_PARAM) xs` by
       (Induct >> simp[FIND_thm] >> rw[FIND_thm, is_param_opcode_def] >> gvs[is_param_opcode_def]) >>
     `OPTION_TO_LIST (FIND (\i. i.inst_opcode = RETPC_PARAM) ps) = retpc` by
       metis_tac[canonical_phase_queries] >>
     fs[fn_retpc_param_def, Abbr`ps`] >> metis_tac[]) >>
  `EVERY (\j. j.inst_opcode <> RETPC_PARAM) (users ++ fmp)` by
    (simp[EVERY_MEM] >> fs[EVERY_MEM] >> metis_tac[MEM]) >>
  qpat_x_assum `param_inst_at _ _` (strip_assume_tac o REWRITE_RULE[param_inst_at_def]) >>
  conj_tac >- metis_tac[] >>
  conj_tac >- (qpat_x_assum `LENGTH i.inst_outputs = 1` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `i.inst_outputs` >> simp[]) >>
  conj_tac >- metis_tac[] >>
  `n < LENGTH ((users ++ fmp) ++ retpc) /\ i = EL n ((users ++ fmp) ++ retpc)` by metis_tac[] >>
  drule_all param_layout_endpoint >> strip_tac >>
  `retpc = [] ==> fn_retpc_param fn = NONE` by
    (qpat_x_assum `OPTION_TO_LIST _ = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `fn_retpc_param fn` >>
     simp[OPTION_TO_LIST_def] >> strip_tac >> gvs[]) >>
  metis_tac[]
QED

Theorem inl_reach_param_layout_fetch_shape:
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok C /\ LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  active_inst site.site_caller call saved /\
  saved.vs_current_bb = site.site_block.bb_label /\
  saved.vs_inst_idx = site.site_index /\
  active_inst site.site_callee i s /\
  MEM i.inst_opcode [PARAM;RETPC_PARAM] /\
  active_inst site.site_target j t /\ inl_clone_pc site.site_prefix s t /\
  n = LENGTH (FILTER (\x. is_param_opcode x.inst_opcode)
                (TAKE s.vs_inst_idx (fn_entry_insts site.site_callee))) ==>
  ?ops v. call.inst_opcode = INVOKE /\
    call.inst_operands = Label site.site_callee.fn_name::ops /\
    s.vs_inst_idx < dimword (:256) /\
    i.inst_operands = [Lit (n2w n)] /\ i.inst_outputs = [v] /\
    (i.inst_opcode = PARAM ==> n < LENGTH ops) /\
    (i.inst_opcode = RETPC_PARAM ==> n = LENGTH ops /\ retpc_var site.site_callee v) /\
    j.inst_opcode = ASSIGN /\
    j.inst_operands = [EL n (ops ++ [Lit 0w])] /\
    j.inst_outputs = [STRCAT site.site_prefix v]
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function site.site_caller /\ wf_function site.site_callee /\
   MEM site.site_caller (reachable_ctx C).ctx_functions /\
   MEM site.site_callee (reachable_ctx C).ctx_functions /\
   lookup_block saved.vs_current_bb site.site_caller.fn_blocks = SOME site.site_block /\
   (?call0 ops. get_instruction site.site_block site.site_index = SOME call0 /\
       call0.inst_opcode = INVOKE /\ call0.inst_operands = Label site.site_callee.fn_name::ops)` by
    fs[inl_site_layout_def, LET_THM] >>
  `get_instruction site.site_block site.site_index = SOME call` by
    metis_tac[active_inst_block_lookup, wf_function_def, optionTheory.SOME_11] >>
  `call = call0` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `call = call0` (SUBST_ALL_TAC o SYM) >>
  `?cb. lookup_block s.vs_current_bb site.site_callee.fn_blocks = SOME cb /\
        get_instruction cb s.vs_inst_idx = SOME i` by
    metis_tac[active_inst_block_lookup, wf_function_def] >>
  `is_param_opcode i.inst_opcode` by fs[is_param_opcode_def] >>
  `param_layout_ok site.site_callee /\ retpc_shape_ok site.site_callee` by
    (qpat_x_assum `inliner_shape_ok C` mp_tac >>
     simp[inliner_shape_ok_def, LET_THM, EVERY_MEM] >>
     disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
     qpat_x_assum `!fn. _ ==> param_layout_ok fn /\ _`
       (qspec_then `site.site_callee` mp_tac) >> simp[]) >>
  `IS_SOME (fn_retpc_param site.site_callee) /\
   LENGTH (FILTER (\x. is_param_opcode x.inst_opcode) (fn_entry_insts site.site_callee)) = SUC (LENGTH ops)` by
    (`MEM call (fn_insts site.site_caller)` by metis_tac[active_inst_mem_fn_insts] >>
     qpat_x_assum `inliner_shape_ok C` mp_tac >>
     simp[inliner_shape_ok_def, LET_THM] >>
     disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
     qpat_x_assum `!caller inst callee args. _ ==> IS_SOME _ /\ _`
       (qspecl_then [`site.site_caller`,`call`,`site.site_callee`,`ops`] mp_tac) >>
     simp[rotate_invoke_ops_def] >> metis_tac[]) >>
  `fn_entry_insts site.site_callee = cb.bb_instructions` by
    (Cases_on `site.site_callee.fn_blocks` >> fs[param_layout_ok_def] >>
     rename1 `site.site_callee.fn_blocks = entry::rest` >>
     `MEM cb (entry::rest)` by metis_tac[lookup_block_MEM] >>
     `MEM i cb.bb_instructions` by (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
     `cb = entry` by
       (CCONTR_TAC >> `MEM cb rest` by fs[MEM] >>
        fs[EVERY_MEM, no_param_insts_def] >> metis_tac[]) >>
     fs[fn_entry_insts_def, entry_block_def]) >>
  `s.vs_inst_idx < LENGTH cb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  `bb_well_formed cb` by metis_tac[lookup_block_MEM, wf_function_bb_well_formed] >>
  `EVERY (\j. j.inst_opcode <> RET /\ j.inst_opcode <> RETFMP)
     (TAKE s.vs_inst_idx cb.bb_instructions)` by
    (simp[EVERY_EL, LENGTH_TAKE_EQ, EL_TAKE] >> rpt strip_tac >>
     fs[bb_well_formed_def] >>
     rename1 `idx < s.vs_inst_idx` >>
     qpat_x_assum `!j. _ /\ is_terminator _ ==> _` (qspec_then `idx` mp_tac) >>
     simp[is_terminator_def] >> decide_tac) >>
  `n = LENGTH (FILTER (\j. is_param_opcode j.inst_opcode) (TAKE s.vs_inst_idx cb.bb_instructions))` by
    metis_tac[] >>
  `i.inst_operands = [Lit (n2w n)] /\ (?v. i.inst_outputs = [v]) /\ n < SUC (LENGTH ops) /\
   (i.inst_opcode = RETPC_PARAM ==> SUC n = SUC (LENGTH ops)) /\
   (i.inst_opcode = PARAM ==> SUC n < SUC (LENGTH ops) \/ fn_retpc_param site.site_callee = NONE)` by
    (irule inl_reach_param_source_fetch >>
     metis_tac[]) >>
  `j.inst_opcode = ASSIGN /\ j.inst_operands = [EL n (ops ++ [Lit 0w])] /\
   j.inst_outputs = MAP (STRCAT site.site_prefix) i.inst_outputs` by
    (`n < LENGTH (rotate_invoke_ops call.inst_operands)` by simp[rotate_invoke_ops_def] >>
     fs[inl_clone_pc_def] >> drule_all inl_reach_param_target_fetch >> simp[rotate_invoke_ops_def]) >>
  `(i.inst_opcode = RETPC_PARAM) ==> retpc_var site.site_callee v` by
    (`MEM i (fn_insts site.site_callee)` by metis_tac[active_inst_mem_fn_insts] >>
     `MEM v i.inst_outputs` by simp[] >>
     `MEM i.inst_opcode [PARAM;FMP_PARAM;RETPC_PARAM]` by fs[] >>
     drule_all symFrameBoundaryNumericTheory.param_output_retpc_kind >> simp[]) >>
  qexistsl_tac [`ops`, `v`] >> gvs[] >>
  Cases_on `fn_retpc_param site.site_callee` >> gvs[] >> decide_tac
QED

Theorem inl_reach_param_layout_fetch:
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\
  active_inst site.site_caller call saved /\
  saved.vs_current_bb = site.site_block.bb_label /\
  saved.vs_inst_idx = site.site_index /\
  active_inst site.site_callee i s /\
  MEM i.inst_opcode [PARAM;RETPC_PARAM] /\
  active_inst site.site_target j t /\ inl_clone_pc site.site_prefix s t /\
  n = LENGTH (FILTER (\x. is_param_opcode x.inst_opcode)
                (TAKE s.vs_inst_idx (fn_entry_insts site.site_callee))) ==>
  ?ops v. call.inst_opcode = INVOKE /\
    call.inst_operands = Label site.site_callee.fn_name::ops /\
    s.vs_inst_idx < dimword (:256) /\
    i.inst_operands = [Lit (n2w n)] /\ i.inst_outputs = [v] /\
    (i.inst_opcode = PARAM ==> n < LENGTH ops) /\
    (i.inst_opcode = RETPC_PARAM ==> n = LENGTH ops /\ retpc_var site.site_callee v) /\
    j.inst_opcode = ASSIGN /\
    j.inst_operands = [EL n (ops ++ [Lit 0w])] /\
    j.inst_outputs = [STRCAT site.site_prefix v]
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM site.site_callee (reachable_ctx C).ctx_functions` by
    fs[inl_site_layout_def, LET_THM] >>
  `inliner_shape_ok C /\ LENGTH (fn_entry_insts site.site_callee) < dimword (:256)` by
    fs[inliner_guarded_site_inv_def, EVERY_MEM] >>
  mp_tac (SPEC_ALL inl_reach_param_layout_fetch_shape) >> simp[]
QED

Theorem inl_reach_param_source_step_at:
  inliner_shape_ok_at shape C /\ frame_reachable F vs C stk PG G tn fn i s /\
  i.inst_opcode = PARAM ==>
  ?post. step_inst_base i s = OK post
Proof
  strip_tac >> drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  Cases_on `stk`
  >- (drule_then strip_assume_tac frame_reachable_entry_frame >>
      imp_res_tac lookup_function_selected_name >>
      `(reachable_ctx C).ctx_entry = SOME fn.fn_name` by fs[reachable_ctx_def] >>
      Cases_on `shape` >> fs[o1_fn_shape_at_def, o1_fn_shape_def, entry_fn_no_params_def, EVERY_MEM] >>
      qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> ~is_param_opcode inst.inst_opcode`
        (qspec_then `i` mp_tac) >> simp[is_param_opcode_def]) >>
  drule_all_then strip_assume_tac inl_reach_source_call_layout_at >>
  `param_layout_ok fn` by
    (Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def, EVERY_MEM] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_then assume_tac scfg_frame_reachable_active >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  `is_param_opcode i.inst_opcode` by simp[is_param_opcode_def] >>
  qabbrev_tac `n = LENGTH (FILTER (\j. is_param_opcode j.inst_opcode)
    (TAKE s.vs_inst_idx bb.bb_instructions))` >>
  mp_tac (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`,
      `m` |-> `SUC (LENGTH s.vs_params)`] (SPEC_ALL inl_reach_param_source_fetch)) >>
  impl_tac >- fs[Abbr `n`] >> strip_tac >>
  `n < LENGTH s.vs_params` by
    (qpat_assum `i.inst_opcode = PARAM ==> _` mp_tac >>
     Cases_on `fn_retpc_param fn` >> fs[arithmeticTheory.LESS_MONO_EQ]) >>
  `w2n ((n2w n):256 word) < LENGTH s.vs_params` by
    (simp[w2n_n2w] >> irule LESS_EQ_LESS_TRANS >>
     qexists_tac `n` >> simp[MOD_LESS_EQ]) >>
  simp[step_inst_base_opcode_eqs, LET_THM]
QED
