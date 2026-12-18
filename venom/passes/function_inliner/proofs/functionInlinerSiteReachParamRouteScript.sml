Theory functionInlinerSiteReachParamRoute
Ancestors
  callLayoutDefs fnPlanLineageDemand fnFrameBoundaryEntryParams contextActiveInstProps
  contextCodegenRel venomInst venomWf venomExecSemantics venomExecProofs stackPlanGen
  functionInlinerDefs functionInlinerSiteRun functionInlinerSiteGuard
  functionInlinerContract o2FunctionInlinerContract o2UnitShapeDefs
  lowerDloadPtrRawReachable fnEntryStep allocaFrontierBound
  symFrameBoundaryNumeric[qualified,ignore_grammar]
  words list rich_list arithmetic

Theorem inl_reach_param_target_fetch:
  inl_site_layout C C' id ist ist' site /\
  lookup_block lbl site.site_callee.fn_blocks = SOME cb /\
  get_instruction cb k = SOME i /\ is_param_opcode i.inst_opcode /\
  EVERY (\j. is_param_opcode j.inst_opcode) (TAKE k cb.bb_instructions) /\
  get_instruction site.site_block site.site_index = SOME call /\
  k < LENGTH (rotate_invoke_ops call.inst_operands) /\
  t.vs_current_bb = STRCAT site.site_prefix lbl /\ t.vs_inst_idx = k /\
  active_inst site.site_target j t ==>
  j.inst_opcode = ASSIGN /\
  j.inst_operands = [EL k (rotate_invoke_ops call.inst_operands)] /\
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
            jj.inst_operands = [EL k (rotate_invoke_ops call.inst_operands)] /\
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
  canonical_param_prefix fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  get_instruction bb k = SOME i /\ is_param_opcode i.inst_opcode ==>
  i.inst_operands = [Lit (n2w k)] /\ (?v. i.inst_outputs = [v]) /\
  k < LENGTH (get_params (fn_entry_insts fn)) /\
  EVERY (\j. is_param_opcode j.inst_opcode) (TAKE k bb.bb_instructions) /\
  (i.inst_opcode = RETPC_PARAM ==> SUC k = LENGTH (get_params (fn_entry_insts fn))) /\
  (i.inst_opcode = PARAM ==> SUC k < LENGTH (get_params (fn_entry_insts fn)) \/
     fn_retpc_param fn = NONE)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `canonical_param_prefix fn` (mp_tac o REWRITE_RULE[canonical_param_prefix_iff]) >>
  disch_then assume_tac >>
  rpt (pop_assum (CHOOSE_THEN assume_tac)) >>
  pop_assum (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i` by
    (qpat_x_assum `get_instruction _ _ = _` mp_tac >> simp[get_instruction_def, AllCaseEqs()]) >>
  rename1 `entry.bb_instructions = users ++ fmp ++ retpc ++ tail0` >>
  `MEM bb (entry::rest)` by metis_tac[lookup_block_MEM] >>
  `bb = entry` by
    (CCONTR_TAC >> `MEM bb rest` by fs[MEM] >>
     `MEM i bb.bb_instructions` by metis_tac[EL_MEM] >>
     fs[EVERY_MEM, no_param_insts_def] >> metis_tac[]) >>
  qabbrev_tac `ps = users ++ fmp ++ retpc` >>
  `bb.bb_instructions = ps ++ tail0` by
    (simp[Abbr`ps`] >> metis_tac[APPEND_ASSOC]) >>
  `k < LENGTH ps` by
    (CCONTR_TAC >>
     `LENGTH ps <= k /\ k - LENGTH ps < LENGTH tail0` by
       (qpat_x_assum `k < LENGTH bb.bb_instructions` mp_tac >> simp[] >> decide_tac) >>
     `i = EL (k - LENGTH ps) tail0` by metis_tac[EL_APPEND2] >>
     `MEM i tail0` by metis_tac[EL_MEM] >>
     fs[no_param_insts_def, EVERY_MEM] >> metis_tac[]) >>
  `get_params (fn_entry_insts fn) = ps` by
    (`fn_entry_insts fn = ps ++ tail0` by fs[fn_entry_insts_def, entry_block_def] >>
     metis_tac[get_params_canonical_prefix]) >>
  `param_inst_at k i` by
    (`i = EL k ps` by metis_tac[EL_APPEND1] >> metis_tac[param_insts_from_el, ADD_CLAUSES]) >>
  `EVERY (\j. is_param_opcode j.inst_opcode) (TAKE k bb.bb_instructions)` by
    (simp[EVERY_EL, EL_TAKE, LENGTH_TAKE_EQ, EL_APPEND1] >> rpt strip_tac >>
     `n < LENGTH ps` by decide_tac >>
     metis_tac[param_insts_from_el, param_inst_at_def, ADD_CLAUSES, EL_APPEND1]) >>
  `OPTION_TO_LIST (fn_retpc_param fn) = retpc` by
    metis_tac[canonical_param_prefix_queries] >>
  `i = EL k ps` by metis_tac[EL_APPEND1] >>
  `EVERY (\j. j.inst_opcode <> RETPC_PARAM) (users ++ fmp)` by
    (simp[EVERY_MEM] >> fs[EVERY_MEM] >> metis_tac[MEM]) >>
  `ps = (users ++ fmp) ++ retpc` by simp[Abbr`ps`, APPEND_ASSOC] >>
  qpat_x_assum `param_inst_at _ _` (strip_assume_tac o REWRITE_RULE[param_inst_at_def]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (qpat_x_assum `LENGTH i.inst_outputs = 1` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `i.inst_outputs` >> simp[]) >>
  conj_tac >- metis_tac[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `k < LENGTH ((users ++ fmp) ++ retpc) /\ i = EL k ((users ++ fmp) ++ retpc)` by metis_tac[] >>
  drule_all param_layout_endpoint >> strip_tac >>
  `retpc = [] ==> fn_retpc_param fn = NONE` by
    (qpat_x_assum `OPTION_TO_LIST _ = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `fn_retpc_param fn` >>
     simp[OPTION_TO_LIST_def] >> strip_tac >> gvs[]) >>
  metis_tac[]
QED

Theorem inl_reach_param_layout_fetch_at:
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok_at shape C /\ LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  active_inst site.site_caller call saved /\
  saved.vs_current_bb = site.site_block.bb_label /\
  saved.vs_inst_idx = site.site_index /\
  active_inst site.site_callee i s /\
  MEM i.inst_opcode [PARAM;RETPC_PARAM] /\
  active_inst site.site_target j t /\ inl_clone_pc site.site_prefix s t ==>
  ?ops v. call.inst_opcode = INVOKE /\
    call.inst_operands = Label site.site_callee.fn_name::ops /\
    s.vs_inst_idx < dimword (:256) /\
    i.inst_operands = [Lit (n2w s.vs_inst_idx)] /\ i.inst_outputs = [v] /\
    (i.inst_opcode = PARAM ==> s.vs_inst_idx < LENGTH ops) /\
    (i.inst_opcode = RETPC_PARAM ==> s.vs_inst_idx = LENGTH ops /\ retpc_var site.site_callee v) /\
    j.inst_opcode = ASSIGN /\
    j.inst_operands = [EL s.vs_inst_idx (ops ++ [Lit 0w])] /\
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
  `canonical_param_prefix site.site_callee /\ retpc_shape_ok site.site_callee` by
    (Cases_on `shape` >>
     fs[inliner_shape_ok_at_def, inliner_shape_ok_def, LET_THM, EVERY_MEM] >>
     metis_tac[]) >>
  `IS_SOME (fn_retpc_param site.site_callee) /\
   LENGTH (get_params (fn_entry_insts site.site_callee)) = SUC (LENGTH ops)` by
    (`MEM call (fn_insts site.site_caller)` by metis_tac[active_inst_mem_fn_insts] >>
     Cases_on `shape` >>
     fs[inliner_shape_ok_at_def, inliner_shape_ok_def, LET_THM] >>
     qpat_x_assum `!caller inst callee args. _ ==> IS_SOME _ /\ _`
       (qspecl_then [`site.site_caller`,`call`,`site.site_callee`,`ops`] mp_tac) >>
     simp[rotate_invoke_ops_def]) >>
  drule_all inl_reach_param_source_fetch >> strip_tac >>
  `s.vs_inst_idx < LENGTH (fn_entry_insts site.site_callee)` by metis_tac[get_params_el] >>
  `j.inst_opcode = ASSIGN /\ j.inst_operands = [EL s.vs_inst_idx (ops ++ [Lit 0w])] /\
   j.inst_outputs = MAP (STRCAT site.site_prefix) i.inst_outputs` by
    (`s.vs_inst_idx < LENGTH (rotate_invoke_ops call.inst_operands)` by simp[rotate_invoke_ops_def] >>
     fs[inl_clone_pc_def] >> drule_all inl_reach_param_target_fetch >> simp[rotate_invoke_ops_def]) >>
  `(i.inst_opcode = RETPC_PARAM) ==> retpc_var site.site_callee v` by
    (`MEM i (fn_insts site.site_callee)` by metis_tac[active_inst_mem_fn_insts] >>
     `MEM v i.inst_outputs` by simp[] >>
     `MEM i.inst_opcode [PARAM;FMP_PARAM;RETPC_PARAM]` by fs[] >>
     drule_all symFrameBoundaryNumericTheory.param_output_retpc_kind >> simp[]) >>
  qexistsl_tac [`ops`, `v`] >> gvs[] >>
  Cases_on `fn_retpc_param site.site_callee` >> gvs[] >> decide_tac
QED

Theorem inl_reach_param_layout_fetch_shape:
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok C /\ LENGTH (fn_entry_insts site.site_callee) < dimword (:256) /\
  active_inst site.site_caller call saved /\
  saved.vs_current_bb = site.site_block.bb_label /\
  saved.vs_inst_idx = site.site_index /\
  active_inst site.site_callee i s /\
  MEM i.inst_opcode [PARAM;RETPC_PARAM] /\
  active_inst site.site_target j t /\ inl_clone_pc site.site_prefix s t ==>
  ?ops v. call.inst_opcode = INVOKE /\
    call.inst_operands = Label site.site_callee.fn_name::ops /\
    s.vs_inst_idx < dimword (:256) /\
    i.inst_operands = [Lit (n2w s.vs_inst_idx)] /\ i.inst_outputs = [v] /\
    (i.inst_opcode = PARAM ==> s.vs_inst_idx < LENGTH ops) /\
    (i.inst_opcode = RETPC_PARAM ==> s.vs_inst_idx = LENGTH ops /\ retpc_var site.site_callee v) /\
    j.inst_opcode = ASSIGN /\
    j.inst_operands = [EL s.vs_inst_idx (ops ++ [Lit 0w])] /\
    j.inst_outputs = [STRCAT site.site_prefix v]
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_reach_param_layout_fetch_at))
QED

Theorem inl_reach_param_layout_fetch:
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\
  active_inst site.site_caller call saved /\
  saved.vs_current_bb = site.site_block.bb_label /\
  saved.vs_inst_idx = site.site_index /\
  active_inst site.site_callee i s /\
  MEM i.inst_opcode [PARAM;RETPC_PARAM] /\
  active_inst site.site_target j t /\ inl_clone_pc site.site_prefix s t ==>
  ?ops v. call.inst_opcode = INVOKE /\
    call.inst_operands = Label site.site_callee.fn_name::ops /\
    s.vs_inst_idx < dimword (:256) /\
    i.inst_operands = [Lit (n2w s.vs_inst_idx)] /\ i.inst_outputs = [v] /\
    (i.inst_opcode = PARAM ==> s.vs_inst_idx < LENGTH ops) /\
    (i.inst_opcode = RETPC_PARAM ==> s.vs_inst_idx = LENGTH ops /\ retpc_var site.site_callee v) /\
    j.inst_opcode = ASSIGN /\
    j.inst_operands = [EL s.vs_inst_idx (ops ++ [Lit 0w])] /\
    j.inst_outputs = [STRCAT site.site_prefix v]
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM site.site_callee (reachable_ctx C).ctx_functions` by
    fs[inl_site_layout_def, LET_THM] >>
  `inliner_shape_ok C /\ LENGTH (fn_entry_insts site.site_callee) < dimword (:256)` by
    fs[inliner_guarded_site_inv_def, EVERY_MEM] >>
  mp_tac (SPEC_ALL inl_reach_param_layout_fetch_shape) >> simp[]
QED
