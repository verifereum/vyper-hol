Theory functionInlinerSiteReachParamRoute
Ancestors
  callLayoutDefs fnPlanLineageDemand fnFrameBoundaryEntryParams
  contextCodegenRel venomInst venomWf venomExecSemantics venomExecProofs stackPlanGen
  functionInlinerDefs functionInlinerSiteRun functionInlinerSiteGuard
  functionInlinerContract lowerDloadPtrRawReachable fnEntryStep allocaFrontierBound
  symFrameBoundaryNumeric[qualified,ignore_grammar]
  words list rich_list arithmetic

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
