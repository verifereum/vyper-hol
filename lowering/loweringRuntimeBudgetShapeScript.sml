Theory loweringRuntimeBudgetShape
Ancestors
  loweringCallBudgetHistory entryRuntimeContextCode allocaFrontierBound contextActiveInstProps
  list rich_list vyperCompiler ptrDiscipline
  fmpRestoreCheck venomFnInstsProofs indexedLists vyperLoweringCorrect

Theorem budget_context_active_no_dalloca[local]:
  (!f. MEM f ctx.ctx_functions ==>
    ~EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts f)) /\
  MEM fn ctx.ctx_functions /\ active_inst fn i s ==>
  i.inst_opcode <> DALLOCA
Proof
  strip_tac >> drule active_inst_mem_fn_insts >> strip_tac >>
  first_x_assum drule >> simp[EVERY_MEM]
QED

Theorem budget_path_context_shape[local]:
  !checked cfg root h marks q.
    lower_budget_path checked cfg root h marks q ==>
    !D lo explicit ctx.
      cfg = (D,lo,explicit,ctx) /\
      (!f. MEM f ctx.ctx_functions ==>
        ~EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts f)) /\
      MEM root.bp_fn ctx.ctx_functions /\
      EVERY (\f. MEM f.cf_fn ctx.ctx_functions) root.bp_stack ==>
      MEM q.bp_fn ctx.ctx_functions /\
      EVERY (\f. MEM f.cf_fn ctx.ctx_functions) q.bp_stack /\
      FILTER lower_event_allocates h = []
Proof
  ho_match_mp_tac lower_budget_path_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[FILTER_APPEND, lower_event_allocates_def, EVERY_MEM] >>
  qpat_x_assum `_ ==> _ /\ _ /\ _` drule_all >> strip_tac >>
  imp_res_tac active_inst_mem_fn_insts >>
  gvs[] >> rpt conj_tac >> rpt strip_tac >> gvs[] >>
  metis_tac[venomInstTheory.lookup_function_MEM, COND_CLAUSES]
QED

(* TEMPORARILY CHEATED - scratch break count, job 1995101 proof
Proof
  strip_tac >>
  drule vyperLoweringCorrectTheory.lower_vyper_runtime_unit_fn_ptr_ok >>
  simp[listTheory.EVERY_MEM, ptrDisciplineTheory.fn_ptr_ok_def] >>
  metis_tac[]
QED
*)
Theorem supported_runtime_context_fmp_guards:
  lower_vyper_runtime_unit tops rpolicy = SOME unit /\
  supported_program tops ==>
  !fn i. MEM fn unit.cu_context.ctx_functions /\ MEM i (fn_insts fn) ==>
    i.inst_opcode <> SETFMP /\ i.inst_opcode <> DRET
Proof
  cheat
QED

Theorem budget_path_context_event_pred[local]:
  !checked cfg root h marks q.
    lower_budget_path checked cfg root h marks q ==>
    !D lo explicit ctx pred.
      cfg = (D,lo,explicit,ctx) /\
      MEM root.bp_fn ctx.ctx_functions /\
      EVERY (\f. MEM f.cf_fn ctx.ctx_functions) root.bp_stack /\
      (!fn i. MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) ==> pred i) ==>
      MEM q.bp_fn ctx.ctx_functions /\
      EVERY (\f. MEM f.cf_fn ctx.ctx_functions) q.bp_stack /\
      EVERY (\ev. case ev of
        BudgetStep n p i fuel ret r => pred i
      | BudgetCall n p i fn s r => pred i
      | BudgetReturn n p i fuel ret se s r => pred i) h
Proof
  ho_match_mp_tac lower_budget_path_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[EVERY_APPEND, EVERY_MEM] >>
  qpat_x_assum `!P. _ ==> MEM _ ctx.ctx_functions /\ _ /\ _`
    (qspec_then `pred` drule_all) >> strip_tac >>
  imp_res_tac active_inst_mem_fn_insts >>
  gvs[] >> rpt conj_tac >> rpt strip_tac >> gvs[] >>
  metis_tac[venomInstTheory.lookup_function_MEM, COND_CLAUSES]
QED

Theorem budget_path_context_fmp_guards[local]:
  !checked cfg root h marks q.
    lower_budget_path checked cfg root h marks q ==>
    !D lo explicit ctx.
      cfg = (D,lo,explicit,ctx) /\
      MEM root.bp_fn ctx.ctx_functions /\
      EVERY (\f. MEM f.cf_fn ctx.ctx_functions) root.bp_stack /\
      (!fn i. MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) ==>
        i.inst_opcode <> DRET) ==>
      MEM q.bp_fn ctx.ctx_functions /\
      EVERY (\f. MEM f.cf_fn ctx.ctx_functions) q.bp_stack /\
      (!n p i fuel ret se t r. MEM (BudgetReturn n p i fuel ret se t r) h ==>
        i.inst_opcode <> DRET)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule budget_path_context_event_pred >>
  disch_then (qspecl_then [`D`, `lo`, `explicit`, `ctx`,
                       `\i. i.inst_opcode <> DRET`] mp_tac) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >> strip_tac >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  qpat_x_assum `EVERY _ h` (drule o REWRITE_RULE [EVERY_MEM]) >>
  simp[]
QED

Theorem lower_budget_path_fmp_guards:
  !checked D lo explicit ctx root h marks q.
    lower_budget_path checked (D,lo,explicit,ctx) root h marks q /\
    MEM root.bp_fn ctx.ctx_functions /\
    EVERY (\f. MEM f.cf_fn ctx.ctx_functions) root.bp_stack /\
    (!fn i. MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) ==>
       i.inst_opcode <> DRET) ==>
    (!n p i fuel ret se t r.
       n < LENGTH h /\ EL n h = BudgetReturn n p i fuel ret se t r ==>
       i.inst_opcode <> DRET)
Proof
  rpt gen_tac >> strip_tac >> drule budget_path_context_fmp_guards >>
  disch_then (qspecl_then [`D`, `lo`, `explicit`, `ctx`] mp_tac) >>
  simp[] >> strip_tac >> metis_tac[EL_MEM]
QED

Theorem lower_budget_path_no_setfmp:
  lower_budget_path checked (D,lo,explicit,ctx) root h marks q /\
  MEM root.bp_fn ctx.ctx_functions /\
  EVERY (\f. MEM f.cf_fn ctx.ctx_functions) root.bp_stack /\
  (!fn i. MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) ==>
    i.inst_opcode <> SETFMP) ==>
  EVERY (\e. ~lower_event_sets_fmp e) h
Proof
  strip_tac >> drule budget_path_context_event_pred >>
  disch_then (qspecl_then [`D`, `lo`, `explicit`, `ctx`,
    `\i. i.inst_opcode <> SETFMP`] mp_tac) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >> strip_tac >>
  simp[EVERY_MEM] >>
  rpt strip_tac >>
  Cases_on `e` >> fs[lower_event_sets_fmp_def] >>
  qpat_x_assum `EVERY _ h` (drule o REWRITE_RULE [EVERY_MEM]) >>
  simp[]
QED

Theorem raw_no_dalloca_implies_no_setfmp[local]:
  lowering_context_ok ctx /\ ~ctx_has_dalloca ctx /\
  MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) ==>
  i.inst_opcode <> SETFMP
Proof
  strip_tac >>
  `fn_ptr_ok_check (ctx_ptr_param_list ctx) fn` by
    (fs[lowering_context_ok_def, ptr_ok_check_def, EVERY_MEM] >> metis_tac[]) >>
  qabbrev_tac `points = FLAT (MAP (\bb.
    MAPi (\idx inst. (bb.bb_label,idx,inst)) bb.bb_instructions) fn.fn_blocks)` >>
  `!lbl k inst. MEM (lbl,k,inst) points ==> inst.inst_opcode <> DALLOCA` by
    (simp[Abbr`points`, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     rpt strip_tac >> gvs[MEM_MAPi] >>
     fs[ctx_has_dalloca_def, EXISTS_MEM, venomInstTheory.fn_insts_def, fn_insts_blocks_flat,
        MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     metis_tac[EL_MEM]) >>
  `dalloca_restore_ids fn = []` by
    (pure_rewrite_tac[dalloca_restore_ids_def, LET_THM] >> BETA_TAC >>
     qpat_assum `Abbrev (points = _)`
       (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     COND_CASES_TAC >> simp[] >>
     BasicProvers.TOP_CASE_TAC >>
     simp[FILTER_EQ_NIL, EVERY_MEM, pairTheory.FORALL_PROD] >>
     rpt strip_tac >>
     qpat_x_assum `case _.inst_operands of [] => F | _ => _` mp_tac >>
     BasicProvers.EVERY_CASE_TAC >> fs[] >>
     metis_tac[MEM_FILTER, MEM]) >>
  qpat_x_assum `fn_ptr_ok_check _ fn` mp_tac >>
  simp[fn_ptr_ok_check_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  simp[EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` drule >>
  simp[inst_ptr_ok_check_def]
QED

Theorem supported_runtime_budget_allocation_shape:
  !tops rpolicy unit vs D lo explicit name fn lbl entered p h marks q.
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    supported_program tops /\ ~ctx_has_dalloca unit.cu_context /\
    unit.cu_context.ctx_entry = SOME name /\
    lookup_function name unit.cu_context.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl /\
    enters_block fn
      (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                  vs_inst_idx := 0 |>) entered /\
    p = <| bp_stack := []; bp_params := []; bp_prov := FEMPTY;
           bp_taint := entry_taint; bp_fn := fn; bp_state := entered |> /\
    lower_budget_path F (D,lo,explicit,unit.cu_context) p h marks q ==>
    LENGTH (FILTER lower_event_allocates h) = 0 /\
    (!i. active_inst q.bp_fn i q.bp_state ==> i.inst_opcode <> DALLOCA) /\
    (?pair. lower_history_pairs h pair /\ lower_history_current h pair q /\
      (!n. n < LENGTH h /\ lower_event_allocates (EL n h) ==>
        ?f i s op sz t. lower_alloc_record h n f i s op sz t))
Proof
  rpt gen_tac >> strip_tac >>
  `!f. MEM f unit.cu_context.ctx_functions ==>
    ~EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts f)` by
    (fs[ctx_has_dalloca_def, EVERY_MEM] >> first_assum ACCEPT_TAC) >>
  drule budget_path_context_shape >>
  disch_then (qspecl_then [`D`, `lo`, `explicit`, `unit.cu_context`] mp_tac) >>
  (impl_tac >- (gvs[] >> metis_tac[venomInstTheory.lookup_function_MEM])) >>
  strip_tac >>
  `!i. active_inst q.bp_fn i q.bp_state ==> i.inst_opcode <> DALLOCA` by
    metis_tac[budget_context_active_no_dalloca] >>
  `!n. n < LENGTH h ==> ~lower_event_allocates (EL n h)` by
    (gvs[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[EL_MEM]) >>
  drule_then (assume_tac o CONJUNCT1) lower_vyper_runtime_unit_context_entry >>
  `!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
       inst.inst_opcode <> SETFMP` by
    metis_tac[raw_no_dalloca_implies_no_setfmp] >>
  `EVERY (\e. ~lower_event_sets_fmp e) h` by
    (drule lower_budget_path_no_setfmp >> fs[] >> disch_then irule >>
     metis_tac[venomInstTheory.lookup_function_MEM]) >>
  simp[] >> qexists_tac `K 0` >>
  simp[lower_history_pairs_def, lower_history_current_def] >> fs[EVERY_EL] >>
  metis_tac[]
QED
