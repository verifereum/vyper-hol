Theory o2ReadonlyMemoryArgsScratch
Ancestors
  readonlyMemoryArgsSound readonlyMemoryArgsDefs indexedLists rich_list
  pred_set list

Theorem rma_handle_invoke_table_antitone[local]:
  (!nm j. callee_arg_readonly st nm j ==> callee_arg_readonly st' nm j) ==>
  rma_handle_invoke functions st' root inst SUBSET
  rma_handle_invoke functions st root inst
Proof
  strip_tac >>
  Cases_on `inst.inst_operands` >> simp[rma_handle_invoke_def] >>
  Cases_on `icf_invoke_layout functions inst` >> simp[] >>
  rename1 `icf_invoke_layout functions inst = SOME layout` >>
  PairCases_on `layout` >>
  simp[SUBSET_DEF, IN_BIGUNION, MEM_MAPi, PULL_EXISTS,
       COND_RAND, COND_RATOR, COND_EXPAND] >>
  rpt strip_tac >>
  qexistsl_tac [`s`, `i`] >>
  gvs[] >> metis_tac[]
QED

Theorem rma_analyze_fn_table_monotone:
  !functions st st' defs info f k.
       (!nm j. rma_is_readonly st nm j ==> rma_is_readonly st' nm j) /\
       k < LENGTH (rma_analyze_fn functions st defs info f) /\
       EL k (rma_analyze_fn functions st defs info f) ==>
       k < LENGTH (rma_analyze_fn functions st' defs info f) /\
       EL k (rma_analyze_fn functions st' defs info f)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all rma_analyze_fn_readonly >> strip_tac >>
  simp[rma_analyze_fn_def, LIST_TO_SET_MAP, IN_BIGUNION_IMAGE] >>
  IF_CASES_TAC >> gvs[EL_GENLIST, GSYM IMP_DISJ_THM] >> rpt strip_tac >>
  rename1 `MEM inst bb.bb_instructions` >>
  qpat_x_assum `!bb inst. _` drule_all >>
  Cases_on `inst.inst_opcode = INVOKE` >> gvs[] >>
  fs[rma_is_readonly_callee_arg] >>
  drule rma_handle_invoke_table_antitone >>
  simp[SUBSET_DEF] >> metis_tac[]
QED
