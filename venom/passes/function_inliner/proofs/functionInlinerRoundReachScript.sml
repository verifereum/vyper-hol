Theory functionInlinerRoundReach
Ancestors
  functionInlinerDefs list

Theorem select_inline_candidate_mem_walk:
  !walk C g threshold name.
    select_inline_candidate C g threshold walk = SOME name ==> MEM name walk
Proof
  Induct >> simp[select_inline_candidate_def] >> rpt gen_tac >>
  Cases_on `lookup_function h C.ctx_functions` >> simp[]
  >- metis_tac[] >>
  IF_CASES_TAC >> simp[] >> metis_tac[]
QED
