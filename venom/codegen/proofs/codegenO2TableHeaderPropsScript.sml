Theory codegenO2TableHeaderProps
Ancestors
  fnPlanPlaceRevertPostamble asmSymTable codegen fnPlanPlaceDfsBlock asmIR asmWf symbolResolve
  list rich_list sorting

Theorem data_headers_distinct_cons[local]:
  data_headers_distinct (i::p) <=>
    data_headers_distinct p /\ (!h. i = AsmDataHeader h ==> ~MEM i p)
Proof
  simp[data_headers_distinct_def] >> eq_tac
  >- (strip_tac >> conj_tac
      >- (rpt strip_tac >>
          first_x_assum (qspecl_then [`SUC i'`, `SUC j`, `h`] mp_tac) >>
          simp[]) >>
      rpt strip_tac >> fs[MEM_EL] >>
      first_x_assum (qspecl_then [`0`, `SUC n`, `h`] mp_tac) >>
      simp[]) >>
  strip_tac >> rpt gen_tac >> Cases_on `i'` >> Cases_on `j` >>
  simp[] >> rpt strip_tac >> fs[MEM_EL] >> metis_tac[]
QED

Theorem data_headers_distinct_filter[local]:
  data_headers_distinct (FILTER is_data_inst p) <=> data_headers_distinct p
Proof
  Induct_on `p` >- simp[data_headers_distinct_def] >>
  Cases_on `h` >> fs[is_data_inst_def, data_headers_distinct_cons, MEM_FILTER]
QED

Theorem data_headers_distinct_data_eq:
  FILTER is_data_inst p' = FILTER is_data_inst p /\
  data_headers_distinct p ==> data_headers_distinct p'
Proof
  metis_tac[data_headers_distinct_filter]
QED

Theorem headers_distinct_of_symbols_distinct[local]:
  !p. ALL_DISTINCT (FLAT (MAP asm_defined_symbols p)) ==> data_headers_distinct p
Proof
  Induct >- simp[data_headers_distinct_def] >>
  simp[ALL_DISTINCT_APPEND, data_headers_distinct_cons] >> rpt strip_tac >> gvs[] >>
  fs[asm_defined_symbols_def] >>
  rename1 `MEM (AsmDataHeader hdr) p` >>
  `MEM hdr (FLAT (MAP asm_defined_symbols p))` by
    (PURE_REWRITE_TAC [listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
     qexists_tac `[hdr]` >> simp[] >>
     qexists_tac `AsmDataHeader hdr` >> simp[asm_defined_symbols_def]) >>
  fs[]
QED

Theorem codegen_assembly_data_headers_distinct:
  codegen_assembly rpolicy unit = SOME prog ==> data_headers_distinct prog
Proof
  metis_tac[codegen_assembly_symbols_ok, asm_symbols_ok_distinct, headers_distinct_of_symbols_distinct]
QED
