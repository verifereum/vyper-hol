Theory dftGasInvMemoryRanges
Ancestors
  o1ContractCfgNorm
  unitMemInv contextCodegenRel codegenRel venomState venomInst list

Theorem inv_non_dret_ranges_cong:
  inst.inst_opcode <> DRET /\
  (!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t) ==>
  inst_mem_ranges inst s = inst_mem_ranges inst t
Proof
  strip_tac >>
  `source_memory_read_ranges inst s = source_memory_read_ranges inst t` by
    (irule supply_read_ranges_cong >> simp[]) >>
  simp[inst_mem_ranges_def] >>
  pure_rewrite_tac[source_memory_write_ranges_def] >>
  Cases_on `inst.inst_opcode` >>
  qpat_assum `inst.inst_opcode = _` (fn eq => pure_rewrite_tac[eq]) >>
  pure_rewrite_tac[TypeBase.case_def_of ``:opcode``] >>
  simp[fixed_source_write_range_def, sized_source_write_range_def] >>
  namedCases_on `inst.inst_operands` ["", "o1 os1"] >> gvs[] >>
  namedCases_on `os1` ["", "o2 os2"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `os2` ["", "o3 os3"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `os3` ["", "o4 os4"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `os4` ["", "o5 os5"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `os5` ["", "o6 os6"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  namedCases_on `os6` ["", "o7 os7"] >> gvs[DISJ_IMP_THM, FORALL_AND_THM] >>
  Cases_on `os7` >> gvs[DISJ_IMP_THM, FORALL_AND_THM]
QED
