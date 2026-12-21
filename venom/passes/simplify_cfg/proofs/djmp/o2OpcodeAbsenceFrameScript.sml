Theory o2OpcodeAbsenceFrame
Ancestors
  fmpPruneShape fmpPruneDefs venomInst list

Theorem o2_opcode_absence_fmp_prune:
  EVERY (\i. i.inst_opcode <> excluded) (fn_insts f) /\
  fmp_prune_function f = SOME g ==>
  EVERY (\i. i.inst_opcode <> excluded) (fn_insts g)
Proof
  strip_tac >> drule_then strip_assume_tac fmp_prune_function_cases >> simp[] >>
  irule fmp_prune_delete_every >>
  simp[fmp_prune_kept_inst_fields] >> metis_tac[]
QED
