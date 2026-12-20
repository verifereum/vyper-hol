Theory dftCreateHaltGasPredicates
Ancestors
  contextCodegenRel venomRunBounded gasOracleReplay venomInst venomState list

Theorem source_memory_reads_disjoint_gas_readings:
  source_memory_reads_disjoint cplan i (u with vs_gas_readings := ws) <=>
  source_memory_reads_disjoint cplan i u
Proof
  simp[source_memory_reads_disjoint_def] >> AP_TERM_TAC >>
  Cases_on `i.inst_opcode` >>
  simp[source_memory_read_ranges_def, dret_memory_read_ranges_def,
       memory_range_of_operands_def, gas_eval_operand, gas_eval_operands]
QED

Theorem inst_create_size_ok_gas_readings:
  inst_create_size_ok i (u with vs_gas_readings := ws) <=>
  inst_create_size_ok i u
Proof
  simp[inst_create_size_ok_def]
QED
