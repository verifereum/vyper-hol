Theory contextActiveInstProps
Ancestors
  contextCodegenRel venomFnInstsProofs venomInst list

Theorem active_inst_mem_fn_insts:
  active_inst fn inst s ==> MEM inst (fn_insts fn)
Proof
  rw[active_inst_def, fn_insts_def] >> irule mem_fn_insts_blocks >>
  metis_tac[EL_MEM]
QED
