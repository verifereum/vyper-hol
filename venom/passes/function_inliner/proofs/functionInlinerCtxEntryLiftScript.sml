Theory functionInlinerCtxEntryLift
Ancestors
  venomWf venomInst list

Theorem ctx_has_entry_lift:
  ctx_has_entry D /\ D.ctx_entry = C.ctx_entry /\
  (!fn. MEM fn D.ctx_functions ==> MEM fn C.ctx_functions) ==>
  ctx_has_entry C
Proof
  simp[ctx_has_entry_def, ctx_fn_names_def, MEM_MAP] >> metis_tac[]
QED
