Theory createHaltGasPath
Ancestors
  venomExecProofs arithmetic

Theorem block_step_continue_inst_idx:
  block_step bb a = (OK u, F) ==> u.vs_inst_idx = a.vs_inst_idx + 1
Proof
  rewrite_tac[GSYM ADD1] >> MATCH_ACCEPT_TAC block_step_increments_idx
QED
