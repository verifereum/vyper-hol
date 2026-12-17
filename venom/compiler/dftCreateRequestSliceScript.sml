Theory dftCreateRequestSlice
Ancestors
  contextRawReachable dftGasOracleDefs list

Theorem request_bound_to_slice:
  (!p d fn i t. ev_reachable orc s C p d fn i t /\ LENGTH t.vs_requests <= k ==>
     ?ws. raw_reachable source C fn i (t with vs_gas_readings := ws)) /\
  ev_reachable orc s C p d fn1 i sS /\ LENGTH sS.vs_requests <= k /\
  isPREFIX RQ sS.vs_requests ==>
  ?sS'. raw_reachable source C fn1 i sS' /\ isPREFIX RQ sS'.vs_requests
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  first_x_assum (qspecl_then [`p`, `d`, `fn1`, `i`, `sS`] mp_tac) >>
  asm_rewrite_tac[] >> disch_then (qx_choose_then `ws` assume_tac) >>
  qexists_tac `sS with vs_gas_readings := ws` >> simp[]
QED
