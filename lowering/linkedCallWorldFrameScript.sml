(* The code and source metadata surviving a linked call. *)
Theory linkedCallWorldFrame
Ancestors
  e2eDeployed

Theorem call_world_static_fields:
  (world_after_call am r es').sources = am.sources /\
  (world_after_call am r es').exports = am.exports /\
  (world_after_call am r es').layouts = am.layouts /\
  (world_after_call am r es').immutables = am.immutables
Proof
  Cases_on `r` >- (Cases_on `x` >> simp[world_after_call_def]) >>
  Cases_on `y` >> simp[world_after_call_def]
QED
